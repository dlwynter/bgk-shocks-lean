module

public import BGK.ConservativeChartKernel

/-! # The variable physical chart derivative maps onto the full C₀ space -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology ContDiff BoundedContinuousFunction ZeroAtInfty

theorem fluxConservativePath_eval (d : ℝ) {A : FluxPath} (hA : A.1 ∈ PositiveScalarPaths) (x : ℝ) :
    fluxEvaluationL x (fluxConservativePath d A) = fluxConservativeState d (fluxEvaluationL x A) := by
  simp only [fluxConservativePath, fluxConservativeState, fluxEvaluationL_apply,
    pathInverse_apply hA, smul_apply, sub_apply, mul_apply, pow_apply, smul_eq_mul, one_div]
  congr 2
  ring

theorem fderiv_fluxConservativePath_eval (d : ℝ) {A : FluxPath}
    (hA : A.1 ∈ PositiveScalarPaths) (V : FluxPath) (x : ℝ) :
    fluxEvaluationL x (fderiv ℝ (fluxConservativePath d) A V) =
      fderiv ℝ (fluxConservativeState d) (fluxEvaluationL x A) (fluxEvaluationL x V) := by
  have hp := (fluxEvaluationL x).hasFDerivAt.comp A
    ((contDiffAt_fluxConservativePath d hA).differentiableAt (by simp)).hasFDerivAt
  have hf := ((contDiffAt_fluxConservativeState d
    (positiveScalarPath_pos hA x).ne').differentiableAt (by simp)).hasFDerivAt.comp A
      (fluxEvaluationL x).hasFDerivAt
  have he : (fun U => fluxConservativeState d (fluxEvaluationL x U)) =ᶠ[𝓝 A]
      (fun U => fluxEvaluationL x (fluxConservativePath d U)) := by
    filter_upwards [(isOpen_positiveScalarPaths.preimage continuous_fst).mem_nhds hA] with U hU
    exact (fluxConservativePath_eval d hU x).symm
  exact congrArg (fun L : FluxPath →L[ℝ] FluxState => L V)
    ((hp.congr_of_eventuallyEq he).unique hf)

/-- A bounded pointwise-local operator on the path space preserves zero tails.
Its pointwise bound follows by testing on constant paths. -/
theorem fluxLocalLinear_zero_ends (L : FluxPath →L[ℝ] FluxPath)
    (hlocal : ∀ x V W, fluxEvaluationL x V = fluxEvaluationL x W →
      fluxEvaluationL x (L V) = fluxEvaluationL x (L W))
    {V : FluxPath} (hV : FluxZeroEnds V) : FluxZeroEnds (L V) := by
  have hb (x : ℝ) : ‖fluxEvaluationL x (L V)‖ ≤
      (‖L‖ * ‖constantFluxPathL‖) * ‖fluxEvaluationL x V‖ := by
    let W := constantFluxPathL (fluxEvaluationL x V)
    have he : fluxEvaluationL x (L V) = fluxEvaluationL x (L W) := by
      apply hlocal
      rw [show W = constantFluxPath (fluxEvaluationL x V).1 (fluxEvaluationL x V).2.1
        (fluxEvaluationL x V).2.2 from constantFluxPathL_apply _, fluxEvaluationL_constant]
    rw [he]
    calc
      _ ≤ ‖L W‖ := by
        simp only [fluxEvaluationL_apply, Prod.norm_def]
        exact max_le ((BoundedContinuousFunction.norm_coe_le_norm _ x).trans (le_max_left _ _))
          (max_le ((BoundedContinuousFunction.norm_coe_le_norm _ x).trans ((le_max_left _ _).trans (le_max_right _ _)))
            ((BoundedContinuousFunction.norm_coe_le_norm _ x).trans ((le_max_right _ _).trans (le_max_right _ _))))
      _ ≤ ‖L‖ * ‖W‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (‖constantFluxPathL‖ * ‖fluxEvaluationL x V‖) :=
        mul_le_mul_of_nonneg_left (constantFluxPathL.le_opNorm _) (L.opNorm_nonneg)
      _ = _ := (mul_assoc _ _ _).symm
  have h {l : Filter ℝ} (hl : Tendsto (fun x => fluxEvaluationL x V) l (𝓝 0)) :
      Tendsto (fun x => fluxEvaluationL x (L V)) l (𝓝 0) := by
    apply squeeze_zero_norm hb
    simpa only [norm_zero, mul_zero] using hl.norm.const_mul (‖L‖ * ‖constantFluxPathL‖)
  have hl := h hV.limits.1
  have hr := h hV.limits.2
  exact ⟨⟨hl.fst_nhds, hr.fst_nhds⟩,
    ⟨hl.snd_nhds.fst_nhds, hr.snd_nhds.fst_nhds⟩,
    ⟨hl.snd_nhds.snd_nhds, hr.snd_nhds.snd_nhds⟩⟩

theorem fderiv_fluxConservativePath_zero_ends (d : ℝ) {A : FluxPath}
    (hA : A.1 ∈ PositiveScalarPaths) (V : FluxPath) (hV : FluxZeroEnds V) :
    FluxZeroEnds (fderiv ℝ (fluxConservativePath d) A V) := by
  apply fluxLocalLinear_zero_ends _ _ hV
  intro x U W he
  rw [fderiv_fluxConservativePath_eval d hA, fderiv_fluxConservativePath_eval d hA, he]

def fluxC0Path (V : FluxPath) (hV : FluxZeroEnds V) : ConservativeDeviation where
  toFun := assembleConservativePathL V
  continuous_toFun := (assembleConservativePathL V).continuous
  zero_at_infty' := by
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    exact hV.limits

@[simp] theorem split_fluxC0Path (V : FluxPath) (hV : FluxZeroEnds V) :
    splitConservativePathL (fluxC0Path V hV).toBCF = V := by
  ext x <;> rfl

/-- Every continuous decaying flux direction is the image of a continuous
decaying conservative direction under the actual variable chart derivative. -/
theorem continuationChartDerivative_surjective_zero_ends {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) (V : FluxPath) (hV : FluxZeroEnds V) :
    ∃ w : ConservativeDeviation, continuationChartDerivative n z w = V := by
  let U := splitConservativePathL (conservativeStatePathBCF n z)
  let A := conservativeChartPath n z
  have hU := conservativeStatePath_density_floor hz
  have hA : A.1 ∈ PositiveScalarPaths := by
    have h := (continuationFluxPath_eq_chart hz) ▸ (continuationFluxPath_mem hz)
    exact h.1
  let W := fderiv ℝ (fluxConservativePath (gasDimension n)) A V
  have hW := fderiv_fluxConservativePath_zero_ends (gasDimension n) hA V hV
  refine ⟨fluxC0Path W hW, ?_⟩
  change fderiv ℝ (conservativeFluxPath (gasDimension n)) U
    (splitConservativePathL (fluxC0Path W hW).toBCF) = V
  rw [split_fluxC0Path]
  apply fluxPath_eq_of_evaluation
  intro x
  rw [fderiv_conservativeFluxPath_eval _ hU, fderiv_fluxConservativePath_eval _ hA]
  have he : fluxEvaluationL x U = fluxConservativeState (gasDimension n) (fluxEvaluationL x A) := by
    have hu : fluxEvaluationL x U = fluxConservativeState (gasDimension n)
        (conservativeFluxState (gasDimension n) (fluxEvaluationL x U)) :=
      (conservativeFluxState_right_inverse
        (lt_of_lt_of_le zero_lt_one (gasDimension_ge_one n)).ne'
        (positiveScalarPath_pos hU x).ne').symm
    rw [← conservativeFluxPath_eval _ hU] at hu
    exact hu
  rw [he]
  exact congrArg (fun L : FluxState →L[ℝ] FluxState => L (fluxEvaluationL x V))
    (fderiv_conservativeFluxState_left_inverse
      (lt_of_lt_of_le zero_lt_one (gasDimension_ge_one n)).ne'
      (positiveScalarPath_pos hA x).ne')

end BGK

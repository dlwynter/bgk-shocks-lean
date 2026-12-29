module

public import BGK.BorderedFredholm
public import BGK.WeakPhaseKernel

/-! # Kernel transfer through the actual conservative flux chart on C₀ -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology ContDiff BoundedContinuousFunction ZeroAtInfty

theorem fderiv_conservativeFluxState_injective {d : ℝ} (hd : d ≠ 0)
    {U : ConservativeState} (hU : U.1 ≠ 0) :
    Function.Injective (fderiv ℝ (conservativeFluxState d) U) := by
  let b := conservativeFluxState d U
  have hb : b.1 ≠ 0 := one_div_ne_zero hU
  have hi := (fluxConservativeDerivativeEquiv hd hb).symm.injective
  change Function.Injective (fderiv ℝ (conservativeFluxState d) (fluxConservativeState d b)) at hi
  simpa only [b, conservativeFluxState_right_inverse hd hU] using hi

theorem fderiv_conservativeFluxPath_injective {d : ℝ} (hd : d ≠ 0)
    {U : FluxPath} (hU : U.1 ∈ PositiveScalarPaths) :
    Function.Injective (fderiv ℝ (conservativeFluxPath d) U) := by
  intro V W he
  apply fluxPath_eq_of_evaluation
  intro x
  apply fderiv_conservativeFluxState_injective hd (U := fluxEvaluationL x U) (positiveScalarPath_pos hU x).ne'
  rw [← fderiv_conservativeFluxPath_eval d hU, ← fderiv_conservativeFluxPath_eval d hU, he]

theorem fderiv_conservativeFluxPath_point_bound (d : ℝ) {U : FluxPath}
    (hU : U.1 ∈ PositiveScalarPaths) (V : FluxPath) (x : ℝ) :
    ‖fluxEvaluationL x (fderiv ℝ (conservativeFluxPath d) U V)‖ ≤
      (‖fderiv ℝ (conservativeFluxPath d) U‖ * ‖constantFluxPathL‖) * ‖fluxEvaluationL x V‖ := by
  let W := constantFluxPathL (fluxEvaluationL x V)
  have he : fluxEvaluationL x (fderiv ℝ (conservativeFluxPath d) U V) =
      fluxEvaluationL x (fderiv ℝ (conservativeFluxPath d) U W) := by
    rw [fderiv_conservativeFluxPath_eval d hU, fderiv_conservativeFluxPath_eval d hU,
      show W = constantFluxPath (fluxEvaluationL x V).1 (fluxEvaluationL x V).2.1
        (fluxEvaluationL x V).2.2 from constantFluxPathL_apply _, fluxEvaluationL_constant]
  rw [he]
  calc
    _ ≤ ‖fderiv ℝ (conservativeFluxPath d) U W‖ := by
      simp only [fluxEvaluationL_apply, Prod.norm_def]
      exact max_le ((BoundedContinuousFunction.norm_coe_le_norm _ x).trans (le_max_left _ _))
        (max_le ((BoundedContinuousFunction.norm_coe_le_norm _ x).trans ((le_max_left _ _).trans (le_max_right _ _)))
          ((BoundedContinuousFunction.norm_coe_le_norm _ x).trans ((le_max_right _ _).trans (le_max_right _ _))))
    _ ≤ ‖fderiv ℝ (conservativeFluxPath d) U‖ * ‖W‖ := (fderiv ℝ (conservativeFluxPath d) U).le_opNorm _
    _ ≤ ‖fderiv ℝ (conservativeFluxPath d) U‖ * (‖constantFluxPathL‖ * ‖fluxEvaluationL x V‖) :=
      mul_le_mul_of_nonneg_left (constantFluxPathL.le_opNorm _) (ContinuousLinearMap.opNorm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

theorem fderiv_conservativeFluxPath_zero_ends (d : ℝ) {U : FluxPath}
    (hU : U.1 ∈ PositiveScalarPaths) (V : FluxPath) (hV : FluxZeroEnds V) :
    FluxZeroEnds (fderiv ℝ (conservativeFluxPath d) U V) := by
  have h {l : Filter ℝ} (hl : Tendsto (fun x => fluxEvaluationL x V) l (𝓝 0)) :
      Tendsto (fun x => fluxEvaluationL x (fderiv ℝ (conservativeFluxPath d) U V)) l (𝓝 0) := by
    apply squeeze_zero_norm (a := fun x =>
      (‖fderiv ℝ (conservativeFluxPath d) U‖ * ‖constantFluxPathL‖) * ‖fluxEvaluationL x V‖)
    · exact fderiv_conservativeFluxPath_point_bound d hU V
    · simpa only [norm_zero, mul_zero] using hl.norm.const_mul
        (‖fderiv ℝ (conservativeFluxPath d) U‖ * ‖constantFluxPathL‖)
  have hl := h hV.limits.1
  have hr := h hV.limits.2
  exact ⟨⟨hl.fst_nhds, hr.fst_nhds⟩,
    ⟨hl.snd_nhds.fst_nhds, hr.snd_nhds.fst_nhds⟩,
    ⟨hl.snd_nhds.snd_nhds, hr.snd_nhds.snd_nhds⟩⟩

theorem splitConservativeC0_zero_ends (w : ConservativeDeviation) :
    FluxZeroEnds (splitConservativePathL w.toBCF) := by
  have h := zero_at_infty w
  rw [cocompact_eq_atBot_atTop, tendsto_sup] at h
  exact ⟨⟨h.1.fst_nhds, h.2.fst_nhds⟩,
    ⟨h.1.snd_nhds.fst_nhds, h.2.snd_nhds.fst_nhds⟩,
    ⟨h.1.snd_nhds.snd_nhds, h.2.snd_nhds.snd_nhds⟩⟩

def continuationChartDerivative (n : ℕ) (z : ℝ × ConservativeDeviation) :
    ConservativeDeviation →L[ℝ] FluxPath :=
  (fderiv ℝ (conservativeFluxPath (gasDimension n))
    (splitConservativePathL (conservativeStatePathBCF n z))).comp
      (splitConservativePathL.comp conservativeC0Embedding.toContinuousLinearMap)

theorem hasFDerivAt_continuationChart_fiber {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) :
    HasFDerivAt (fun w : ConservativeDeviation => conservativeChartPath n (z.1, w))
      (continuationChartDerivative n z) z.2 := by
  exact ((contDiffAt_conservativeFluxPath (gasDimension n)
    (conservativeStatePath_density_floor hz)).differentiableAt (by simp)).hasFDerivAt.comp z.2
      (splitConservativePathL.hasFDerivAt.comp z.2
        (conservativeC0Embedding.toContinuousLinearMap.hasFDerivAt.const_add (conservativeReferenceBCF n z.1)))

theorem continuationChartDerivative_injective {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) : Function.Injective (continuationChartDerivative n z) :=
  (fderiv_conservativeFluxPath_injective (lt_of_lt_of_le zero_lt_one (gasDimension_ge_one n)).ne'
    (conservativeStatePath_density_floor hz)).comp
      (conservativePathComponentsEquiv.injective.comp conservativeC0Embedding.injective)

theorem continuationChartDerivative_zero_ends {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) (w : ConservativeDeviation) :
    FluxZeroEnds (continuationChartDerivative n z w) :=
  fderiv_conservativeFluxPath_zero_ends _ (conservativeStatePath_density_floor hz) _
    (splitConservativeC0_zero_ends w)

theorem borderedBGKDerivative_moment_flux {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {z : ℝ × ConservativeDeviation} (hz : z ∈ ConservativeContinuationDomain n)
    (hA : conservativeChartPath n z ∈ FluxPathGaussianDomain n κ)
    (w : ConservativeDeviation) :
    conservativeC0Embedding ((borderedBGKDerivative n z w).1) =
      assembleConservativePathL (longitudinalMomentPathL n
        (fderiv ℝ (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n (upstreamSpeed n z.1)))
          (conservativeChartPath n z) (continuationChartDerivative n z w))) := by
  rw [borderedBGKDerivative_moment_embedded hκ hz hA,
    fderiv_fullConservativePathMomentOperator hκ _ (conservativeStatePath_density_floor hz) hA]
  simp only [fderiv_fullFluxPathMomentOperator_flux_independent hκ]
  rfl

theorem borderedBGKMap_phase_chart {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) :
    (borderedBGKMap n z).2 = (conservativeChartPath n z).1 0 -
      sonicVolume (gasDimension n) (upstreamSpeed n z.1) := by
  rw [borderedBGKMap_phase_eq hz]
  change 1 / (conservativeStatePathBCF n z 0).1 - _ =
    (Ring.inverse (splitConservativePathL (conservativeStatePathBCF n z)).1) 0 - _
  rw [pathInverse_apply (conservativeStatePath_density_floor hz), one_div]
  rfl

theorem borderedBGKDerivative_phase_chart {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) (w : ConservativeDeviation) :
    (borderedBGKDerivative n z w).2 = (continuationChartDerivative n z w).1 0 := by
  let E : FluxPath →L[ℝ] ℝ := (BoundedContinuousFunction.evalCLM ℝ (0 : ℝ)).comp
    (ContinuousLinearMap.fst ℝ ScalarPath NoncenterPath)
  have hr := (E.hasFDerivAt.comp z.2 (hasFDerivAt_continuationChart_fiber hz)).sub_const
    (sonicVolume (gasDimension n) (upstreamSpeed n z.1))
  have he : (fun v : ConservativeDeviation => (borderedBGKMap n (z.1, v)).2) =ᶠ[𝓝 z.2]
      (fun v => E (conservativeChartPath n (z.1, v)) -
        sonicVolume (gasDimension n) (upstreamSpeed n z.1)) := by
    have hd : ∀ᶠ v : ConservativeDeviation in 𝓝 z.2, (z.1, v) ∈ ConservativeContinuationDomain n :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually
        ((isOpen_conservativeContinuationDomain n).mem_nhds hz)
    filter_upwards [hd] with v hv
    exact borderedBGKMap_phase_chart hv
  exact congrArg (fun L : ConservativeDeviation →L[ℝ] ℝ => L w)
    ((hasFDerivAt_borderedBGK_fiber hz).snd.unique (hr.congr_of_eventuallyEq he))

/-- Transfer of the actual flux-coordinate phase-kernel property to the original
bordered operator, without any regularity assumption on its C₀ directions. -/
theorem borderedBGKDerivative_injective_of_flux_kernel {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {z : ℝ × ConservativeDeviation} (hz : z ∈ ConservativeContinuationDomain n)
    (hA : conservativeChartPath n z ∈ FluxPathGaussianDomain n κ)
    (hker : ∀ V : FluxPath, FluxZeroEnds V → V.1 0 = 0 →
      longitudinalMomentPathL n
        (fderiv ℝ (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n (upstreamSpeed n z.1)))
          (conservativeChartPath n z) V) = 0 → V = 0) :
    Function.Injective (borderedBGKDerivative n z) := by
  suffices hk : ∀ w, borderedBGKDerivative n z w = 0 → w = 0 by
    intro u v huv
    exact sub_eq_zero.mp (hk (u-v) (by rw [map_sub, huv, sub_self]))
  intro w hw
  have hp : (continuationChartDerivative n z w).1 0 = 0 := by
    rw [← borderedBGKDerivative_phase_chart hz, hw]
    rfl
  have hm := borderedBGKDerivative_moment_flux hκ hz hA w
  rw [hw] at hm
  have he : longitudinalMomentPathL n
      (fderiv ℝ (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n (upstreamSpeed n z.1)))
        (conservativeChartPath n z) (continuationChartDerivative n z w)) = 0 := by
    apply fluxPath_eq_of_evaluation
    intro x
    have hx := congrArg (fun U : ConservativePath => U x) hm
    simpa only [Prod.fst_zero, map_zero, assembleConservativePathL_apply, zero_apply] using hx.symm
  apply continuationChartDerivative_injective hz
  rw [map_zero]
  exact hker _ (continuationChartDerivative_zero_ends hz w) hp he

end BGK

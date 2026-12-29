module

public import BGK.FluxConvolutionC0

/-! # Actual conservative/flux coordinate derivatives in C₀ -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter
open scoped Topology ContDiff ZeroAtInfty BoundedContinuousFunction

def fluxConservativeState (d : ℝ) (b : FluxState) : ConservativeState :=
  (1 / b.1, (b.2.1, (d * b.2.2 - (d - 1) * b.2.1 ^ 2 * b.1) / 2))

def conservativeFluxState (d : ℝ) (U : ConservativeState) : FluxState :=
  (1 / U.1, (U.2.1, (2 * U.2.2 + (d - 1) * U.2.1 ^ 2 / U.1) / d))

theorem conservativeFluxState_left_inverse {d : ℝ} (hd : d ≠ 0) {b : FluxState}
    (hb : b.1 ≠ 0) : conservativeFluxState d (fluxConservativeState d b) = b := by
  unfold conservativeFluxState fluxConservativeState
  apply Prod.ext
  · simp
  · apply Prod.ext
    · rfl
    · dsimp only
      field_simp
      <;> ring

theorem conservativeFluxState_right_inverse {d : ℝ} (hd : d ≠ 0) {U : ConservativeState}
    (hU : U.1 ≠ 0) : fluxConservativeState d (conservativeFluxState d U) = U := by
  unfold conservativeFluxState fluxConservativeState
  apply Prod.ext
  · simp
  · apply Prod.ext
    · rfl
    · dsimp only
      field_simp
      <;> ring

theorem contDiffAt_fluxConservativeState (d : ℝ) {b : FluxState} (hb : b.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fluxConservativeState d) b := by
  unfold fluxConservativeState
  fun_prop

theorem contDiffAt_conservativeFluxState (d : ℝ) {U : ConservativeState} (hU : U.1 ≠ 0) :
    ContDiffAt ℝ ∞ (conservativeFluxState d) U := by
  unfold conservativeFluxState
  fun_prop

theorem fderiv_conservativeFluxState_left_inverse {d : ℝ} (hd : d ≠ 0) {b : FluxState}
    (hb : b.1 ≠ 0) :
    (fderiv ℝ (conservativeFluxState d) (fluxConservativeState d b)).comp
      (fderiv ℝ (fluxConservativeState d) b) = ContinuousLinearMap.id ℝ FluxState := by
  have hρ : (fluxConservativeState d b).1 ≠ 0 := one_div_ne_zero hb
  have hc := ((contDiffAt_fluxConservativeState d hb).differentiableAt (by simp)).hasFDerivAt
  have hf := ((contDiffAt_conservativeFluxState d hρ).differentiableAt (by simp)).hasFDerivAt
  have he : (fun z : FluxState => z) =ᶠ[𝓝 b]
      (fun z => conservativeFluxState d (fluxConservativeState d z)) := by
    filter_upwards [continuous_fst.continuousAt.eventually_ne hb] with z hz
    exact (conservativeFluxState_left_inverse hd hz).symm
  exact ((hf.comp b hc).congr_of_eventuallyEq he).unique (hasFDerivAt_id b)

theorem fderiv_conservativeFluxState_right_inverse {d : ℝ} (hd : d ≠ 0) {b : FluxState}
    (hb : b.1 ≠ 0) :
    (fderiv ℝ (fluxConservativeState d) b).comp
      (fderiv ℝ (conservativeFluxState d) (fluxConservativeState d b)) =
        ContinuousLinearMap.id ℝ ConservativeState := by
  let U := fluxConservativeState d b
  have hρ : U.1 ≠ 0 := one_div_ne_zero hb
  have hc := ((contDiffAt_fluxConservativeState d hb).differentiableAt (by simp)).hasFDerivAt
  have hf := ((contDiffAt_conservativeFluxState d hρ).differentiableAt (by simp)).hasFDerivAt
  have hCu : HasFDerivAt (fluxConservativeState d) (fderiv ℝ (fluxConservativeState d) b)
      (conservativeFluxState d U) := by rw [conservativeFluxState_left_inverse hd hb]; exact hc
  have he : (fun z : ConservativeState => z) =ᶠ[𝓝 U]
      (fun z => fluxConservativeState d (conservativeFluxState d z)) := by
    filter_upwards [continuous_fst.continuousAt.eventually_ne hρ] with z hz
    exact (conservativeFluxState_right_inverse hd hz).symm
  exact ((hCu.comp U hf).congr_of_eventuallyEq he).unique (hasFDerivAt_id U)

def fluxConservativeDerivativeEquiv {d : ℝ} (hd : d ≠ 0) {b : FluxState} (hb : b.1 ≠ 0) :
    FluxState ≃L[ℝ] ConservativeState :=
  ContinuousLinearEquiv.equivOfInverse' (fderiv ℝ (fluxConservativeState d) b)
    (fderiv ℝ (conservativeFluxState d) (fluxConservativeState d b))
    (fderiv_conservativeFluxState_right_inverse hd hb) (fderiv_conservativeFluxState_left_inverse hd hb)

theorem conservativeFluxPath_eval (d : ℝ) {U : FluxPath} (hU : U.1 ∈ PositiveScalarPaths) (x : ℝ) :
    fluxEvaluationL x (conservativeFluxPath d U) = conservativeFluxState d (fluxEvaluationL x U) := by
  simp only [conservativeFluxPath, conservativeFluxState, fluxEvaluationL_apply, pathInverse_apply hU,
    smul_apply, add_apply, mul_apply, pow_apply, smul_eq_mul]
  apply Prod.ext
  · simp [one_div]
  · apply Prod.ext
    · rfl
    · dsimp only
      ring

theorem fderiv_conservativeFluxPath_eval (d : ℝ) {U : FluxPath}
    (hU : U.1 ∈ PositiveScalarPaths) (W : FluxPath) (x : ℝ) :
    fluxEvaluationL x (fderiv ℝ (conservativeFluxPath d) U W) =
      fderiv ℝ (conservativeFluxState d) (fluxEvaluationL x U) (fluxEvaluationL x W) := by
  have hpath := (fluxEvaluationL x).hasFDerivAt.comp U
    ((contDiffAt_conservativeFluxPath d hU).differentiableAt (by simp)).hasFDerivAt
  have hfinite := ((contDiffAt_conservativeFluxState d
    (positiveScalarPath_pos hU x).ne').differentiableAt (by simp)).hasFDerivAt.comp U
      (fluxEvaluationL x).hasFDerivAt
  have he : (fun V => conservativeFluxState d (fluxEvaluationL x V)) =ᶠ[𝓝 U]
      (fun V => fluxEvaluationL x (conservativeFluxPath d V)) := by
    filter_upwards [(isOpen_positiveScalarPaths.preimage continuous_fst).mem_nhds hU] with V hV
    exact (conservativeFluxPath_eval d hV x).symm
  exact congrArg (fun L : FluxPath →L[ℝ] FluxState => L W)
    ((hpath.congr_of_eventuallyEq he).unique hfinite)

/-- Pointwise application of a finite-dimensional linear map on the original C₀ space. -/
def constantStateC0L (L : ConservativeState →L[ℝ] ConservativeState) :
    ConservativeDeviation →L[ℝ] ConservativeDeviation := by
  let A : ConservativeDeviation →ₗ[ℝ] ConservativeDeviation :=
    { toFun := fun w =>
        { toFun := fun x => L (w x)
          continuous_toFun := L.continuous.comp w.continuous
          zero_at_infty' := by simpa only [map_zero, Function.comp_def] using (L.continuous.tendsto (0 : ConservativeState)).comp (zero_at_infty w) }
      map_add' := fun u v => by apply ZeroAtInftyContinuousMap.ext; intro x; exact L.map_add _ _
      map_smul' := fun c w => by apply ZeroAtInftyContinuousMap.ext; intro x; exact L.map_smul _ _ }
  refine A.mkContinuous ‖L‖ fun w => ?_
  change ‖(L.compLeftContinuousBounded ℝ) w.toBCF‖ ≤ _
  exact (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun x =>
    (L.le_opNorm (w x)).trans (mul_le_mul_of_nonneg_left (w.toBCF.norm_coe_le_norm x) (norm_nonneg L))

@[simp] theorem constantStateC0L_apply (L : ConservativeState →L[ℝ] ConservativeState)
    (w : ConservativeDeviation) (x : ℝ) : constantStateC0L L w x = L (w x) := rfl

def constantStateC0Equiv (E : ConservativeState ≃L[ℝ] ConservativeState) :
    ConservativeDeviation ≃L[ℝ] ConservativeDeviation :=
  ContinuousLinearEquiv.equivOfInverse (constantStateC0L E.toContinuousLinearMap)
    (constantStateC0L E.symm.toContinuousLinearMap)
    (fun w => by apply ZeroAtInftyContinuousMap.ext; intro x; exact E.symm_apply_apply (w x))
    (fun w => by apply ZeroAtInftyContinuousMap.ext; intro x; exact E.apply_symm_apply (w x))

def conservativeFluxC0DerivativeEquiv {d : ℝ} (hd : d ≠ 0) {b : FluxState} (hb : b.1 ≠ 0) :
    ConservativeDeviation ≃L[ℝ] ConservativeDeviation :=
  constantStateC0Equiv (fluxConservativeDerivativeEquiv hd hb).symm

/-- The coordinate isomorphism is exactly the derivative of the actual
Banach conservative-to-flux chart on arbitrary continuous C₀ directions. -/
theorem conservativeFluxC0DerivativeEquiv_actual {d : ℝ} (hd : d ≠ 0) {b : FluxState}
    (hy : 0 < b.1) (w : ConservativeDeviation) :
    splitConservativePathL (conservativeFluxC0DerivativeEquiv hd hy.ne' w).toBCF =
      fderiv ℝ (conservativeFluxPath d)
        (constantFluxPath (fluxConservativeState d b).1 (fluxConservativeState d b).2.1
          (fluxConservativeState d b).2.2) (splitConservativePathL w.toBCF) := by
  have hr : 0 < (fluxConservativeState d b).1 := one_div_pos.mpr hy
  have hρ : (constantFluxPath (fluxConservativeState d b).1 (fluxConservativeState d b).2.1
      (fluxConservativeState d b).2.2).1 ∈ PositiveScalarPaths :=
    ⟨_, hr, fun _ => le_rfl⟩
  have he (x : ℝ) := fderiv_conservativeFluxPath_eval d hρ (splitConservativePathL w.toBCF) x
  apply Prod.ext
  · ext x; exact (congrArg Prod.fst (he x)).symm
  · apply Prod.ext
    · ext x; exact (congrArg (fun a : FluxState => a.2.1) (he x)).symm
    · ext x; exact (congrArg (fun a : FluxState => a.2.2) (he x)).symm

end BGK

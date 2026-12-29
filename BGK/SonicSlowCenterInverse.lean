module

public import BGK.SonicReducedSpatial

/-! # Slow conjugation of the actual scalar center inverse -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

attribute [local irreducible] fluxSonicPhysicalInverseL

local instance : NormedAddCommGroup (FluxPath →L[ℝ] FluxPath) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
local instance (n : ℕ) : NormedAddCommGroup (CollisionMomentPaths n →L[ℝ] ScalarPath) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)

def sonicSlowCenterSolverL {n : ℕ} {m : ℝ} (hm : 0 < m) (a : ℝ) :
    CollisionMomentPaths n →L[ℝ] ScalarPath :=
  (pathScaleL ℝ a⁻¹).comp ((sonicCenterSolverL (n := n) hm).comp (collisionScaleL n a))

def energyPathL (n : ℕ) : ScalarPath →L[ℝ] CollisionMomentPaths n :=
  ContinuousLinearMap.pi fun i => collisionEnergyVector n i • ContinuousLinearMap.id ℝ ScalarPath

@[simp] theorem energyPathL_apply (n : ℕ) (q : ScalarPath) (i : CollisionIndex n) :
    energyPathL n q i = collisionEnergyVector n i • q := rfl

theorem norm_longitudinalMomentPathL_apply_le {n : ℕ} (V : CollisionMomentPaths n) :
    ‖longitudinalMomentPathL n V‖ ≤ ‖V‖ := by
  change max ‖V none‖ (max ‖V (some (some 0))‖ ‖V (some none)‖) ≤ ‖V‖
  exact max_le (norm_le_pi_norm V _) (max_le (norm_le_pi_norm V _) (norm_le_pi_norm V _))

theorem sonicCenterSolverL_norm_bound {n : ℕ} {m : ℝ} (hm : 0 < m) :
    ‖sonicCenterSolverL (n := n) hm‖ ≤
      (‖fluxRealPartPathL‖ * ‖complexifyFluxPathL‖) *
        (fluxSonicInverseConvolution (n := n) hm).weightedNorm 1 := by
  apply le_trans ?_ (fluxSonicPhysicalInverseL_norm_bound hm)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro V
  change ‖(fluxSonicPhysicalInverseL (n := n) hm (longitudinalMomentPathL n V)).1‖ ≤ _
  exact (norm_fst_le _).trans ((fluxSonicPhysicalInverseL (n := n) hm).le_opNorm_of_le
    (norm_longitudinalMomentPathL_apply_le V))

theorem sonicSlowCenterSolverL_norm_le {n : ℕ} {m : ℝ} (hm : 0 < m) (a : ℝ) :
    ‖sonicSlowCenterSolverL (n := n) hm a‖ ≤ ‖sonicCenterSolverL (n := n) hm‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro V
  exact (norm_pathScaleL_le ℝ a⁻¹ _).trans
    ((sonicCenterSolverL (n := n) hm).le_opNorm_of_le (norm_collisionScaleL_le n a V))

theorem sonicSlowCenterSolverL_reconstruct {n : ℕ} {m a : ℝ} (hm : 0 < m) (ha : a ≠ 0)
    (V : CollisionMomentPaths n) :
    pathScaleL ℝ a (sonicSlowCenterSolverL (n := n) hm a V) =
      sonicCenterSolverL (n := n) hm (collisionScaleL n a V) := by
  change pathScaleL ℝ a (pathScaleL ℝ a⁻¹ _) = _
  rw [pathScaleL_mul, mul_inv_cancel₀ ha, pathScaleL_one]
  rfl

theorem sonicSlowCenterSolverL_translate {n : ℕ} {m a : ℝ} (hm : 0 < m) (ha : a ≠ 0)
    (V : CollisionMomentPaths n) (s : ℝ) :
    sonicSlowCenterSolverL (n := n) hm a (collisionTranslateL n s V) =
      pathTranslateL ℝ s (sonicSlowCenterSolverL (n := n) hm a V) := by
  unfold sonicSlowCenterSolverL
  simp only [ContinuousLinearMap.comp_apply]
  rw [collisionScaleL_translate ha, sonicCenterSolverL_translate,
    pathScaleL_translate (inv_ne_zero ha)]
  congr 2
  field_simp

theorem sonicSlowCenterSolverL_hasDerivAt {n : ℕ} {m a : ℝ} (hm : 0 < m) (ha : a ≠ 0)
    {V V' : CollisionMomentPaths n}
    (hd : HasDerivAt (fun s => collisionTranslateL n s V) V' 0) (x : ℝ) :
    HasDerivAt (sonicSlowCenterSolverL (n := n) hm a V)
      (sonicSlowCenterSolverL (n := n) hm a V' x) x := by
  apply hasDerivAt_path_of_orbit (x := x)
  simpa only [Function.comp_def, sonicSlowCenterSolverL_translate hm ha] using
    (sonicSlowCenterSolverL (n := n) hm a).hasFDerivAt.comp_hasDerivAt 0 hd

/-- Constant energy forcing is evaluated by the proved mass of the actual
spatial inverse, not by an assumed diffusion normalization. -/
theorem sonicCenterSolverL_energy_const {n : ℕ} {m : ℝ} (hm : 0 < m) (c : ℝ) :
    sonicCenterSolverL (n := n) hm (energyPathL n (BoundedContinuousFunction.const ℝ c)) =
      BoundedContinuousFunction.const ℝ ((weakDiffusion (gasDimension n) m)⁻¹ * c) := by
  have he : longitudinalMomentPathL n (energyPathL n (BoundedContinuousFunction.const ℝ c)) =
      constantFluxPath 0 0 c := by
    ext x <;> simp [longitudinalMomentPathL, energyPathL, collisionEnergyVector, constantFluxPath]
  ext x
  change (fluxEvaluationL x (fluxSonicPhysicalInverseL (n := n) hm
    (longitudinalMomentPathL n (energyPathL n (BoundedContinuousFunction.const ℝ c))))).1 = _
  rw [he, fluxSonicPhysicalInverseL_convolution]
  change (fluxRealOperatorL (fluxSonicInverseConvolution (n := n) hm).constant (0, (0, c)) +
    ∫ t, fluxRealOperatorL ((fluxSonicInverseConvolution (n := n) hm).density t) (0, (0, c))).1 = _
  rw [← ContinuousLinearMap.integral_apply (fluxRealConvolutionL_integrable _), ← add_apply]
  have hc : (0, (0, c)) = c • ((0, (0, 1)) : FluxState) := by simp
  rw [hc, map_smul]
  change c * _ = _
  rw [fluxSonicPhysicalInverse_mass_energy hm, mul_comm]
  rfl

theorem sonicSlowCenterSolverL_energy_const {n : ℕ} {m : ℝ} (hm : 0 < m) (a c : ℝ) :
    sonicSlowCenterSolverL (n := n) hm a (energyPathL n (BoundedContinuousFunction.const ℝ c)) =
      BoundedContinuousFunction.const ℝ ((weakDiffusion (gasDimension n) m)⁻¹ * c) := by
  have he : collisionScaleL n a (energyPathL n (BoundedContinuousFunction.const ℝ c)) =
      energyPathL n (BoundedContinuousFunction.const ℝ c) := by funext i; ext x; rfl
  simp only [sonicSlowCenterSolverL, ContinuousLinearMap.comp_apply]
  rw [he, sonicCenterSolverL_energy_const]
  rfl

end BGK

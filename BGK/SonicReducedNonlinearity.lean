module

public import BGK.SonicSlaveNonlinearError
public import BGK.SonicScaledCenterError

/-! # The actual total nonlinearity after slave reconstruction and slow scaling -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set Metric
open scoped Topology ContDiff BoundedContinuousFunction

attribute [local irreducible] sonicSlaveSolverL fluxSonicPhysicalInverseL
namespace BGKSlaveMapData
variable {n : ℕ} {κ m M R : ℝ} {hκ : 0 < κ} {hm : 0 < m}

/-- Includes the actual slave inside the nonlinear BGK map. -/
def totalNonlinearity (D : BGKSlaveMapData n κ hκ m hm M R) (w : ScalarPath) : CollisionMomentPaths n :=
  fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)
    (amplitude (gasDimension n) m • w, D.toFun w)

def reducedNonlinearity (D : BGKSlaveMapData n κ hκ m hm M R) (w : ScalarPath) : CollisionMomentPaths n :=
  (amplitude (gasDimension n) m ^ 2)⁻¹ • collisionScaleL n (amplitude (gasDimension n) m)⁻¹
    (D.totalNonlinearity (pathScaleL ℝ (amplitude (gasDimension n) m) w))

/-- The exact error from the Burgers quadratic in the slow variable. -/
def reducedEulerError (D : BGKSlaveMapData n κ hκ m hm M R) (w : ScalarPath) : CollisionMomentPaths n :=
  D.reducedNonlinearity w + fun i => (sonicEnergyCoefficient n m * collisionEnergyVector n i) • (w * w)

def scaledSlaveError (D : BGKSlaveMapData n κ hκ m hm M R) (w : ScalarPath) : CollisionMomentPaths n :=
  (amplitude (gasDimension n) m ^ 2)⁻¹ • collisionScaleL n (amplitude (gasDimension n) m)⁻¹
    (D.nonlinearError (pathScaleL ℝ (amplitude (gasDimension n) m) w))

theorem totalNonlinearity_smooth (D : BGKSlaveMapData n κ hκ m hm M R)
    {w : ScalarPath} (hw : ‖w‖ < M) : ContDiffAt ℝ ∞ D.totalNonlinearity w :=
  (contDiffAt_fluxPathNonlinearRemainder hκ _ _ _ (D.physical w hw.le)).comp w
    (((contDiffAt_id.const_smul (amplitude (gasDimension n) m)).prodMk (D.smooth w hw)))

theorem nonlinearError_smooth (D : BGKSlaveMapData n κ hκ m hm M R)
    {w : ScalarPath} (hw : ‖w‖ < M)
    (hc : sonicFluxPath n m + (amplitude (gasDimension n) m • w, 0) ∈ FluxPathGaussianDomain n κ) :
    ContDiffAt ℝ ∞ D.nonlinearError w :=
  (D.totalNonlinearity_smooth hw).sub
    ((contDiffAt_fluxPathNonlinearRemainder hκ _ _ _ hc).comp w
      ((contDiffAt_id.const_smul (amplitude (gasDimension n) m)).prodMk contDiffAt_const))

theorem reducedNonlinearity_smooth (D : BGKSlaveMapData n κ hκ m hm M R)
    {w : ScalarPath} (hw : ‖w‖ < M) : ContDiffAt ℝ ∞ D.reducedNonlinearity w := by
  let a := amplitude (gasDimension n) m
  have hsw : ‖pathScaleL ℝ a w‖ < M := (norm_pathScaleL_le ℝ a w).trans_lt hw
  exact (((collisionScaleL n a⁻¹).contDiff.contDiffAt.comp w
    ((D.totalNonlinearity_smooth hsw).comp w (pathScaleL ℝ a).contDiff.contDiffAt)).const_smul ((a ^ 2)⁻¹ : ℝ))

/-- Algebraic decomposition retaining both the actual transport error and
all slave dependence. No approximation or omitted variation is involved. -/
theorem reducedEulerError_decomposition (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : amplitude (gasDimension n) m ≠ 0) (w : ScalarPath) :
    D.reducedEulerError w = scaledSonicCenterError κ hκ m (amplitude (gasDimension n) m) w + D.scaledSlaveError w := by
  let a := amplitude (gasDimension n) m
  let N := fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)
  let u := pathScaleL ℝ a w
  funext i
  apply BoundedContinuousFunction.ext
  intro x
  change (a ^ 2)⁻¹ * N (a • u, D.toFun u) i (a⁻¹ * x) +
      (sonicEnergyCoefficient n m * collisionEnergyVector n i) * (w x * w x) =
    (a ^ 2)⁻¹ * (N (a • u, 0) i (a⁻¹ * x) +
      (sonicEnergyCoefficient n m * collisionEnergyVector n i) *
        ((a * w (a * (a⁻¹ * x))) * (a * w (a * (a⁻¹ * x))))) +
      (a ^ 2)⁻¹ * (N (a • u, D.toFun u) i (a⁻¹ * x) - N (a • u, 0) i (a⁻¹ * x))
  have ha' : a ≠ 0 := ha
  rw [← mul_assoc a a⁻¹ x, mul_inv_cancel₀ ha', one_mul]
  field_simp
  <;> ring

theorem scaledSlaveError_smooth (D : BGKSlaveMapData n κ hκ m hm M R)
    {w : ScalarPath} (hw : ‖w‖ < M)
    (hc : sonicFluxPath n m + (amplitude (gasDimension n) m • pathScaleL ℝ (amplitude (gasDimension n) m) w, 0)
      ∈ FluxPathGaussianDomain n κ) : ContDiffAt ℝ ∞ D.scaledSlaveError w := by
  let a := amplitude (gasDimension n) m
  have hsw : ‖pathScaleL ℝ a w‖ < M := (norm_pathScaleL_le ℝ a w).trans_lt hw
  exact (((collisionScaleL n a⁻¹).contDiff.contDiffAt.comp w
    ((D.nonlinearError_smooth hsw hc).comp w (pathScaleL ℝ a).contDiff.contDiffAt)).const_smul ((a ^ 2)⁻¹ : ℝ))

theorem reducedEulerError_fderiv_decomposition (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : amplitude (gasDimension n) m ≠ 0) {w : ScalarPath} (hw : ‖w‖ < M)
    (hc : sonicFluxPath n m + (amplitude (gasDimension n) m • pathScaleL ℝ (amplitude (gasDimension n) m) w, 0)
      ∈ FluxPathGaussianDomain n κ) (v : ScalarPath) :
    fderiv ℝ D.reducedEulerError w v =
      fderiv ℝ (scaledSonicCenterError (n := n) κ hκ m (amplitude (gasDimension n) m)) w v +
        fderiv ℝ D.scaledSlaveError w v := by
  let a := amplitude (gasDimension n) m
  have hE := (hasFDerivAt_sonicCenterTransportError hκ hm.ne' D.base_mem hc).differentiableAt
  have hF : DifferentiableAt ℝ (scaledSonicCenterError (n := n) κ hκ m a) w :=
    (((collisionScaleL n a⁻¹).differentiableAt.comp w
      (hE.comp w (a • pathScaleL ℝ a).differentiableAt)).const_smul ((a ^ 2)⁻¹ : ℝ))
  have he : D.reducedEulerError = fun u => scaledSonicCenterError κ hκ m a u + D.scaledSlaveError u :=
    funext (D.reducedEulerError_decomposition ha)
  rw [he, fderiv_fun_add hF ((D.scaledSlaveError_smooth hw hc).differentiableAt (by simp))]
  rfl

theorem scaledSlaveError_fderiv (D : BGKSlaveMapData n κ hκ m hm M R)
    {w : ScalarPath} (hw : ‖w‖ < M)
    (hc : sonicFluxPath n m + (amplitude (gasDimension n) m • pathScaleL ℝ (amplitude (gasDimension n) m) w, 0)
      ∈ FluxPathGaussianDomain n κ) (v : ScalarPath) :
    fderiv ℝ D.scaledSlaveError w v =
      (amplitude (gasDimension n) m ^ 2)⁻¹ • collisionScaleL n (amplitude (gasDimension n) m)⁻¹
        (fderiv ℝ D.nonlinearError (pathScaleL ℝ (amplitude (gasDimension n) m) w)
          (pathScaleL ℝ (amplitude (gasDimension n) m) v)) := by
  let a := amplitude (gasDimension n) m
  let T := pathScaleL ℝ a
  let U := (a ^ 2)⁻¹ • collisionScaleL n a⁻¹
  have hsw : ‖T w‖ < M := (norm_pathScaleL_le ℝ a w).trans_lt hw
  have hd : HasFDerivAt D.scaledSlaveError
      (U.comp ((fderiv ℝ D.nonlinearError (T w)).comp T)) w :=
    U.hasFDerivAt.comp w (((D.nonlinearError_smooth hsw hc).differentiableAt (by simp)).hasFDerivAt.comp w T.hasFDerivAt)
  rw [hd.fderiv]
  rfl

theorem scaledSlaveError_bounds (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : 0 < amplitude (gasDimension n) m) {C : ℝ} (hC : 0 ≤ C)
    (he : ∀ w : ScalarPath, ‖w‖ < M →
      ‖D.nonlinearError w‖ ≤ C * amplitude (gasDimension n) m ^ 3 ∧
      ∀ v : ScalarPath, ‖fderiv ℝ D.nonlinearError w v‖ ≤ C * amplitude (gasDimension n) m ^ 3 * ‖v‖)
    {w : ScalarPath} (hw : ‖w‖ < M)
    (hc : sonicFluxPath n m + (amplitude (gasDimension n) m • pathScaleL ℝ (amplitude (gasDimension n) m) w, 0)
      ∈ FluxPathGaussianDomain n κ) :
    ‖D.scaledSlaveError w‖ ≤ C * amplitude (gasDimension n) m ∧
      ∀ v : ScalarPath, ‖fderiv ℝ D.scaledSlaveError w v‖ ≤ C * amplitude (gasDimension n) m * ‖v‖ := by
  let a := amplitude (gasDimension n) m
  have ha' : 0 < a := ha
  have hsw : ‖pathScaleL ℝ a w‖ < M := (norm_pathScaleL_le ℝ a w).trans_lt hw
  obtain ⟨hv, hd⟩ := he _ hsw
  have hU (V : CollisionMomentPaths n) : ‖(a ^ 2)⁻¹ • collisionScaleL n a⁻¹ V‖ ≤ (a ^ 2)⁻¹ * ‖V‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg a))]
    exact mul_le_mul_of_nonneg_left (norm_collisionScaleL_le n _ V) (by positivity)
  constructor
  · calc
      _ ≤ (a ^ 2)⁻¹ * ‖D.nonlinearError (pathScaleL ℝ a w)‖ := hU _
      _ ≤ (a ^ 2)⁻¹ * (C * a ^ 3) := mul_le_mul_of_nonneg_left hv (by positivity)
      _ = _ := by change _ = C * a; field_simp
  · intro v
    rw [D.scaledSlaveError_fderiv hw hc]
    calc
      _ ≤ (a ^ 2)⁻¹ * ‖fderiv ℝ D.nonlinearError (pathScaleL ℝ a w) (pathScaleL ℝ a v)‖ := hU _
      _ ≤ (a ^ 2)⁻¹ * (C * a ^ 3 * ‖pathScaleL ℝ a v‖) := mul_le_mul_of_nonneg_left (hd _) (by positivity)
      _ = _ := by rw [norm_pathScaleL ℝ ha'.ne']; change _ = C * a * ‖v‖; field_simp

end BGKSlaveMapData
end BGK

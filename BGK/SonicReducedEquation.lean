module

public import BGK.SonicSlowCenterInverse

/-! # Exact nonlinear scalar equation, equivalent to all BGK moment equations -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology BoundedContinuousFunction

attribute [local irreducible] sonicSlaveSolverL fluxSonicPhysicalInverseL
namespace BGKSlaveMapData
variable {n : ℕ} {κ m M R : ℝ} {hκ : 0 < κ} {hm : 0 < m}

theorem totalNonlinearity_reconstruct (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : amplitude (gasDimension n) m ≠ 0) (w : ScalarPath) :
    D.totalNonlinearity (pathScaleL ℝ (amplitude (gasDimension n) m) w) =
      amplitude (gasDimension n) m ^ 2 • collisionScaleL n (amplitude (gasDimension n) m) (D.reducedNonlinearity w) := by
  let a := amplitude (gasDimension n) m
  funext i
  ext x
  change D.totalNonlinearity (pathScaleL ℝ a w) i x =
    a ^ 2 * ((a ^ 2)⁻¹ * D.totalNonlinearity (pathScaleL ℝ a w) i (a⁻¹ * (a * x)))
  rw [← mul_assoc a⁻¹ a x, inv_mul_cancel₀ ha, one_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 2 ha), one_mul]

theorem centerForcing_reconstruct (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : amplitude (gasDimension n) m ≠ 0) (w : ScalarPath) :
    sonicCenterSolverL (n := n) hm
      (amplitude (gasDimension n) m ^ 2 • sonicForcingPath n m +
        D.totalNonlinearity (pathScaleL ℝ (amplitude (gasDimension n) m) w)) =
      amplitude (gasDimension n) m ^ 2 • pathScaleL ℝ (amplitude (gasDimension n) m)
        (sonicSlowCenterSolverL (n := n) hm (amplitude (gasDimension n) m)
          (sonicForcingPath n m + D.reducedNonlinearity w)) := by
  rw [sonicSlowCenterSolverL_reconstruct hm ha, D.totalNonlinearity_reconstruct ha]
  simp only [map_add, map_smul, smul_add]
  congr 1

/-- This is an equivalence for the actual constructed slave and actual inverse.
The derivative term is the total derivative of n_a, including the slave.
Every collision equation, including transverse components, is recovered. -/
theorem full_equation_iff_reduced_differential (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : amplitude (gasDimension n) m ≠ 0) {w : ScalarPath} (hw : ‖w‖ < M)
    (w' : ScalarPath) (hd : ∀ x, HasDerivAt w (w' x) x) (hu : UniformContinuous w') :
    fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)
      (sonicFluxPath n m +
        (amplitude (gasDimension n) m • pathScaleL ℝ (amplitude (gasDimension n) m) w,
          D.toFun (pathScaleL ℝ (amplitude (gasDimension n) m) w))) = 0 ↔
      ∀ z, w' z + sonicSlowCenterSolverL (n := n) hm (amplitude (gasDimension n) m)
        (sonicForcingPath n m + D.reducedNonlinearity w) z -
        amplitude (gasDimension n) m * sonicSlowCenterSolverL (n := n) hm (amplitude (gasDimension n) m)
          (fderiv ℝ D.reducedNonlinearity w w') z = 0 := by
  let a := amplitude (gasDimension n) m
  let u := pathScaleL ℝ a w
  let B := sonicSlowCenterSolverL (n := n) hm a
  let q := B (sonicForcingPath n m + D.reducedNonlinearity w)
  let q' := B (fderiv ℝ D.reducedNonlinearity w w')
  have huM : ‖u‖ ≤ M := ((norm_pathScaleL_le ℝ a w).trans_lt hw).le
  rw [sonic_full_equation_iff_center hκ hm D.base_mem _ (D.physical u huM) (D.equation u huM)]
  change transportPathL (-1) (a • u) - a • u +
    sonicCenterSolverL (n := n) hm (a ^ 2 • sonicForcingPath n m + D.totalNonlinearity u) = 0 ↔ _
  rw [D.centerForcing_reconstruct ha]
  have hforce (s : ℝ) : collisionTranslateL n s (sonicForcingPath n m) = sonicForcingPath n m := by
    funext i; ext x; rfl
  have hv : HasDerivAt (fun s => collisionTranslateL n s
      (sonicForcingPath n m + D.reducedNonlinearity w))
        (fderiv ℝ D.reducedNonlinearity w w') 0 := by
    simpa only [map_add, hforce] using
      (D.reducedNonlinearity_hasDerivAt_orbit ha hw w' hd hu).const_add (sonicForcingPath n m)
  have hq (x : ℝ) : HasDerivAt q (q' x) x := sonicSlowCenterSolverL_hasDerivAt hm ha hv x
  have hG (x : ℝ) : HasDerivAt (a ^ 2 • pathScaleL ℝ a q) ((a ^ 3 • pathScaleL ℝ a q') x) x := by
    convert (hasDerivAt_pathScaleL ℝ (a := a) hq x).const_smul (a ^ 2) using 1
    change a ^ 3 * q' (a * x) = a ^ 2 * (a * q' (a * x))
    ring
  rw [center_resolvent_equation_iff_differential (a • u)
    (a ^ 2 • pathScaleL ℝ a w') (a ^ 2 • pathScaleL ℝ a q)
    (a ^ 3 • pathScaleL ℝ a q') (hasDerivAt_amplitude_pathScale ℝ hd) hG]
  change (∀ x, a ^ 2 * w' (a * x) + a ^ 2 * q (a * x) - a ^ 3 * q' (a * x) = 0) ↔
    ∀ z, w' z + q z - a * q' z = 0
  have hpoint (x : ℝ) : a ^ 2 * w' (a * x) + a ^ 2 * q (a * x) - a ^ 3 * q' (a * x) =
      a ^ 2 * (w' (a * x) + q (a * x) - a * q' (a * x)) := by ring
  simp only [hpoint, mul_eq_zero, pow_ne_zero 2 (show a ≠ 0 from ha), false_or]
  constructor
  · intro h z
    have hh := h (a⁻¹ * z)
    simpa only [← mul_assoc a a⁻¹ z, mul_inv_cancel₀ (show a ≠ 0 from ha), one_mul] using hh
  · intro h x; exact h (a * x)

end BGKSlaveMapData
end BGK

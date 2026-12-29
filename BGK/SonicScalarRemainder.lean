module

public import BGK.SonicSlowEnergyError

/-! # The complete scalar BGK remainder and its total derivative -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology ContDiff BoundedContinuousFunction

attribute [local irreducible] sonicSlowCenterSolverL sonicCenterSolverL fluxSonicPhysicalInverseL

local instance (n : ℕ) : NormedAddCommGroup (ScalarPath →L[ℝ] CollisionMomentPaths n) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
local instance (n : ℕ) : NormedSpace ℝ (ScalarPath →L[ℝ] CollisionMomentPaths n) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)

def sonicCenterEnergyErrorL {n : ℕ} {m : ℝ} (hm : 0 < m) (a : ℝ) : ScalarPath →L[ℝ] ScalarPath :=
  (sonicSlowCenterSolverL (n := n) hm a).comp (energyPathL n) -
    (weakDiffusion (gasDimension n) m)⁻¹ • ContinuousLinearMap.id ℝ ScalarPath

namespace BGKSlaveMapData
variable {n : ℕ} {κ m M R : ℝ} {hκ : 0 < κ} {hm : 0 < m}

theorem reducedEulerError_eq (D : BGKSlaveMapData n κ hκ m hm M R) (w : ScalarPath) :
    D.reducedEulerError w = D.reducedNonlinearity w + sonicEnergyCoefficient n m • energyPathL n (w * w) := by
  funext i
  simp only [reducedEulerError, Pi.add_apply, Pi.smul_apply, energyPathL_apply, smul_smul]

theorem reducedEulerError_smooth (D : BGKSlaveMapData n κ hκ m hm M R)
    {w : ScalarPath} (hw : ‖w‖ < M) : ContDiffAt ℝ ∞ D.reducedEulerError w := by
  have he := funext D.reducedEulerError_eq
  rw [he]
  exact (D.reducedNonlinearity_smooth hw).add
    (((energyPathL n).contDiff.contDiffAt.comp w (contDiffAt_id.mul contDiffAt_id)).const_smul _)

/-- The three terms are respectively the spatial inverse error, the actual
nonlinear Euler error, and the derivative correction from the resolvent. -/
def scalarRemainder (D : BGKSlaveMapData n κ hκ m hm M R) (p : ScalarPath × ScalarPath) : ScalarPath :=
  -sonicEnergyCoefficient n m • (sonicCenterEnergyErrorL (n := n) hm (amplitude (gasDimension n) m) (p.1 * p.1)) +
    sonicSlowCenterSolverL (n := n) hm (amplitude (gasDimension n) m) (D.reducedEulerError p.1) -
    amplitude (gasDimension n) m • sonicSlowCenterSolverL (n := n) hm (amplitude (gasDimension n) m)
      (fderiv ℝ D.reducedNonlinearity p.1 p.2)

theorem scalarRemainder_differentiableAt (D : BGKSlaveMapData n κ hκ m hm M R)
    {p : ScalarPath × ScalarPath} (hp : ‖p.1‖ < M) : DifferentiableAt ℝ D.scalarRemainder p := by
  have hN := ((D.reducedNonlinearity_smooth hp).fderiv_right (m := 1) (by simp)).differentiableAt (by norm_num)
  exact (((sonicCenterEnergyErrorL (n := n) hm (amplitude (gasDimension n) m)).differentiableAt.comp p
    (differentiableAt_fst.mul differentiableAt_fst)).const_smul (-sonicEnergyCoefficient n m)).add
    ((sonicSlowCenterSolverL (n := n) hm (amplitude (gasDimension n) m)).differentiableAt.comp p
      (((D.reducedEulerError_smooth hp).differentiableAt (by simp)).comp p differentiableAt_fst)) |>.sub
      (((sonicSlowCenterSolverL (n := n) hm (amplitude (gasDimension n) m)).differentiableAt.comp p
        ((hN.comp p differentiableAt_fst).clm_apply differentiableAt_snd)).const_smul (amplitude (gasDimension n) m))

theorem fderiv_scalarRemainder_apply (D : BGKSlaveMapData n κ hκ m hm M R)
    {w : ScalarPath} (hw : ‖w‖ < M) (w' v v' : ScalarPath) :
    fderiv ℝ D.scalarRemainder (w, w') (v, v') =
      -sonicEnergyCoefficient n m • sonicCenterEnergyErrorL (n := n) hm (amplitude (gasDimension n) m)
        (v * w + w * v) +
      sonicSlowCenterSolverL (n := n) hm (amplitude (gasDimension n) m) (fderiv ℝ D.reducedEulerError w v) -
      amplitude (gasDimension n) m • sonicSlowCenterSolverL (n := n) hm (amplitude (gasDimension n) m)
        (fderiv ℝ D.reducedNonlinearity w v' + fderiv ℝ (fderiv ℝ D.reducedNonlinearity) w v w') := by
  let P := ContinuousLinearMap.fst ℝ ScalarPath ScalarPath
  let Q := ContinuousLinearMap.snd ℝ ScalarPath ScalarPath
  let B := sonicSlowCenterSolverL (n := n) hm (amplitude (gasDimension n) m)
  let T := sonicCenterEnergyErrorL (n := n) hm (amplitude (gasDimension n) m)
  have hE := ((D.reducedEulerError_smooth hw).differentiableAt (by simp)).hasFDerivAt.comp (w, w') P.hasFDerivAt
  have hN := (((D.reducedNonlinearity_smooth hw).fderiv_right (m := 1)
    (by simp)).differentiableAt (by norm_num)).hasFDerivAt.comp (w, w') P.hasFDerivAt
  have hq := P.hasFDerivAt.mul (P.hasFDerivAt (x := (w, w')))
  have hR := (((T.hasFDerivAt.comp (w, w') hq).const_smul (-sonicEnergyCoefficient n m)).add
    (B.hasFDerivAt.comp (w, w') hE)).sub
      ((B.hasFDerivAt.comp (w, w') (hN.clm_apply Q.hasFDerivAt)).const_smul (amplitude (gasDimension n) m))
  rw [show fderiv ℝ D.scalarRemainder (w, w') = _ from hR.fderiv]
  change -sonicEnergyCoefficient n m • T (w * v + w * v) + B (fderiv ℝ D.reducedEulerError w v) -
    amplitude (gasDimension n) m • B (fderiv ℝ D.reducedNonlinearity w v' +
      fderiv ℝ (fderiv ℝ D.reducedNonlinearity) w v w') = _
  rw [mul_comm v w]

theorem scalarRemainder_equation_identity (D : BGKSlaveMapData n κ hκ m hm M R)
    (w w' : ScalarPath) (z : ℝ) :
    w' z + sonicSlowCenterSolverL (n := n) hm (amplitude (gasDimension n) m)
        (sonicForcingPath n m + D.reducedNonlinearity w) z -
      amplitude (gasDimension n) m * sonicSlowCenterSolverL (n := n) hm (amplitude (gasDimension n) m)
        (fderiv ℝ D.reducedNonlinearity w w') z =
    w' z + (sonicEnergyCoefficient n m / weakDiffusion (gasDimension n) m) * (1 - w z ^ 2) +
      D.scalarRemainder (w, w') z := by
  have hf : sonicForcingPath n m = energyPathL n (BoundedContinuousFunction.const ℝ (sonicEnergyCoefficient n m)) := by
    funext i; ext x; change sonicEnergyCoefficient n m * collisionEnergyVector n i = collisionEnergyVector n i * sonicEnergyCoefficient n m; ring
  simp only [map_add, hf, sonicSlowCenterSolverL_energy_const]
  unfold scalarRemainder sonicCenterEnergyErrorL
  rw [D.reducedEulerError_eq, map_add, map_smul]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, add_apply, smul_eq_mul, mul_apply, BoundedContinuousFunction.const_apply]
  ring

theorem full_equation_iff_scalarRemainder (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : amplitude (gasDimension n) m ≠ 0) {w : ScalarPath} (hw : ‖w‖ < M)
    (w' : ScalarPath) (hd : ∀ x, HasDerivAt w (w' x) x) (hu : UniformContinuous w') :
    fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)
      (sonicFluxPath n m +
        (amplitude (gasDimension n) m • pathScaleL ℝ (amplitude (gasDimension n) m) w,
          D.toFun (pathScaleL ℝ (amplitude (gasDimension n) m) w))) = 0 ↔
      ∀ z, w' z + (sonicEnergyCoefficient n m / weakDiffusion (gasDimension n) m) * (1 - w z ^ 2) +
        D.scalarRemainder (w, w') z = 0 := by
  rw [D.full_equation_iff_reduced_differential ha hw w' hd hu]
  simp_rw [D.scalarRemainder_equation_identity]

end BGKSlaveMapData
end BGK

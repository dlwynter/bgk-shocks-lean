module

public import BGK.SonicScalarRemainder

/-! # Bounds for every term of the actual scalar remainder -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology BoundedContinuousFunction

attribute [local irreducible] sonicSlowCenterSolverL sonicCenterSolverL fluxSonicPhysicalInverseL
local instance (n : ℕ) : NormedAddCommGroup (CollisionMomentPaths n →L[ℝ] ScalarPath) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
local instance (n : ℕ) : NormedAddCommGroup (ScalarPath →L[ℝ] CollisionMomentPaths n) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
local instance (n : ℕ) : NormedSpace ℝ (ScalarPath →L[ℝ] CollisionMomentPaths n) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)

theorem path_square_hasDerivAt (w w' : ScalarPath)
    (hd : ∀ x, HasDerivAt w (w' x) x) (x : ℝ) :
    HasDerivAt (w * w) ((w' * w + w * w') x) x := by
  simpa only [FunLike.coe_mul, Pi.mul_def, add_apply, mul_apply] using (hd x).mul (hd x)

theorem path_square_variation_hasDerivAt (w w' v v' : ScalarPath)
    (hdw : ∀ x, HasDerivAt w (w' x) x) (hdv : ∀ x, HasDerivAt v (v' x) x) (x : ℝ) :
    HasDerivAt (v * w + w * v) ((v' * w + v * w' + (w' * v + w * v')) x) x := by
  simpa only [FunLike.coe_mul, FunLike.coe_add, Pi.mul_def, Pi.add_def, add_apply, mul_apply] using
    ((hdv x).mul (hdw x)).add ((hdw x).mul (hdv x))

namespace BGKSlaveMapData
variable {n : ℕ} {κ m M R : ℝ} {hκ : 0 < κ} {hm : 0 < m}

theorem scalarRemainder_norm_le (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : 0 < amplitude (gasDimension n) m) (hM : 0 ≤ M)
    {B C K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hBN : ‖sonicSlowCenterSolverL (n := n) hm (amplitude (gasDimension n) m)‖ ≤ B)
    (hT : ∀ q q' : ScalarPath, (∀ x, HasDerivAt q (q' x) x) →
      ‖sonicCenterEnergyErrorL (n := n) hm (amplitude (gasDimension n) m) q‖ ≤
        amplitude (gasDimension n) m * B * ‖q'‖)
    {w w' : ScalarPath} (hw : ‖w‖ ≤ M) (hw' : ‖w'‖ ≤ M)
    (hd : ∀ x, HasDerivAt w (w' x) x)
    (hE : ‖D.reducedEulerError w‖ ≤ C * amplitude (gasDimension n) m)
    (hN : ‖fderiv ℝ D.reducedNonlinearity w‖ ≤ K) :
    ‖D.scalarRemainder (w, w')‖ ≤
      (2 * |sonicEnergyCoefficient n m| * B * M ^ 2 + B * C + B * K * M) * amplitude (gasDimension n) m := by
  let a := amplitude (gasDimension n) m
  let S := sonicSlowCenterSolverL (n := n) hm a
  let T := sonicCenterEnergyErrorL (n := n) hm a
  have hq : ‖w' * w + w * w'‖ ≤ 2 * M ^ 2 := by
    calc
      _ ≤ ‖w'‖ * ‖w‖ + ‖w‖ * ‖w'‖ := (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ M * M + M * M := by gcongr
      _ = _ := by ring
  have h₁ : ‖-sonicEnergyCoefficient n m • T (w * w)‖ ≤ (2 * |sonicEnergyCoefficient n m| * B * M ^ 2) * a := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    calc
      _ ≤ |sonicEnergyCoefficient n m| * (a * B * ‖w' * w + w * w'‖) :=
        mul_le_mul_of_nonneg_left (hT _ _ (path_square_hasDerivAt w w' hd)) (abs_nonneg _)
      _ ≤ |sonicEnergyCoefficient n m| * (a * B * (2 * M ^ 2)) := by gcongr
      _ = _ := by ring
  have h₂ : ‖S (D.reducedEulerError w)‖ ≤ (B * C) * a := by
    calc
      _ ≤ ‖S‖ * ‖D.reducedEulerError w‖ := S.le_opNorm _
      _ ≤ B * (C * a) := mul_le_mul hBN hE (norm_nonneg _) hB
      _ = _ := by ring
  have hNv : ‖fderiv ℝ D.reducedNonlinearity w w'‖ ≤ K * M :=
    ((fderiv ℝ D.reducedNonlinearity w).le_opNorm w').trans (mul_le_mul hN hw' (norm_nonneg _) hK)
  have h₃ : ‖a • S (fderiv ℝ D.reducedNonlinearity w w')‖ ≤ (B * K * M) * a := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    calc
      _ ≤ a * (‖S‖ * ‖fderiv ℝ D.reducedNonlinearity w w'‖) := mul_le_mul_of_nonneg_left (S.le_opNorm _) ha.le
      _ ≤ a * (B * (K * M)) := mul_le_mul_of_nonneg_left (mul_le_mul hBN hNv (norm_nonneg _) hB) ha.le
      _ = _ := by ring
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq (by ring))

theorem scalarRemainder_fderiv_norm_le (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : 0 < amplitude (gasDimension n) m) (hM : 0 ≤ M)
    {B C K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hBN : ‖sonicSlowCenterSolverL (n := n) hm (amplitude (gasDimension n) m)‖ ≤ B)
    (hT : ∀ q q' : ScalarPath, (∀ x, HasDerivAt q (q' x) x) →
      ‖sonicCenterEnergyErrorL (n := n) hm (amplitude (gasDimension n) m) q‖ ≤
        amplitude (gasDimension n) m * B * ‖q'‖)
    {w w' : ScalarPath} (hw : ‖w‖ < M) (hw' : ‖w'‖ ≤ M)
    (hdw : ∀ x, HasDerivAt w (w' x) x)
    (hN : ‖fderiv ℝ D.reducedNonlinearity w‖ ≤ K)
    (hNN : ‖fderiv ℝ (fderiv ℝ D.reducedNonlinearity) w‖ ≤ K)
    (v v' : ScalarPath) (hdv : ∀ x, HasDerivAt v (v' x) x)
    (hE : ‖fderiv ℝ D.reducedEulerError w v‖ ≤ C * amplitude (gasDimension n) m * (‖v‖ + ‖v'‖)) :
    ‖fderiv ℝ D.scalarRemainder (w, w') (v, v')‖ ≤
      (2 * |sonicEnergyCoefficient n m| * B * M + B * C + B * K * (M + 1)) *
        amplitude (gasDimension n) m * (‖v‖ + ‖v'‖) := by
  let a := amplitude (gasDimension n) m
  let S := sonicSlowCenterSolverL (n := n) hm a
  let T := sonicCenterEnergyErrorL (n := n) hm a
  have hq : ‖v' * w + v * w' + (w' * v + w * v')‖ ≤ 2 * M * (‖v‖ + ‖v'‖) := by
    calc
      _ ≤ (‖v'‖ * ‖w‖ + ‖v‖ * ‖w'‖) + (‖w'‖ * ‖v‖ + ‖w‖ * ‖v'‖) :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)))
          ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))))
      _ ≤ (‖v'‖ * M + ‖v‖ * M) + (M * ‖v‖ + M * ‖v'‖) := by gcongr <;> exact hw.le
      _ = _ := by ring
  have h₁ : ‖-sonicEnergyCoefficient n m • T (v * w + w * v)‖ ≤
      (2 * |sonicEnergyCoefficient n m| * B * M) * a * (‖v‖ + ‖v'‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    calc
      _ ≤ |sonicEnergyCoefficient n m| * (a * B * ‖v' * w + v * w' + (w' * v + w * v')‖) :=
        mul_le_mul_of_nonneg_left (hT _ _ (path_square_variation_hasDerivAt w w' v v' hdw hdv)) (abs_nonneg _)
      _ ≤ |sonicEnergyCoefficient n m| * (a * B * (2 * M * (‖v‖ + ‖v'‖))) := by gcongr
      _ = _ := by ring
  have h₂ : ‖S (fderiv ℝ D.reducedEulerError w v)‖ ≤ (B * C) * a * (‖v‖ + ‖v'‖) := by
    calc
      _ ≤ ‖S‖ * ‖fderiv ℝ D.reducedEulerError w v‖ := S.le_opNorm _
      _ ≤ B * (C * a * (‖v‖ + ‖v'‖)) := mul_le_mul hBN hE (norm_nonneg _) hB
      _ = _ := by ring
  have hNNv : ‖fderiv ℝ (fderiv ℝ D.reducedNonlinearity) w v w'‖ ≤ K * ‖v‖ * M := by
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ D.reducedNonlinearity) w v‖ * ‖w'‖ := (fderiv ℝ (fderiv ℝ D.reducedNonlinearity) w v).le_opNorm _
      _ ≤ (‖fderiv ℝ (fderiv ℝ D.reducedNonlinearity) w‖ * ‖v‖) * M :=
        mul_le_mul ((fderiv ℝ (fderiv ℝ D.reducedNonlinearity) w).le_opNorm v) hw' (norm_nonneg _) (by positivity)
      _ ≤ K * ‖v‖ * M := by gcongr
  have hNv : ‖fderiv ℝ D.reducedNonlinearity w v'‖ ≤ K * ‖v'‖ :=
    ((fderiv ℝ D.reducedNonlinearity w).le_opNorm v').trans (mul_le_mul_of_nonneg_right hN (norm_nonneg _))
  have hsum : ‖fderiv ℝ D.reducedNonlinearity w v' + fderiv ℝ (fderiv ℝ D.reducedNonlinearity) w v w'‖ ≤
      K * (M + 1) * (‖v‖ + ‖v'‖) := by
    calc
      _ ≤ K * ‖v'‖ + K * ‖v‖ * M := (norm_add_le _ _).trans (add_le_add hNv hNNv)
      _ ≤ K * (M + 1) * (‖v‖ + ‖v'‖) := by
        nlinarith [mul_nonneg hK (norm_nonneg v), mul_nonneg (mul_nonneg hK hM) (norm_nonneg v')]
  have h₃ : ‖a • S (fderiv ℝ D.reducedNonlinearity w v' + fderiv ℝ (fderiv ℝ D.reducedNonlinearity) w v w')‖ ≤
      (B * K * (M + 1)) * a * (‖v‖ + ‖v'‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    calc
      _ ≤ a * (‖S‖ * ‖fderiv ℝ D.reducedNonlinearity w v' + fderiv ℝ (fderiv ℝ D.reducedNonlinearity) w v w'‖) :=
        mul_le_mul_of_nonneg_left (S.le_opNorm _) ha.le
      _ ≤ a * (B * (K * (M + 1) * (‖v‖ + ‖v'‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hBN hsum (norm_nonneg _) hB) ha.le
      _ = _ := by ring
  rw [D.fderiv_scalarRemainder_apply hw]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq (by ring))

end BGKSlaveMapData
end BGK

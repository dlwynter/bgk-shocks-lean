module

public import BGK.SonicReducedErrorBounds
public import BGK.SlaveCompositionBounds

/-! # Quantitative first and second total derivatives of the actual reduced nonlinearity -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set Metric
open scoped Topology ContDiff BoundedContinuousFunction

attribute [local irreducible] sonicSlaveSolverL fluxSonicPhysicalInverseL
local instance : NormedAddCommGroup (ScalarPath →L[ℝ] NoncenterPath) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
local instance : NormedSpace ℝ (ScalarPath →L[ℝ] NoncenterPath) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
local instance (n : ℕ) : NormedAddCommGroup (ScalarPath →L[ℝ] CollisionMomentPaths n) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
local instance (n : ℕ) : NormedSpace ℝ (ScalarPath →L[ℝ] CollisionMomentPaths n) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)

local instance : NormedAddCommGroup (ScalarPath →L[ℝ] (ScalarPath →L[ℝ] NoncenterPath)) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
local instance : NormedSpace ℝ (ScalarPath →L[ℝ] (ScalarPath →L[ℝ] NoncenterPath)) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)

instance scalarCollisionSecondDerivativeNorm (n : ℕ) :
    Norm (ScalarPath →L[ℝ] (ScalarPath →L[ℝ] CollisionMomentPaths n)) :=
  ContinuousLinearMap.hasOpNorm (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := ScalarPath) (F := ScalarPath →L[ℝ] CollisionMomentPaths n)

namespace BGKSlaveMapData
variable {n : ℕ} {κ m M R : ℝ} {hκ : 0 < κ} {hm : 0 < m}

theorem fderiv_fderiv_toFun_normalized (D : BGKSlaveMapData n κ hκ m hm M R)
    {w : ScalarPath} (hw : ‖w‖ < M) :
    fderiv ℝ (fderiv ℝ D.toFun) w = amplitude (gasDimension n) m ^ 2 • fderiv ℝ (fderiv ℝ D.normalized) w := by
  have he : fderiv ℝ D.toFun =ᶠ[𝓝 w]
      fun u => amplitude (gasDimension n) m ^ 2 • fderiv ℝ D.normalized u := by
    filter_upwards [isOpen_ball.mem_nhds (by simpa only [mem_ball, dist_zero_right] using hw : w ∈ ball 0 M)] with u hu
    exact D.fderiv_toFun_normalized (by simpa only [mem_ball, dist_zero_right] using hu)
  have hd := ((D.normalized_smooth hw).fderiv_right (m := 1) (by simp)).differentiableAt (by norm_num)
  exact ((hd.hasFDerivAt.const_smul (amplitude (gasDimension n) m ^ 2)).congr_of_eventuallyEq he).fderiv

theorem norm_fderiv_fderiv_toFun_of_normalized (D : BGKSlaveMapData n κ hκ m hm M R)
    {w : ScalarPath} (hw : ‖w‖ < M) {K : ℝ} (hK : ‖fderiv ℝ (fderiv ℝ D.normalized) w‖ ≤ K) :
    ‖fderiv ℝ (fderiv ℝ D.toFun) w‖ ≤ K * amplitude (gasDimension n) m ^ 2 := by
  rw [D.fderiv_fderiv_toFun_normalized hw, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hK (sq_nonneg (amplitude (gasDimension n) m))

theorem norm_totalNonlinearity_fderiv_le (D : BGKSlaveMapData n κ hκ m hm M R)
    {w : ScalarPath} (hw : ‖w‖ < M) :
    ‖fderiv ℝ D.totalNonlinearity w‖ ≤
      ‖fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m))
        (amplitude (gasDimension n) m • w, D.toFun w)‖ *
          (|amplitude (gasDimension n) m| + ‖fderiv ℝ D.toFun w‖) :=
  norm_fderiv_with_slave_le ((D.smooth w hw).differentiableAt (by simp))
    ((contDiffAt_fluxPathNonlinearRemainder hκ _ _ _ (D.physical w hw.le)).differentiableAt (by simp))

theorem norm_totalNonlinearity_fderiv_fderiv_le (D : BGKSlaveMapData n κ hκ m hm M R)
    {w : ScalarPath} (hw : ‖w‖ < M) :
    ‖fderiv ℝ (fderiv ℝ D.totalNonlinearity) w‖ ≤
      ‖fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m))
        (amplitude (gasDimension n) m • w, D.toFun w)‖ * ‖fderiv ℝ (fderiv ℝ D.toFun) w‖ +
      ‖fderiv ℝ (fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)))
        (amplitude (gasDimension n) m • w, D.toFun w)‖ *
          (|amplitude (gasDimension n) m| + ‖fderiv ℝ D.toFun w‖) ^ 2 :=
  norm_fderiv_fderiv_with_slave_le ((D.smooth w hw).of_le (by simp))
    ((contDiffAt_fluxPathNonlinearRemainder hκ _ _ _ (D.physical w hw.le)).of_le (by simp))

theorem norm_reducedNonlinearity_fderiv_le (D : BGKSlaveMapData n κ hκ m hm M R)
    {w : ScalarPath} (hw : ‖w‖ < M) :
    ‖fderiv ℝ D.reducedNonlinearity w‖ ≤ (amplitude (gasDimension n) m ^ 2)⁻¹ *
      ‖fderiv ℝ D.totalNonlinearity (pathScaleL ℝ (amplitude (gasDimension n) m) w)‖ := by
  let a := amplitude (gasDimension n) m
  let T := pathScaleL ℝ a
  let U := (a ^ 2)⁻¹ • collisionScaleL n a⁻¹
  have hsw : ‖T w‖ < M := (norm_pathScaleL_le ℝ a w).trans_lt hw
  have hU : ‖U‖ ≤ (a ^ 2)⁻¹ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro V
    change ‖(a ^ 2)⁻¹ • collisionScaleL n a⁻¹ V‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg a))]
    exact mul_le_mul_of_nonneg_left (norm_collisionScaleL_le n _ V) (by positivity)
  have hd : HasFDerivAt D.reducedNonlinearity (U.comp ((fderiv ℝ D.totalNonlinearity (T w)).comp T)) w :=
    U.hasFDerivAt.comp w (((D.totalNonlinearity_smooth hsw).differentiableAt (by simp)).hasFDerivAt.comp w T.hasFDerivAt)
  rw [hd.fderiv]
  calc
    _ ≤ ‖U‖ * (‖fderiv ℝ D.totalNonlinearity (T w)‖ * ‖T‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg U))
    _ ≤ (a ^ 2)⁻¹ * (‖fderiv ℝ D.totalNonlinearity (T w)‖ * 1) := by
      gcongr
      exact pathScaleL_norm_le ℝ a
    _ = _ := by rw [mul_one]

theorem norm_reducedNonlinearity_fderiv_fderiv_le (D : BGKSlaveMapData n κ hκ m hm M R)
    {w : ScalarPath} (hw : ‖w‖ < M) :
    ‖fderiv ℝ (fderiv ℝ D.reducedNonlinearity) w‖ ≤ (amplitude (gasDimension n) m ^ 2)⁻¹ *
      ‖fderiv ℝ (fderiv ℝ D.totalNonlinearity) (pathScaleL ℝ (amplitude (gasDimension n) m) w)‖ := by
  let a := amplitude (gasDimension n) m
  let T := pathScaleL ℝ a
  let U := (a ^ 2)⁻¹ • collisionScaleL n a⁻¹
  have hsw : ‖T w‖ < M := (norm_pathScaleL_le ℝ a w).trans_lt hw
  have hU : ‖U‖ ≤ (a ^ 2)⁻¹ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro V
    change ‖(a ^ 2)⁻¹ • collisionScaleL n a⁻¹ V‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg a))]
    exact mul_le_mul_of_nonneg_left (norm_collisionScaleL_le n _ V) (by positivity)
  have hf : ContDiffAt ℝ 2 D.totalNonlinearity (T w) := (D.totalNonlinearity_smooth hsw).of_le (by simp)
  change ‖fderiv ℝ (fderiv ℝ (U ∘ (D.totalNonlinearity ∘ T))) w‖ ≤ _
  calc
    _ ≤ ‖U‖ * ‖fderiv ℝ (fderiv ℝ (D.totalNonlinearity ∘ T)) w‖ :=
      norm_second_postcomp_clm_le (hf.comp w T.contDiff.contDiffAt) U
    _ ≤ ‖U‖ * (‖fderiv ℝ (fderiv ℝ D.totalNonlinearity) (T w)‖ * ‖T‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (norm_second_precomp_clm_le T hf) (norm_nonneg U)
    _ ≤ (a ^ 2)⁻¹ * (‖fderiv ℝ (fderiv ℝ D.totalNonlinearity) (T w)‖ * 1 ^ 2) := by
      gcongr
      exact pathScaleL_norm_le ℝ a
    _ = _ := by rw [one_pow, mul_one]

end BGKSlaveMapData
end BGK

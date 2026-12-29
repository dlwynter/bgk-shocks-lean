module

public import BGK.SonicSlaveSecondDerivative

/-! # The actual normalized slave with uniform bounds through two derivatives -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set
open scoped Topology ContDiff BoundedContinuousFunction

local instance : NormedAddCommGroup (ScalarPath →L[ℝ] NoncenterPath) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
local instance : NormedSpace ℝ (ScalarPath →L[ℝ] NoncenterPath) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
local instance : NormedAddCommGroup (ScalarPath →L[ℝ] (ScalarPath →L[ℝ] NoncenterPath)) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
local instance : NormedSpace ℝ (ScalarPath →L[ℝ] (ScalarPath →L[ℝ] NoncenterPath)) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)

theorem norm_inv_sq_smul_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a R : ℝ} (hR : 0 ≤ R) {z : F} (hz : ‖z‖ ≤ R * a ^ 2) :
    ‖(a ^ 2)⁻¹ • z‖ ≤ R := by
  by_cases ha : a = 0
  · simp [ha, hR]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg a))]
    calc
      _ ≤ (a ^ 2)⁻¹ * (R * a ^ 2) := mul_le_mul_of_nonneg_left hz (by positivity)
      _ = R := by field_simp

namespace BGKSlaveMapData

variable {n : ℕ} {κ m M R : ℝ} {hκ : 0 < κ} {hm : 0 < m}

/-- Normalize the actual noncenter variables by the square of the shock amplitude. -/
def normalized (D : BGKSlaveMapData n κ hκ m hm M R) : ScalarPath → NoncenterPath :=
  (amplitude (gasDimension n) m ^ 2)⁻¹ • D.toFun

theorem normalized_norm_le (D : BGKSlaveMapData n κ hκ m hm M R) (hR : 0 ≤ R)
    {w : ScalarPath} (hw : ‖w‖ ≤ M) : ‖D.normalized w‖ ≤ R :=
  norm_inv_sq_smul_le hR (D.norm_bound w hw)

/-- This also holds at the threshold: the proved norm bound forces the
unnormalized slave to vanish there. -/
theorem normalized_reconstruct (D : BGKSlaveMapData n κ hκ m hm M R)
    {w : ScalarPath} (hw : ‖w‖ ≤ M) :
    amplitude (gasDimension n) m ^ 2 • D.normalized w = D.toFun w := by
  by_cases ha : amplitude (gasDimension n) m = 0
  · have hz : D.toFun w = 0 := norm_eq_zero.mp (le_antisymm
      (by simpa only [ha, zero_pow (by decide : 2 ≠ 0), mul_zero] using D.norm_bound w hw)
      (norm_nonneg _))
    simp [ha, hz]
  · simp only [normalized, Pi.smul_apply, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ ha), one_smul]

theorem normalized_smooth (D : BGKSlaveMapData n κ hκ m hm M R)
    {w : ScalarPath} (hw : ‖w‖ < M) : ContDiffAt ℝ ∞ D.normalized w := by
  exact (D.smooth w hw).const_smul ((amplitude (gasDimension n) m ^ 2)⁻¹ : ℝ)

theorem normalized_fderiv (D : BGKSlaveMapData n κ hκ m hm M R) :
    fderiv ℝ D.normalized = (amplitude (gasDimension n) m ^ 2)⁻¹ • fderiv ℝ D.toFun :=
  fderiv_const_smul_field (𝕜 := ℝ) (R := ℝ) (f := D.toFun) _

theorem normalized_fderiv_fderiv (D : BGKSlaveMapData n κ hκ m hm M R) :
    fderiv ℝ (fderiv ℝ D.normalized) =
      (amplitude (gasDimension n) m ^ 2)⁻¹ • fderiv ℝ (fderiv ℝ D.toFun) := by
  rw [D.normalized_fderiv]
  exact fderiv_const_smul_field (𝕜 := ℝ) (R := ℝ) (f := fderiv ℝ D.toFun) _

end BGKSlaveMapData

/-- A single actual slave map with uniform norm, first derivative and second
derivative bounds, whose reconstructed path solves the actual projected BGK
equation on a nontrivial sonic interval. No nonlinear estimate is assumed. -/
theorem exists_uniform_BGK_normalized_slave (n : ℕ) {M : ℝ} (hM : 0 < M) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ, ∃ δ R K₁ K₂ : ℝ,
      0 < δ ∧ 0 < R ∧ 0 < K₁ ∧ 0 < K₂ ∧
      ∀ m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ), ∃ hm : 0 < m,
        ∃ D : BGKSlaveMapData n κ hκ m hm M R,
          (∀ w : ScalarPath, ‖w‖ ≤ M → ‖D.normalized w‖ ≤ R ∧
            sonicFluxPath n m + (amplitude (gasDimension n) m • w,
              amplitude (gasDimension n) m ^ 2 • D.normalized w) ∈ FluxPathGaussianDomain n κ ∧
            sonicSlaveSolverL (n := n) hm (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)
              (sonicFluxPath n m + (amplitude (gasDimension n) m • w,
                amplitude (gasDimension n) m ^ 2 • D.normalized w))) = 0) ∧
          (∀ w : ScalarPath, ‖w‖ < M → ContDiffAt ℝ ∞ D.normalized w ∧
            ‖fderiv ℝ D.normalized w‖ ≤ K₁ ∧
            ‖fderiv ℝ (fderiv ℝ D.normalized) w‖ ≤ K₂) := by
  obtain ⟨κ, hκ, δ, R, K₁, K₂, hδ, hR, hK₁, hK₂, hs⟩ :=
    exists_uniform_BGK_slave_two_derivatives n hM
  refine ⟨κ, hκ, δ, R, K₁, K₂, hδ, hR, hK₁, hK₂, fun m hm => ?_⟩
  obtain ⟨hm', D, hD⟩ := hs m hm
  refine ⟨hm', D, ?_, ?_⟩
  · intro w hw
    refine ⟨D.normalized_norm_le hR.le hw, ?_⟩
    rw [D.normalized_reconstruct hw]
    exact ⟨D.physical w hw, D.equation w hw⟩
  · intro w hw
    refine ⟨D.normalized_smooth hw, ?_, ?_⟩
    · rw [D.normalized_fderiv]
      exact norm_inv_sq_smul_le (F := ScalarPath →L[ℝ] NoncenterPath) hK₁.le (hD w hw).1
    · rw [D.normalized_fderiv_fderiv]
      exact norm_inv_sq_smul_le (F := ScalarPath →L[ℝ] (ScalarPath →L[ℝ] NoncenterPath)) hK₂.le (hD w hw).2

end BGK

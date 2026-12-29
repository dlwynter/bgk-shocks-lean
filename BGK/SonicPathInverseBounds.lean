module

public import BGK.FluxSonicUniformSlowScale

/-! # Uniform supremum-norm bounds used by the nonlinear BGK reduction -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem PolynomialConvolution.norm_pathL_le (K : PolynomialConvolution E) :
    ‖K.pathL‖ ≤ K.weightedNorm 1 := by
  have hN := K.weightedNorm_nonneg 1
  have hi : (∫ t, ‖K.density t‖) ≤ ∫ t, ‖K.density t‖ * (1 + |t|) ^ 1 := by
    apply integral_mono K.integrable.norm (K.moments 1)
    intro t
    dsimp only
    rw [pow_one]
    nlinarith [norm_nonneg (K.density t), abs_nonneg t]
  apply K.pathL.opNorm_le_bound hN
  intro f
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hN (norm_nonneg f))).mpr
  intro x
  change ‖K.constant (f x) + ∫ t, K.density t (f (x - t))‖ ≤ _
  calc
    _ ≤ ‖K.constant (f x)‖ + ‖∫ t, K.density t (f (x - t))‖ := norm_add_le _ _
    _ ≤ ‖K.constant‖ * ‖f‖ + (∫ t, ‖K.density t‖) * ‖f‖ :=
      add_le_add (K.constant.le_opNorm_of_le (f.norm_coe_le_norm x)) (operatorKernel_path_norm_le K.integrable f x)
    _ ≤ K.weightedNorm 1 * ‖f‖ := by
      dsimp only [PolynomialConvolution.weightedNorm]
      nlinarith [mul_le_mul_of_nonneg_right hi (norm_nonneg f)]

/-- A uniform bound obtained directly from the certified weighted inverse. -/
theorem fluxSonicPhysicalInverseL_norm_bound {n : ℕ} {m : ℝ} (hm : 0 < m) :
    ‖fluxSonicPhysicalInverseL (n := n) hm‖ ≤
      (‖fluxRealPartPathL‖ * ‖complexifyFluxPathL‖) *
        (fluxSonicInverseConvolution (n := n) hm).weightedNorm 1 := by
  unfold fluxSonicPhysicalInverseL
  have hc := ContinuousLinearMap.opNorm_comp_le fluxRealPartPathL
    (((fluxSonicInverseConvolution (n := n) hm).pathL.restrictScalars ℝ).comp complexifyFluxPathL)
  have hc₂ := ContinuousLinearMap.opNorm_comp_le
    ((fluxSonicInverseConvolution (n := n) hm).pathL.restrictScalars ℝ) complexifyFluxPathL
  rw [ContinuousLinearMap.norm_restrictScalars] at hc₂
  have hp := (fluxSonicInverseConvolution (n := n) hm).norm_pathL_le
  calc
    _ ≤ ‖fluxRealPartPathL‖ * (‖(fluxSonicInverseConvolution (n := n) hm).pathL‖ * ‖complexifyFluxPathL‖) :=
      hc.trans (mul_le_mul_of_nonneg_left hc₂ (norm_nonneg _))
    _ ≤ ‖fluxRealPartPathL‖ * ((fluxSonicInverseConvolution (n := n) hm).weightedNorm 1 * ‖complexifyFluxPathL‖) := by
      gcongr
    _ = _ := by ring

abbrev NoncenterPath := ScalarPath × ScalarPath

def sonicSlaveSolverL {n : ℕ} {m : ℝ} (hm : 0 < m) : CollisionMomentPaths n →L[ℝ] NoncenterPath :=
  (ContinuousLinearMap.snd ℝ ScalarPath NoncenterPath).comp
    ((fluxSonicPhysicalInverseL (n := n) hm).comp (longitudinalMomentPathL n))

theorem sonicSlaveSolverL_eventually_bounded (n : ℕ) (m : SonicParameter) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : SonicParameter in 𝓝 m, ‖sonicSlaveSolverL (n := n) s.property‖ ≤ C := by
  obtain ⟨C₀, hC₀, hb⟩ := fluxSonicInverseConvolution_eventually_bounded n m
  let C₁ := ‖ContinuousLinearMap.snd ℝ ScalarPath NoncenterPath‖ *
    (‖fluxRealPartPathL‖ * ‖complexifyFluxPathL‖) * ‖longitudinalMomentPathL n‖
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  refine ⟨C₁ * C₀ + 1, by positivity, ?_⟩
  filter_upwards [hb] with s hs
  have hS := ContinuousLinearMap.opNorm_comp_le (ContinuousLinearMap.snd ℝ ScalarPath NoncenterPath)
    ((fluxSonicPhysicalInverseL (n := n) s.property).comp (longitudinalMomentPathL n))
  have hI := ContinuousLinearMap.opNorm_comp_le (fluxSonicPhysicalInverseL (n := n) s.property) (longitudinalMomentPathL n)
  have hB := fluxSonicPhysicalInverseL_norm_bound (n := n) s.property
  have hbound : ‖sonicSlaveSolverL (n := n) s.property‖ ≤ C₁ * C₀ := by
    change ‖(ContinuousLinearMap.snd ℝ ScalarPath NoncenterPath).comp _‖ ≤ _
    calc
      _ ≤ ‖ContinuousLinearMap.snd ℝ ScalarPath NoncenterPath‖ *
          (‖fluxSonicPhysicalInverseL (n := n) s.property‖ * ‖longitudinalMomentPathL n‖) :=
        hS.trans (mul_le_mul_of_nonneg_left hI (norm_nonneg _))
      _ ≤ ‖ContinuousLinearMap.snd ℝ ScalarPath NoncenterPath‖ *
          ((‖fluxRealPartPathL‖ * ‖complexifyFluxPathL‖ * C₀) * ‖longitudinalMomentPathL n‖) := by
        gcongr
        exact hB.trans (mul_le_mul_of_nonneg_left hs (by positivity))
      _ = _ := by dsimp only [C₁]; ring
  linarith

end BGK

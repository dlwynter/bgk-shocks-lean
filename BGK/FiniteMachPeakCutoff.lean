module

public import BGK.FiniteMachCeilings

/-! # Coarse heat-tail cutoffs for a bounded Mach interval -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology

def finiteMachPeakCoreRadius (n : ℕ) (M : ℝ) : ℝ :=
  1 / (32 * gasDimension n * finiteMachPressureBound M)

theorem finiteMachPeakCoreRadius_pos (n : ℕ) (M : ℝ) :
    0 < finiteMachPeakCoreRadius n M := by
  have hd := gasDimension_ge_one n
  unfold finiteMachPeakCoreRadius
  positivity [finiteMachPressureBound_pos M]

def finiteMachPeakAbsorptionRate (n : ℕ) (M : ℝ) : ℝ :=
  finiteMachPeakCoreRadius n M ^ 2 * densityPeakFraction / (16 * finiteMachPressureBound M)

theorem finiteMachPeakAbsorptionRate_pos (n : ℕ) (M : ℝ) :
    0 < finiteMachPeakAbsorptionRate n M := by
  unfold finiteMachPeakAbsorptionRate
  positivity [finiteMachPeakCoreRadius_pos n M, densityPeakFraction_pos, finiteMachPressureBound_pos M]

theorem finiteMach_peak_tail_tendsto_zero (n : ℕ) {M : ℝ} (hM : 1 < M) :
    Tendsto (fun H : ℝ => H * profileThirdTailConstant n (finiteMachStateCeiling M) *
      Real.exp (-weakPeakTailRadius H ^ 2 / (128 * finiteMachStateCeiling M))) atTop (𝓝 0) := by
  let A := finiteMachStateCeiling M
  have hA : 0 < A := finiteMachStateCeiling_pos hM
  have ht : Tendsto (fun t : ℝ => t ^ 2 * Real.exp (-(1 / (128 * A)) * t)) atTop (𝓝 0) := by
    simpa only [Real.rpow_two] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (1 / (128 * A)) (by positivity)
  have hh : Tendsto (fun H : ℝ => (Real.sqrt H ^ 2 * Real.exp (-(1 / (128 * A)) * Real.sqrt H)) *
      profileThirdTailConstant n A) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      (ht.comp Real.tendsto_sqrt_atTop).mul_const (profileThirdTailConstant n A)
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with H hH
  rw [Real.sq_sqrt hH, weakPeakTailRadius_sq]
  change _ = H * profileThirdTailConstant n A * Real.exp (-Real.sqrt H / (128 * A))
  have he : -(1 / (128 * A)) * Real.sqrt H = -Real.sqrt H / (128 * A) := by ring
  rw [he]
  ring

theorem finiteMach_peak_correction_tendsto_zero (n : ℕ) (M : ℝ) :
    Tendsto (fun H : ℝ => weakPeakTailRadius H * ((2 : ℝ) ^ (n + 1) *
      Real.exp (-finiteMachPeakAbsorptionRate n M * H))) atTop (𝓝 0) := by
  have ht : Tendsto (fun H : ℝ => H * Real.exp (-finiteMachPeakAbsorptionRate n M * H)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _
      (finiteMachPeakAbsorptionRate_pos n M)
  have hupper : Tendsto (fun H : ℝ => H * ((2 : ℝ) ^ (n + 1) * Real.exp (-finiteMachPeakAbsorptionRate n M * H))) atTop (𝓝 0) := by
    convert ht.const_mul ((2 : ℝ) ^ (n + 1)) using 1
    · funext H; ring
    · ring
  apply squeeze_zero' _ _ hupper
  · exact Eventually.of_forall fun H => by unfold weakPeakTailRadius; positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with H hH
    exact mul_le_mul_of_nonneg_right (weakPeakTailRadius_le_self hH) (by positivity)

structure FiniteMachPeakCutoff (n : ℕ) (M H : ℝ) : Prop where
  one_le : 1 ≤ H
  large : 8 * finiteMachPressureBound M / densityPeakFraction ≤ H
  radius_one : 1 ≤ weakPeakTailRadius H
  core_le : finiteMachPeakCoreRadius n M ≤ weakPeakTailRadius H
  speed : 16 * finiteMachStateCeiling M ≤ weakPeakTailRadius H ^ 2
  temperature : 16 * (n + 1 : ℕ) * finiteMachStateCeiling M ≤ weakPeakTailRadius H ^ 2
  tail : H * profileThirdTailConstant n (finiteMachStateCeiling M) *
    Real.exp (-weakPeakTailRadius H ^ 2 / (128 * finiteMachStateCeiling M)) ≤ 1 / 16
  absorb : (2 : ℝ) ^ (n + 1) * Real.exp (-finiteMachPeakAbsorptionRate n M * H) ≤
    1 / (128 * finiteMachPressureBound M * weakPeakTailRadius H)

theorem eventually_finiteMachPeakCutoff (n : ℕ) {M : ℝ} (hM : 1 < M) :
    ∀ᶠ H : ℝ in atTop, FiniteMachPeakCutoff n M H := by
  have hP := finiteMachPressureBound_pos M
  have htail := (finiteMach_peak_tail_tendsto_zero n hM).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  have habs := (finiteMach_peak_correction_tendsto_zero n M).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (128 * finiteMachPressureBound M) by positivity))
  have hr := weakPeakTailRadius_tendsto.eventually
    (eventually_ge_atTop (max 1 (finiteMachPeakCoreRadius n M)))
  have hs := Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop
    (max (16 * finiteMachStateCeiling M) (16 * (n + 1 : ℕ) * finiteMachStateCeiling M)))
  filter_upwards [eventually_ge_atTop (max (1 : ℝ) (8 * finiteMachPressureBound M / densityPeakFraction)),
    hr, hs, htail, habs] with H hH hR hS hT hA
  have hR1 := (le_max_left 1 (finiteMachPeakCoreRadius n M)).trans hR
  refine ⟨(le_max_left _ _).trans hH, (le_max_right _ _).trans hH,
    hR1, (le_max_right _ _).trans hR, ?_, ?_, hT.le, ?_⟩
  · rw [weakPeakTailRadius_sq]
    exact (le_max_left _ _).trans hS
  · rw [weakPeakTailRadius_sq]
    exact (le_max_right _ _).trans hS
  · have hp : 0 < weakPeakTailRadius H := lt_of_lt_of_le zero_lt_one hR1
    rw [show (1 : ℝ) / (128 * finiteMachPressureBound M * weakPeakTailRadius H) =
      (1 / (128 * finiteMachPressureBound M)) / weakPeakTailRadius H by ring]
    apply (le_div_iff₀ hp).mpr
    nlinarith

end BGK

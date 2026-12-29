module

public import BGK.WeakProfileStateCeilings
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # A coarse velocity cutoff sufficient for weak-shock compactness

The fourth-root cutoff gives a growing integrated entropy cost at a large
density peak. Sharp logarithmic large-shock estimates are not needed here.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology

def densityPeakFraction : ℝ := 3 * Real.exp (-1) / 8
theorem densityPeakFraction_pos : 0 < densityPeakFraction := by unfold densityPeakFraction; positivity

def weakPeakCoreRadius (n : ℕ) : ℝ := 1 / (544 * gasDimension n)
theorem weakPeakCoreRadius_pos (n : ℕ) : 0 < weakPeakCoreRadius n := by
  have hd := gasDimension_ge_one n
  unfold weakPeakCoreRadius
  positivity

def weakPeakTailRadius (H : ℝ) : ℝ := Real.sqrt (Real.sqrt H)
theorem weakPeakTailRadius_sq (H : ℝ) : weakPeakTailRadius H ^ 2 = Real.sqrt H :=
  Real.sq_sqrt (Real.sqrt_nonneg H)
theorem weakPeakTailRadius_tendsto : Tendsto weakPeakTailRadius atTop atTop :=
  Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop
theorem weakPeakTailRadius_le_self {H : ℝ} (hH : 1 ≤ H) : weakPeakTailRadius H ≤ H :=
  (Real.sqrt_le_self_iff.mpr (Or.inr (by simpa using Real.sqrt_le_sqrt hH))).trans
    (Real.sqrt_le_self_iff.mpr (Or.inr hH))

def weakPeakAbsorptionRate (n : ℕ) : ℝ := weakPeakCoreRadius n ^ 2 * densityPeakFraction / 272
theorem weakPeakAbsorptionRate_pos (n : ℕ) : 0 < weakPeakAbsorptionRate n := by
  unfold weakPeakAbsorptionRate
  positivity [weakPeakCoreRadius_pos n, densityPeakFraction_pos]

theorem weak_peak_tail_tendsto_zero (n : ℕ) :
    Tendsto (fun H : ℝ => H * profileThirdTailConstant n 25 *
      Real.exp (-weakPeakTailRadius H ^ 2 / (128 * 25))) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t ^ 2 * Real.exp (-(1 / 3200) * t)) atTop (𝓝 0) := by
    simpa only [Real.rpow_two] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (1 / 3200) (by norm_num)
  have hh : Tendsto (fun H : ℝ => (Real.sqrt H ^ 2 * Real.exp (-(1 / 3200) * Real.sqrt H)) *
      profileThirdTailConstant n 25) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using (ht.comp Real.tendsto_sqrt_atTop).mul_const (profileThirdTailConstant n 25)
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with H hH
  rw [Real.sq_sqrt hH, weakPeakTailRadius_sq]
  have he : -(1 / 3200 : ℝ) * Real.sqrt H = -Real.sqrt H / (128 * 25) := by ring
  rw [he]
  ring

theorem weak_peak_correction_tendsto_zero (n : ℕ) :
    Tendsto (fun H : ℝ => weakPeakTailRadius H * ((2 : ℝ) ^ (n + 1) *
      Real.exp (-weakPeakAbsorptionRate n * H))) atTop (𝓝 0) := by
  have ht : Tendsto (fun H : ℝ => H * Real.exp (-weakPeakAbsorptionRate n * H)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ (weakPeakAbsorptionRate_pos n)
  have hupper : Tendsto (fun H : ℝ => H * ((2 : ℝ) ^ (n + 1) * Real.exp (-weakPeakAbsorptionRate n * H))) atTop (𝓝 0) := by
    convert ht.const_mul ((2 : ℝ) ^ (n + 1)) using 1
    · funext H; ring
    · ring
  apply squeeze_zero' _ _ hupper
  · exact Eventually.of_forall fun H => by unfold weakPeakTailRadius; positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with H hH
    exact mul_le_mul_of_nonneg_right (weakPeakTailRadius_le_self hH) (by positivity)

structure WeakPeakCutoff (n : ℕ) (H : ℝ) : Prop where
  one_le : 1 ≤ H
  large : 136 / densityPeakFraction ≤ H
  radius_one : 1 ≤ weakPeakTailRadius H
  core_le : weakPeakCoreRadius n ≤ weakPeakTailRadius H
  speed : 16 * 25 ≤ weakPeakTailRadius H ^ 2
  temperature : 16 * (n + 1 : ℕ) * 25 ≤ weakPeakTailRadius H ^ 2
  tail : H * profileThirdTailConstant n 25 * Real.exp (-weakPeakTailRadius H ^ 2 / (128 * 25)) ≤ 1 / 16
  absorb : (2 : ℝ) ^ (n + 1) * Real.exp (-weakPeakAbsorptionRate n * H) ≤ 1 / (2176 * weakPeakTailRadius H)

/-- All velocity cutoffs and exponential absorption inequalities hold at
every sufficiently large density supremum, with dimension-only thresholds. -/
theorem eventually_weakPeakCutoff (n : ℕ) : ∀ᶠ H : ℝ in atTop, WeakPeakCutoff n H := by
  have htail := (weak_peak_tail_tendsto_zero n).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  have habs := (weak_peak_correction_tendsto_zero n).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2176))
  have hr := weakPeakTailRadius_tendsto.eventually (eventually_ge_atTop (max 1 (weakPeakCoreRadius n)))
  have hs := Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop (max (16 * 25) (16 * (n + 1 : ℕ) * (25 : ℝ))))
  filter_upwards [eventually_ge_atTop (max (1 : ℝ) (136 / densityPeakFraction)), hr, hs, htail, habs]
    with H hH hR hS hT hA
  have hR1 := (le_max_left 1 (weakPeakCoreRadius n)).trans hR
  refine ⟨(le_max_left _ _).trans hH, (le_max_right _ _).trans hH,
    hR1, (le_max_right _ _).trans hR, ?_, ?_, hT.le, ?_⟩
  · rw [weakPeakTailRadius_sq]
    exact (le_max_left _ _).trans hS
  · rw [weakPeakTailRadius_sq]
    exact (le_max_right _ _).trans hS
  · have hp : 0 < weakPeakTailRadius H := lt_of_lt_of_le zero_lt_one hR1
    rw [show (1 : ℝ) / (2176 * weakPeakTailRadius H) = (1 / 2176) / weakPeakTailRadius H by ring]
    apply (le_div_iff₀ hp).mpr
    nlinarith

end BGK

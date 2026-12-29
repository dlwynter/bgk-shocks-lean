module

public import BGK.NormalVelocityMarginal
public import BGK.ProfileTemperatureCeiling

/-! # A density-supremum bound for the actual slow Maxwellian marginal -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

theorem gaussianFactor_one_le_inv_sqrt {T S : ℝ} (hT : 0 < T) (hS : 0 ≤ S) :
    gaussianFactor 1 T S ≤ 1 / Real.sqrt T := by
  have hex : Real.exp (-S / (2 * T)) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hS) (by positivity))
  calc
    _ ≤ 1 / Real.sqrt (2 * Real.pi * T) := by
      unfold gaussianFactor
      rw [pow_one]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hex (by positivity : 0 ≤ 1 / Real.sqrt (2 * Real.pi * T))
    _ ≤ 1 / Real.sqrt T := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hT)
      (Real.sqrt_le_sqrt (by nlinarith [Real.two_le_pi]))

/-- Positive separation from the Gaussian mean controls its marginal
uniformly even when temperature approaches zero. -/
theorem gaussianFactor_one_le_of_radius {T S b : ℝ}
    (hT : 0 < T) (hb : 0 < b) (hS : b ≤ S) :
    gaussianFactor 1 T S ≤ 1 / Real.sqrt b := by
  by_cases hTb : T ≤ b
  · exact (gaussianFactor_temperature_mono 1 hT hTb (by simpa using hS)).trans
      (gaussianFactor_one_le_inv_sqrt hb (hb.le.trans hS))
  · exact (gaussianFactor_one_le_inv_sqrt hT (hb.le.trans hS)).trans
      (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hb) (Real.sqrt_le_sqrt (le_of_not_ge hTb)))

theorem upstreamSpeed_ge_one (n : ℕ) {Ma : ℝ} (hMa : 1 < Ma) : 1 ≤ upstreamSpeed n Ma := by
  have hm := upstream_supersonic n hMa
  have hd : 0 < gasDimension n := lt_of_lt_of_le (by norm_num) (gasDimension_ge_one n)
  have hsq : 1 ≤ upstreamSpeed n Ma ^ 2 := by
    by_contra hh
    have hx := mul_le_mul_of_nonneg_left (le_of_not_ge hh) hd.le
    nlinarith
  nlinarith

def slowMarginalConstant (n : ℕ) : ℝ := 8 + Real.sqrt (2 * gasDimension n)

theorem slowMarginalConstant_pos (n : ℕ) : 0 < slowMarginalConstant n := by
  unfold slowMarginalConstant
  positivity

theorem AdmissibleProfile.one_le_peakDensity {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ}
    (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma) : 1 ≤ peakDensity f :=
  le_of_tendsto (hf.density_limits hMa).1 (Eventually.of_forall (hf.density_le_peak hMa))

/-- The normal Maxwellian marginal is bounded by C_n H^(3/2) on |v|≤1/4.
The high-density temperature floor and the low-density mean separation
are consequences of the actual conserved fluxes. -/
theorem AdmissibleProfile.normal_source_slow_bound {n : ℕ} {Ma : ℝ}
    {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma)
    {H : ℝ} (hH : 1 ≤ H) (hρ : ∀ x, density (f x) ≤ H) (x v : ℝ) (hv : |v| ≤ 1 / 4) :
    density (f x) / Real.sqrt (2 * Real.pi * temperature (f x)) *
      Real.exp (-(v - meanVelocity (f x) 0) ^ 2 / (2 * temperature (f x))) ≤
        slowMarginalConstant n * H * Real.sqrt H := by
  have hH0 : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hr := hf.positive_density x
  have hT := hf.positive_temperature x
  have hd : 0 < gasDimension n := lt_of_lt_of_le (by norm_num) (gasDimension_ge_one n)
  have hm := upstreamSpeed_ge_one n hMa
  have hm2 : 1 ≤ upstreamSpeed n Ma ^ 2 := by nlinarith
  have hsH : 1 ≤ Real.sqrt H := by simpa using Real.sqrt_le_sqrt hH
  have hHH : 1 ≤ H * Real.sqrt H := by nlinarith
  have he : density (f x) / Real.sqrt (2 * Real.pi * temperature (f x)) *
      Real.exp (-(v - meanVelocity (f x) 0) ^ 2 / (2 * temperature (f x))) =
      density (f x) * gaussianFactor 1 (temperature (f x)) ((v - meanVelocity (f x) 0) ^ 2) := by
    unfold gaussianFactor
    rw [pow_one]
    ring
  rw [he]
  by_cases hlarge : 2 ≤ density (f x)
  · have hfloor : 1 / (2 * gasDimension n * H) ≤ temperature (f x) := by
      calc
        _ ≤ 1 / (2 * gasDimension n * density (f x)) :=
          one_div_le_one_div_of_le (by positivity) (by gcongr; exact hρ x)
        _ ≤ upstreamSpeed n Ma ^ 2 / (2 * gasDimension n * density (f x)) :=
          div_le_div_of_nonneg_right hm2 (by positivity)
        _ ≤ _ := hf.temperature_floor_high_density hMa x hlarge
    have hg := (gaussianFactor_one_le_inv_sqrt hT (sq_nonneg (v - meanVelocity (f x) 0))).trans
      (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity : 0 < 1 / (2 * gasDimension n * H)))
        (Real.sqrt_le_sqrt hfloor))
    simp only [one_div, Real.sqrt_inv, inv_inv] at hg
    calc
      _ ≤ H * Real.sqrt (2 * gasDimension n * H) :=
        mul_le_mul (hρ x) hg (gaussianFactor_pos 1 hT _).le hH0.le
      _ = Real.sqrt (2 * gasDimension n) * H * Real.sqrt H := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * gasDimension n)]
        ring
      _ ≤ slowMarginalConstant n * H * Real.sqrt H := by
        unfold slowMarginalConstant
        gcongr
        linarith
  · have hu : 1 / 2 ≤ meanVelocity (f x) 0 := by
      rw [hf.normal_mean_eq hMa x]
      apply (le_div_iff₀ hr).mpr
      linarith
    have hsep : (1 : ℝ) / 16 ≤ (v - meanVelocity (f x) 0) ^ 2 := by
      have hv' := (abs_le.mp hv).2
      nlinarith
    have hg : gaussianFactor 1 (temperature (f x)) ((v - meanVelocity (f x) 0) ^ 2) ≤ 4 := by
      have hh := gaussianFactor_one_le_of_radius hT (by norm_num : (0 : ℝ) < 1 / 16) hsep
      norm_num at hh ⊢
      rw [show Real.sqrt 16 = 4 by norm_num [Real.sqrt_eq_iff_mul_self_eq]] at hh
      exact hh
    calc
      _ ≤ 2 * 4 := mul_le_mul (le_of_not_ge hlarge) hg (gaussianFactor_pos 1 hT _).le (by norm_num)
      _ ≤ slowMarginalConstant n * H * Real.sqrt H := by
        have hh := mul_le_mul_of_nonneg_left hHH (show (0 : ℝ) ≤ 8 by norm_num)
        unfold slowMarginalConstant
        nlinarith [mul_nonneg (Real.sqrt_nonneg (2 * gasDimension n)) (mul_nonneg hH0.le (Real.sqrt_nonneg H))]

end BGK

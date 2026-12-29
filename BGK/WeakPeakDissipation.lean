module

public import BGK.WeakPeakCutoff

/-! # Entropy cost of every section of a large weak-shock density peak -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

def weakPeakDissipationConstant : ℝ := min varianceDissipationConstant (1 / 2176)
theorem weakPeakDissipationConstant_pos : 0 < weakPeakDissipationConstant :=
  lt_min varianceDissipationConstant_pos (by norm_num)

/-- Both the hot-pressure and cold heat-tail cases apply to the actual
profile. All Gaussian, integrability and absorption inputs are discharged
by the proved cutoff specification. -/
theorem AdmissibleProfile.weak_peak_dissipation {n : ℕ} {Ma : ℝ}
    {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f)
    (hMa : 1 < Ma) (hMa2 : Ma ≤ 2) {H : ℝ} (hcut : WeakPeakCutoff n H)
    (hρ : ∀ x, density (f x) ≤ H) (x : ℝ)
    (hpeak : densityPeakFraction * H ≤ density (f x)) :
    weakPeakDissipationConstant * density (f x) / weakPeakTailRadius H ≤
      kineticDissipation (f x) (maxwellianSource f x) := by
  have hr := hf.positive_density x
  have hT := hf.positive_temperature x
  have hR : 0 < weakPeakTailRadius H := lt_of_lt_of_le zero_lt_one hcut.radius_one
  by_cases hhot : 34 ≤ density (f x) * temperature (f x)
  · have hD := hf.dissipation_of_large_pressure x
      (p := momentumFlux (upstreamSpeed n Ma)) (hf.normal_momentum_flux hMa x).le
      (by linarith [weak_momentumFlux_le_seventeen n hMa hMa2]) (hf.entropy_integrable hMa x).2
    calc
      _ ≤ weakPeakDissipationConstant * density (f x) :=
        div_le_self (mul_nonneg weakPeakDissipationConstant_pos.le hr.le) hcut.radius_one
      _ ≤ varianceDissipationConstant * density (f x) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le
      _ ≤ _ := hD
  · have hcold : density (f x) * temperature (f x) ≤ 34 := le_of_not_ge hhot
    have hlarge : 136 ≤ density (f x) := by
      have hh := (div_le_iff₀ densityPeakFraction_pos).mp hcut.large
      nlinarith
    have htemp : temperature (f x) ≤ 1 / 4 := by nlinarith
    have hct : densityPeakFraction * H * temperature (f x) ≤ 34 :=
      (mul_le_mul_of_nonneg_right hpeak hT.le).trans hcold
    have harg : -weakPeakCoreRadius n ^ 2 / (8 * temperature (f x)) ≤
        -weakPeakAbsorptionRate n * H := by
      apply (div_le_iff₀ (by positivity : 0 < 8 * temperature (f x))).mpr
      unfold weakPeakAbsorptionRate
      have hh := mul_le_mul_of_nonneg_left hct (sq_nonneg (weakPeakCoreRadius n))
      nlinarith
    have habs : (2 : ℝ) ^ (n + 1) * Real.exp (-weakPeakCoreRadius n ^ 2 / (8 * temperature (f x))) ≤
        (1 / 4) / (16 * 34 * weakPeakTailRadius H) := by
      calc
        _ ≤ (2 : ℝ) ^ (n + 1) * Real.exp (-weakPeakAbsorptionRate n * H) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by positivity)
        _ ≤ 1 / (2176 * weakPeakTailRadius H) := hcut.absorb
        _ = _ := by ring
    have hcore : weakPeakCoreRadius n * gasDimension n * 34 ≤ (1 / 4 : ℝ) / 4 := by
      have hd : gasDimension n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (gasDimension_ge_one n))
      have he : weakPeakCoreRadius n * gasDimension n * 34 = (1 : ℝ) / 16 := by
        unfold weakPeakCoreRadius
        field_simp
        ring
      rw [he]
      norm_num
    obtain ⟨_, hu, ht⟩ := hf.weak_state_ceilings hMa hMa2
    have hD := hf.dissipation_of_gaussian_heat_tail x (H := H) (U := 25) (A := 25)
      (r₀ := weakPeakCoreRadius n) (R := weakPeakTailRadius H) (q := 1 / 4) (B := 34)
      (by norm_num) hρ hu ht (weakPeakCoreRadius_pos n).le hR hcut.core_le
      (by norm_num) (by norm_num) hcut.speed hcut.temperature
      (by convert hcut.tail using 1 <;> norm_num) hcold hcore habs (hf.entropy_integrable hMa x).2
      (hf.weak_cold_heat_lower_bound hMa x htemp)
    calc
      _ ≤ (1 / 2176) * density (f x) / weakPeakTailRadius H :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le) hR.le
      _ = (1 / 4) * density (f x) / (16 * 34 * weakPeakTailRadius H) := by ring
      _ ≤ _ := hD

end BGK

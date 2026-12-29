module

public import BGK.FiniteMachPeakCutoff

/-! # Actual entropy cost at large density peaks on a finite Mach range -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

def finiteMachPeakDissipationConstant (M : ℝ) : ℝ :=
  min varianceDissipationConstant (1 / (128 * finiteMachPressureBound M))

theorem finiteMachPeakDissipationConstant_pos (M : ℝ) :
    0 < finiteMachPeakDissipationConstant M := by
  unfold finiteMachPeakDissipationConstant
  exact lt_min varianceDissipationConstant_pos (by positivity [finiteMachPressureBound_pos M])

theorem AdmissibleProfile.finiteMach_peak_dissipation {n : ℕ} {Ma M : ℝ}
    {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f)
    (hMa : 1 < Ma) (hM : Ma ≤ M) {H : ℝ} (hcut : FiniteMachPeakCutoff n M H)
    (hρ : ∀ x, density (f x) ≤ H) (x : ℝ)
    (hpeak : densityPeakFraction * H ≤ density (f x)) :
    finiteMachPeakDissipationConstant M * density (f x) / weakPeakTailRadius H ≤
      kineticDissipation (f x) (maxwellianSource f x) := by
  let P := finiteMachPressureBound M
  have hP : 0 < P := finiteMachPressureBound_pos M
  have hr := hf.positive_density x
  have hT := hf.positive_temperature x
  have hR : 0 < weakPeakTailRadius H := lt_of_lt_of_le zero_lt_one hcut.radius_one
  by_cases hhot : 2 * P ≤ density (f x) * temperature (f x)
  · have hD := hf.dissipation_of_large_pressure x
      (p := momentumFlux (upstreamSpeed n Ma)) (hf.normal_momentum_flux hMa x).le
      (by linarith [momentumFlux_le_finiteMachPressureBound n hMa hM])
      (hf.entropy_integrable hMa x).2
    calc
      _ ≤ finiteMachPeakDissipationConstant M * density (f x) :=
        div_le_self (mul_nonneg (finiteMachPeakDissipationConstant_pos M).le hr.le) hcut.radius_one
      _ ≤ varianceDissipationConstant * density (f x) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le
      _ ≤ _ := hD
  · have hcold : density (f x) * temperature (f x) ≤ 2 * P := le_of_not_ge hhot
    have hlarge : 8 * P ≤ density (f x) := by
      have hh := (div_le_iff₀ densityPeakFraction_pos).mp hcut.large
      nlinarith
    have htemp : temperature (f x) ≤ 1 / 4 := by nlinarith
    have hct : densityPeakFraction * H * temperature (f x) ≤ 2 * P :=
      (mul_le_mul_of_nonneg_right hpeak hT.le).trans hcold
    have harg : -finiteMachPeakCoreRadius n M ^ 2 / (8 * temperature (f x)) ≤
        -finiteMachPeakAbsorptionRate n M * H := by
      apply (div_le_iff₀ (by positivity : 0 < 8 * temperature (f x))).mpr
      have hh := mul_le_mul_of_nonneg_left hct (sq_nonneg (finiteMachPeakCoreRadius n M))
      unfold finiteMachPeakAbsorptionRate
      apply (mul_le_mul_iff_left₀ (show 0 < 16 * P by positivity)).mp
      dsimp only [P] at *
      field_simp
      nlinarith
    have habs : (2 : ℝ) ^ (n + 1) * Real.exp (-finiteMachPeakCoreRadius n M ^ 2 / (8 * temperature (f x))) ≤
        (1 / 4) / (16 * (2 * P) * weakPeakTailRadius H) := by
      calc
        _ ≤ (2 : ℝ) ^ (n + 1) * Real.exp (-finiteMachPeakAbsorptionRate n M * H) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by positivity)
        _ ≤ 1 / (128 * P * weakPeakTailRadius H) := hcut.absorb
        _ = _ := by ring
    have hcore : finiteMachPeakCoreRadius n M * gasDimension n * (2 * P) ≤ (1 / 4 : ℝ) / 4 := by
      have hd : gasDimension n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (gasDimension_ge_one n))
      have he : finiteMachPeakCoreRadius n M * gasDimension n * (2 * P) = (1 : ℝ) / 16 := by
        unfold finiteMachPeakCoreRadius
        dsimp only [P]
        field_simp [(finiteMachPressureBound_pos M).ne']
        norm_num
      rw [he]
      norm_num
    obtain ⟨_, hu, ht⟩ := hf.finiteMach_state_ceilings hMa hM
    have hD := hf.dissipation_of_gaussian_heat_tail x
      (H := H) (U := finiteMachStateCeiling M) (A := finiteMachStateCeiling M)
      (r₀ := finiteMachPeakCoreRadius n M) (R := weakPeakTailRadius H) (q := 1 / 4) (B := 2 * P)
      (finiteMachStateCeiling_pos (hMa.trans_le hM)) hρ hu ht (finiteMachPeakCoreRadius_pos n M).le
      hR hcut.core_le (by norm_num) (by positivity) hcut.speed hcut.temperature
      (by convert hcut.tail using 1 <;> norm_num) hcold hcore habs (hf.entropy_integrable hMa x).2
      (hf.weak_cold_heat_lower_bound hMa x htemp)
    calc
      _ ≤ (1 / (128 * P)) * density (f x) / weakPeakTailRadius H :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le) hR.le
      _ = (1 / 4) * density (f x) / (16 * (2 * P) * weakPeakTailRadius H) := by ring
      _ ≤ _ := hD

end BGK

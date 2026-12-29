module

public import BGK.FiniteMachDensityBound

/-! # Common positive physical bounds on every finite Mach interval -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

def finiteMachTemperatureFloor (n : ℕ) (M H : ℝ) : ℝ :=
  min (1 / 4) (1 / (8 * thirdTailRadius n H (finiteMachStateCeiling M) (finiteMachStateCeiling M) (1 / 4) * gasDimension n * H))

theorem finiteMachTemperatureFloor_pos (n : ℕ) {M H : ℝ} (hM : 1 < M) (hH : 0 < H) :
    0 < finiteMachTemperatureFloor n M H := by
  have hR := (thirdTailRadius_spec n hH (finiteMachStateCeiling_pos hM).le
    (finiteMachStateCeiling_pos hM) (by norm_num : (0 : ℝ) < 1 / 4)).1
  have hd : 0 < gasDimension n := lt_of_lt_of_le (by norm_num) (gasDimension_ge_one n)
  unfold finiteMachTemperatureFloor
  exact lt_min (by norm_num) (by positivity)

/-- A density ceiling and the actual energy flux force a positive
temperature floor. The required third-moment tail is proved from the
already established state ceilings, without a temperature-floor input. -/
theorem AdmissibleProfile.finiteMach_temperature_lower_bound_of_density_bound {n : ℕ} {Ma M : ℝ}
    {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f)
    (hMa : 1 < Ma) (hMbound : Ma ≤ M) {H : ℝ} (hH : 0 < H)
    (hρ : ∀ x, density (f x) ≤ H) (x : ℝ) : finiteMachTemperatureFloor n M H ≤ temperature (f x) := by
  have hM : 1 < M := hMa.trans_le hMbound
  by_cases hcold : temperature (f x) ≤ 1 / 4
  · let R := thirdTailRadius n H (finiteMachStateCeiling M) (finiteMachStateCeiling M) (1 / 4)
    have hR := thirdTailRadius_spec n hH (finiteMachStateCeiling_pos hM).le
      (finiteMachStateCeiling_pos hM) (by norm_num : (0 : ℝ) < 1 / 4)
    have hRp : 0 < R := hR.1
    obtain ⟨_, hu, ht⟩ := hf.finiteMach_state_ceilings hMa hMbound
    have htail := hf.gaussian_third_moment_tail x (R := R) (finiteMachStateCeiling_pos hM)
      hρ hu ht hR.1.le hR.2.1 hR.2.2.1
    have htailb : (∫ ξ, thirdMomentTail R (centeredSpeed (meanVelocity (f x)) ξ) (f x ξ) ∂velocityMeasure n) ≤ 1 / 16 := by
      have hh := htail.2.trans hR.2.2.2
      convert hh using 1 <;> norm_num
    have hcut := integral_third_moment_cutoff (velocityMeasure n)
      (centeredSpeed (meanVelocity (f x))) (f x) hR.1.le
      (Eventually.of_forall fun ξ => by unfold centeredSpeed; positivity) (hf.nonnegative x)
      ((hf.finite_mass x).centered_energy_integrable _) (hf.centered_third_moment_integrable hMa x) htail.1
    rw [centered_energy_eq_temperature (hf.positive_density x)] at hcut
    have hheat := hf.weak_cold_heat_lower_bound hMa x hcold
    have hd : 0 < gasDimension n := lt_of_lt_of_le (by norm_num) (gasDimension_ge_one n)
    have hT := hf.positive_temperature x
    have hmul := mul_le_mul_of_nonneg_left (hρ x)
      (mul_nonneg (mul_nonneg hR.1.le hd.le) hT.le)
    apply (min_le_right _ _).trans
    apply (div_le_iff₀ (by positivity : 0 < 8 * R * gasDimension n * H)).mpr
    nlinarith
  · exact (min_le_left _ _).trans (le_of_not_ge hcold)

/-- Every original admissible profile on the interval lies in one common
compact positive physical range. No bounds on the profiles are assumed. -/
theorem exists_uniform_finiteMach_physical_bounds (n : ℕ) {Ma₀ Ma₁ : ℝ}
    (hMa₀ : 1 < Ma₀) (horder : Ma₀ ≤ Ma₁) :
    ∃ H θ A : ℝ, 0 < H ∧ 0 < θ ∧ 0 < A ∧
      ∀ Ma ∈ Icc Ma₀ Ma₁, ∀ f : ℝ → Velocity n → ℝ,
        AdmissibleProfile n Ma f → ∀ x : ℝ,
          (1 : ℝ) / 2 ≤ density (f x) ∧ density (f x) ≤ H ∧
          squaredSpeed (meanVelocity (f x)) ≤ A ∧
          θ ≤ temperature (f x) ∧ temperature (f x) ≤ A := by
  obtain ⟨H, hH, hb⟩ := exists_uniform_finiteMach_density_bound n hMa₀ horder
  have hM := hMa₀.trans_le horder
  refine ⟨H, finiteMachTemperatureFloor n Ma₁ H, finiteMachStateCeiling Ma₁,
    hH, finiteMachTemperatureFloor_pos n hM hH, finiteMachStateCeiling_pos hM,
    fun Ma hMa f hf x => ?_⟩
  have hMa' := hMa₀.trans_le hMa.1
  have hρ := hb Ma hMa f hf
  obtain ⟨hl, hu, ht⟩ := hf.finiteMach_state_ceilings hMa' hMa.2
  exact ⟨hl x, hρ x, hu x,
    hf.finiteMach_temperature_lower_bound_of_density_bound hMa' hMa.2 hH hρ x, ht x⟩

end BGK

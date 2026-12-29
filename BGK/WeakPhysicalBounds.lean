module

public import BGK.WeakDensityBound

/-! # Common compact physical bounds for the full weak-shock class -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

def weakTemperatureFloor (n : ℕ) (H : ℝ) : ℝ :=
  min (1 / 4) (1 / (8 * thirdTailRadius n H 25 25 (1 / 4) * gasDimension n * H))

theorem weakTemperatureFloor_pos (n : ℕ) {H : ℝ} (hH : 0 < H) :
    0 < weakTemperatureFloor n H := by
  have hR := (thirdTailRadius_spec n hH (by norm_num : (0 : ℝ) ≤ 25)
    (by norm_num : (0 : ℝ) < 25) (by norm_num : (0 : ℝ) < 1 / 4)).1
  have hd : 0 < gasDimension n := lt_of_lt_of_le (by norm_num) (gasDimension_ge_one n)
  unfold weakTemperatureFloor
  exact lt_min (by norm_num) (by positivity)

/-- A density ceiling and the actual energy flux force a positive
temperature floor. The required third-moment tail is proved from the
already established state ceilings, without a temperature-floor input. -/
theorem AdmissibleProfile.temperature_lower_bound_of_density_bound {n : ℕ} {Ma : ℝ}
    {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f)
    (hMa : 1 < Ma) (hMa2 : Ma ≤ 2) {H : ℝ} (hH : 0 < H)
    (hρ : ∀ x, density (f x) ≤ H) (x : ℝ) : weakTemperatureFloor n H ≤ temperature (f x) := by
  by_cases hcold : temperature (f x) ≤ 1 / 4
  · let R := thirdTailRadius n H 25 25 (1 / 4)
    have hR := thirdTailRadius_spec n hH (by norm_num : (0 : ℝ) ≤ 25)
      (by norm_num : (0 : ℝ) < 25) (by norm_num : (0 : ℝ) < 1 / 4)
    have hRp : 0 < R := hR.1
    obtain ⟨_, hu, ht⟩ := hf.weak_state_ceilings hMa hMa2
    have htail := hf.gaussian_third_moment_tail x (R := R) (by norm_num : (0 : ℝ) < 25)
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

/-- One common positive physical range contains every admissible shock
for all Mach numbers in a proved nontrivial interval above one. -/
theorem exists_uniform_weak_physical_bounds (n : ℕ) :
    ∃ δ H θ : ℝ, 0 < δ ∧ 0 < H ∧ 0 < θ ∧
      ∀ Ma : ℝ, 1 < Ma → Ma < 1 + δ → ∀ f : ℝ → Velocity n → ℝ,
        AdmissibleProfile n Ma f → ∀ x : ℝ,
          (1 : ℝ) / 2 ≤ density (f x) ∧ density (f x) ≤ H ∧
          squaredSpeed (meanVelocity (f x)) ≤ 25 ∧
          θ ≤ temperature (f x) ∧ temperature (f x) ≤ 25 := by
  obtain ⟨δ, H, hδ, hH, hb⟩ := exists_uniform_weak_density_bound n
  refine ⟨min δ 1, H, weakTemperatureFloor n H, lt_min hδ zero_lt_one, hH,
    weakTemperatureFloor_pos n hH, fun Ma hMa hMaδ f hf x => ?_⟩
  have hMa2 : Ma ≤ 2 := by linarith [min_le_right δ 1]
  have hMaδ' : Ma < 1 + δ := by linarith [min_le_left δ 1]
  have hρ := hb Ma hMa hMaδ' f hf
  obtain ⟨hl, hu, ht⟩ := hf.weak_state_ceilings hMa hMa2
  exact ⟨hl x, hρ x, hu x, hf.temperature_lower_bound_of_density_bound hMa hMa2 hH hρ x, ht x⟩

end BGK

module

public import BGK.MaxwellianEntropy
public import BGK.VelocityMoments

/-!
# The heat-tail dissipation bound for actual admissible profiles

Weighted mass supplies the centered second moment and the integrability of
all bounded-velocity cutoffs. The temperature definition supplies its exact
value, so the small-core bound follows from a scalar choice of cutoff radius.
`ProfileTails` supplies the far-tail input from state ceilings. Conserved
fluxes, uniform control of those ceilings, and the spatial entropy identity
remain to be established.
-/

@[expose] public noncomputable section

namespace BGK

open MeasureTheory

theorem finiteWeightedMass.centered_energy_integrable {n : ℕ} {g : Velocity n → ℝ}
    (hg : finiteWeightedMass g) (u : Velocity n) :
    Integrable (fun ξ => centeredSpeed u ξ ^ 2 * g ξ) (velocityMeasure n) := by
  have heq : (fun ξ => centeredSpeed u ξ ^ 2 * g ξ) =
      (fun ξ => ∑ i, (ξ i - u i) ^ 2 * g ξ) := by
    funext ξ
    rw [centeredSpeed_sq, squaredSpeed, Finset.sum_mul]
    rfl
  rw [heq]
  exact integrable_finsetSum Finset.univ (fun i _ => hg.coordinate_second_integrable i (u i))

theorem centered_energy_eq_temperature {n : ℕ} {g : Velocity n → ℝ}
    (hρ : 0 < density g) :
    (∫ ξ, centeredSpeed (meanVelocity g) ξ ^ 2 * g ξ ∂velocityMeasure n) =
      gasDimension n * density g * temperature g := by
  have hd : 0 < gasDimension n := lt_of_lt_of_le (by norm_num) (gasDimension_ge_one n)
  simp only [centeredSpeed_sq, temperature]
  field_simp

theorem finiteWeightedMass.outside_energy_integrable {n : ℕ} {g : Velocity n → ℝ}
    (hg : finiteWeightedMass g) (u : Velocity n) (r₀ : ℝ) :
    Integrable (fun ξ => secondMomentOutside r₀ (centeredSpeed u ξ) (g ξ)) (velocityMeasure n) := by
  exact (hg.centered_energy_integrable u).indicator
    (measurableSet_le measurable_const (continuous_centeredSpeed u).measurable)

theorem core_moment_bound {r₀ s f : ℝ} (hr₀ : 0 ≤ r₀) (hf : 0 ≤ f) :
    thirdMomentCore r₀ s f ≤ r₀ * (s ^ 2 * f) := by
  unfold thirdMomentCore
  split_ifs with hcut
  · have h := mul_le_mul_of_nonneg_right hcut.le (mul_nonneg (sq_nonneg s) hf)
    nlinarith
  · positivity

theorem finiteWeightedMass.core_third_integrable {n : ℕ} {g : Velocity n → ℝ}
    (hg : finiteWeightedMass g) (hnonneg : ∀ᵐ ξ ∂velocityMeasure n, 0 ≤ g ξ)
    (u : Velocity n) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) :
    Integrable (fun ξ => thirdMomentCore r₀ (centeredSpeed u ξ) (g ξ)) (velocityMeasure n) := by
  have hs := (continuous_centeredSpeed u).measurable
  have hm : Measurable (fun ξ => thirdMomentCore r₀ (centeredSpeed u ξ) (g ξ)) :=
    Measurable.ite (measurableSet_lt hs measurable_const) ((hs.pow_const 3).mul hg.1) measurable_const
  apply ((hg.centered_energy_integrable u).const_mul r₀).mono_nonneg hm.aestronglyMeasurable
  · filter_upwards [hnonneg] with ξ hξ
    unfold thirdMomentCore
    have hsξ := centeredSpeed_nonneg u ξ
    split_ifs <;> positivity
  · filter_upwards [hnonneg] with ξ hξ
    exact core_moment_bound hr₀ hξ

theorem finiteWeightedMass.middle_third_integrable {n : ℕ} {g : Velocity n → ℝ}
    (hg : finiteWeightedMass g) (hnonneg : ∀ᵐ ξ ∂velocityMeasure n, 0 ≤ g ξ)
    (u : Velocity n) (r₀ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    Integrable (fun ξ => thirdMomentMiddle r₀ R (centeredSpeed u ξ) (g ξ)) (velocityMeasure n) := by
  have hs := (continuous_centeredSpeed u).measurable
  have hm : Measurable (fun ξ => thirdMomentMiddle r₀ R (centeredSpeed u ξ) (g ξ)) :=
    Measurable.ite ((measurableSet_le measurable_const hs).inter (measurableSet_lt hs measurable_const))
      ((hs.pow_const 3).mul hg.1) measurable_const
  apply ((hg.outside_energy_integrable u r₀).const_mul R).mono_nonneg hm.aestronglyMeasurable
  · filter_upwards [hnonneg] with ξ hξ
    unfold thirdMomentMiddle
    have hsξ := centeredSpeed_nonneg u ξ
    split_ifs <;> positivity
  · filter_upwards [hnonneg] with ξ hξ
    exact middle_moment_bound hR (centeredSpeed_nonneg u ξ) hξ

theorem integral_core_moment_le {n : ℕ} {g : Velocity n → ℝ}
    (hg : finiteWeightedMass g) (hnonneg : ∀ᵐ ξ ∂velocityMeasure n, 0 ≤ g ξ)
    (u : Velocity n) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) :
    (∫ ξ, thirdMomentCore r₀ (centeredSpeed u ξ) (g ξ) ∂velocityMeasure n) ≤
      r₀ * ∫ ξ, centeredSpeed u ξ ^ 2 * g ξ ∂velocityMeasure n := by
  rw [← integral_const_mul]
  apply integral_mono_ae (hg.core_third_integrable hnonneg u hr₀)
    ((hg.centered_energy_integrable u).const_mul r₀)
  filter_upwards [hnonneg] with ξ hξ
  exact core_moment_bound hr₀ hξ

theorem finiteWeightedMass.centered_third_integrable_of_tail {n : ℕ} {g : Velocity n → ℝ}
    (hg : finiteWeightedMass g) (hnonneg : ∀ᵐ ξ ∂velocityMeasure n, 0 ≤ g ξ)
    (u : Velocity n) {R : ℝ} (hR : 0 ≤ R)
    (htail : Integrable (fun ξ => thirdMomentTail R (centeredSpeed u ξ) (g ξ)) (velocityMeasure n)) :
    Integrable (fun ξ => centeredSpeed u ξ ^ 3 * g ξ) (velocityMeasure n) := by
  have heq : (fun ξ => centeredSpeed u ξ ^ 3 * g ξ) =
      (fun ξ => thirdMomentCore R (centeredSpeed u ξ) (g ξ) +
        thirdMomentTail R (centeredSpeed u ξ) (g ξ)) := by
    funext ξ
    unfold thirdMomentCore thirdMomentTail
    by_cases h : centeredSpeed u ξ < R
    · simp [h, not_le.mpr h]
    · simp [h, le_of_not_gt h]
  rw [heq]
  simpa only [Pi.add_def] using (hg.core_third_integrable hnonneg u hR).add htail

/-- The cold-case estimate with every integrability, positivity, and core
input discharged except for the far third-moment tail and dissipation itself.
The two displayed scalar cutoff conditions are intended to be verified using
the high-density regime and the eventual Gaussian tail bound. -/
theorem AdmissibleProfile.dissipation_of_heat_tail
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f)
    (a : ℝ) {r₀ R q B : ℝ} (hr₀ : 0 ≤ r₀) (hR : 0 < R) (horder : r₀ ≤ R)
    (hq : 0 ≤ q) (hB : 0 < B)
    (htemperature : density (f a) * temperature (f a) ≤ B)
    (hcoreRadius : r₀ * gasDimension n * B ≤ q / 4)
    (habsorb : (2 : ℝ) ^ (n + 1) * Real.exp (-r₀ ^ 2 / (8 * temperature (f a))) ≤
      q / (16 * B * R))
    (htailInt : Integrable
      (fun ξ => thirdMomentTail R (centeredSpeed (meanVelocity (f a)) ξ) (f a ξ)) (velocityMeasure n))
    (hDInt : Integrable (fun ξ => entropyDissipationDensity (f a ξ) (maxwellianSource f a ξ))
      (velocityMeasure n))
    (hheat : q ≤ ∫ ξ, centeredSpeed (meanVelocity (f a)) ξ ^ 3 * f a ξ ∂velocityMeasure n)
    (htail : (∫ ξ, thirdMomentTail R (centeredSpeed (meanVelocity (f a)) ξ) (f a ξ)
      ∂velocityMeasure n) ≤ q / 4) :
    q * density (f a) / (16 * B * R) ≤
      ∫ ξ, entropyDissipationDensity (f a ξ) (maxwellianSource f a ξ) ∂velocityMeasure n := by
  have hg := hf.finite_mass a
  have hnonneg := hf.nonnegative a
  have hcore : (∫ ξ, thirdMomentCore r₀ (centeredSpeed (meanVelocity (f a)) ξ) (f a ξ)
      ∂velocityMeasure n) ≤ q / 4 := by
    calc
      _ ≤ r₀ * ∫ ξ, centeredSpeed (meanVelocity (f a)) ξ ^ 2 * f a ξ ∂velocityMeasure n :=
        integral_core_moment_le hg hnonneg (meanVelocity (f a)) hr₀
      _ = (r₀ * gasDimension n) * (density (f a) * temperature (f a)) := by
        rw [centered_energy_eq_temperature (hf.positive_density a)]
        ring
      _ ≤ (r₀ * gasDimension n) * B := mul_le_mul_of_nonneg_left htemperature
        (mul_nonneg hr₀ (le_trans (by norm_num) (gasDimension_ge_one n)))
      _ ≤ q / 4 := hcoreRadius
  exact dissipation_from_maxwellian_heat_tail (f a) (meanVelocity (f a))
    hR hr₀ horder (hf.positive_temperature a) hB (hf.positive_density a) hq (hf.positive a)
    (hg.core_third_integrable hnonneg (meanVelocity (f a)) hr₀)
    (hg.middle_third_integrable hnonneg (meanVelocity (f a)) r₀ hR.le)
    htailInt (hg.outside_energy_integrable (meanVelocity (f a)) r₀) hDInt
    hheat hcore htail htemperature habsorb

end BGK

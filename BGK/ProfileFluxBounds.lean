module

public import BGK.CanonicalProfiles
public import BGK.TransverseSymmetry
public import BGK.ProfileTails
public import BGK.ProfileDissipation
public import BGK.ScalarBounds
public import BGK.VarianceEntropy
public import BGK.CaptureEntropyIdentity

/-! # Conserved-flux bounds for every admissible BGK shock

These identities and bounds follow from the unchanged mild profile definition.
No extra momentum, variance, transverse-symmetry, or regularity hypothesis is used.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

variable {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ}

theorem AdmissibleProfile.normal_mass_flux (hf : AdmissibleProfile n Ma f)
    (hMa : 1 < Ma) (x : ℝ) :
    (∫ ξ, ξ 0 * f x ξ ∂velocityMeasure n) = upstreamSpeed n Ma := by
  have hh := hf.kinetic_flux_conserved hMa x .mass
  simpa only [kineticFlux, momentWeight, mul_one, upstreamMaxwellian,
    maxwellian_first_moment 1 _ (by norm_num : (0 : ℝ) < 1),
    normalMean, ite_true, one_mul] using hh

theorem AdmissibleProfile.normal_mean_eq (hf : AdmissibleProfile n Ma f)
    (hMa : 1 < Ma) (x : ℝ) :
    meanVelocity (f x) 0 = upstreamSpeed n Ma / density (f x) := by
  rw [meanVelocity, hf.normal_mass_flux hMa x]

theorem AdmissibleProfile.mean_eq_normalMean (hf : AdmissibleProfile n Ma f)
    (hMa : 1 < Ma) (x : ℝ) :
    meanVelocity (f x) = normalMean n (upstreamSpeed n Ma / density (f x)) := by
  ext i
  by_cases hi : i = 0
  · subst i
    simpa only [normalMean, ite_true] using hf.normal_mean_eq hMa x
  · simpa only [normalMean, ite_eq_right hi] using hf.transverse_mean_zero hMa i hi x

theorem AdmissibleProfile.normal_momentum_flux (hf : AdmissibleProfile n Ma f)
    (hMa : 1 < Ma) (x : ℝ) :
    (∫ ξ, (ξ 0) ^ 2 * f x ξ ∂velocityMeasure n) = momentumFlux (upstreamSpeed n Ma) := by
  have hh := hf.kinetic_flux_conserved hMa x (.momentum 0)
  change (∫ ξ, ξ 0 * ξ 0 * f x ξ ∂velocityMeasure n) =
    ∫ ξ, ξ 0 * ξ 0 * maxwellian 1 (normalMean n (upstreamSpeed n Ma)) 1 ξ ∂velocityMeasure n at hh
  simpa only [← pow_two, maxwellian_second_moment (by norm_num : (0 : ℝ) < 1) _
    (by norm_num : (0 : ℝ) < 1), normalMean, ite_true, one_mul, momentumFlux] using hh

/-- The longitudinal centered variance is determined by mass density alone. -/
theorem AdmissibleProfile.longitudinal_variance_eq (hf : AdmissibleProfile n Ma f)
    (hMa : 1 < Ma) (x : ℝ) :
    (∫ ξ, (ξ 0 - meanVelocity (f x) 0) ^ 2 * f x ξ ∂velocityMeasure n) =
      momentumFlux (upstreamSpeed n Ma) - (upstreamSpeed n Ma) ^ 2 / density (f x) := by
  rw [centered_coordinate_second_moment (hf.finite_mass x) (hf.positive_density x),
    hf.normal_momentum_flux hMa x, hf.normal_mean_eq hMa x]
  field_simp [(hf.positive_density x).ne']

/-- Production by the positive Maxwellian excludes zero longitudinal variance. -/
theorem AdmissibleProfile.longitudinal_variance_pos (hf : AdmissibleProfile n Ma f) (x : ℝ) :
    0 < ∫ ξ, (ξ 0 - meanVelocity (f x) 0) ^ 2 * f x ξ ∂velocityMeasure n := by
  let : NeZero (velocityMeasure n) := ⟨by
    intro hz
    have hp := hf.positive_density x
    simp [density, hz] at hp⟩
  have hp : ∀ᵐ ξ ∂velocityMeasure n,
      0 < (ξ 0 - meanVelocity (f x) 0) ^ 2 * f x ξ := by
    filter_upwards [hf.positive x,
      Measure.ae_eval_ne (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0 (meanVelocity (f x) 0)]
      with ξ hξ hne
    exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hξ
  have hn := hp.mono fun ξ hξ => hξ.le
  have hi := (hf.finite_mass x).coordinate_second_integrable 0 (meanVelocity (f x) 0)
  by_contra hnot
  have hz : (∫ ξ, (ξ 0 - meanVelocity (f x) 0) ^ 2 * f x ξ ∂velocityMeasure n) = 0 :=
    le_antisymm (le_of_not_gt hnot) (integral_nonneg_of_ae hn)
  have hae := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz
  obtain ⟨ξ, hξ, hξ'⟩ := (hp.and hae).exists
  exact (ne_of_gt hξ) hξ'

theorem AdmissibleProfile.flux_density_lower_bound (hf : AdmissibleProfile n Ma f)
    (hMa : 1 < Ma) (x : ℝ) :
    (upstreamSpeed n Ma) ^ 2 / momentumFlux (upstreamSpeed n Ma) < density (f x) := by
  have hv := hf.longitudinal_variance_pos x
  rw [hf.longitudinal_variance_eq hMa x] at hv
  have hP : 0 < momentumFlux (upstreamSpeed n Ma) := by unfold momentumFlux; positivity
  apply (div_lt_iff₀ hP).mpr
  have hh := (div_lt_iff₀ (hf.positive_density x)).mp (by linarith :
    (upstreamSpeed n Ma) ^ 2 / density (f x) < momentumFlux (upstreamSpeed n Ma))
  nlinarith

theorem AdmissibleProfile.normal_mean_pos (hf : AdmissibleProfile n Ma f)
    (hMa : 1 < Ma) (x : ℝ) : 0 < meanVelocity (f x) 0 := by
  rw [hf.normal_mean_eq hMa x]
  exact div_pos (upstream_supersonic n hMa).1 (hf.positive_density x)

theorem AdmissibleProfile.normal_mean_upper_bound (hf : AdmissibleProfile n Ma f)
    (hMa : 1 < Ma) (x : ℝ) :
    meanVelocity (f x) 0 < momentumFlux (upstreamSpeed n Ma) / upstreamSpeed n Ma := by
  rw [hf.normal_mean_eq hMa x]
  have hm := (upstream_supersonic n hMa).1
  have hP : 0 < momentumFlux (upstreamSpeed n Ma) := by unfold momentumFlux; positivity
  have hh := (div_lt_iff₀ hP).mp (hf.flux_density_lower_bound hMa x)
  apply (div_lt_div_iff₀ (hf.positive_density x) hm).mpr
  nlinarith

/-- The actual centered variance is one nonnegative summand of total thermal energy. -/
theorem AdmissibleProfile.longitudinal_variance_le_thermal_energy
    (hf : AdmissibleProfile n Ma f) (x : ℝ) :
    (∫ ξ, (ξ 0 - meanVelocity (f x) 0) ^ 2 * f x ξ ∂velocityMeasure n) ≤
      gasDimension n * density (f x) * temperature (f x) := by
  rw [← centered_energy_eq_temperature (hf.positive_density x)]
  apply integral_mono_ae
    ((hf.finite_mass x).coordinate_second_integrable 0 (meanVelocity (f x) 0))
    ((hf.finite_mass x).centered_energy_integrable (meanVelocity (f x)))
  filter_upwards [hf.nonnegative x] with ξ hξ
  rw [centeredSpeed_sq]
  exact mul_le_mul_of_nonneg_right (coordinate_square_le_squaredSpeed (ξ - meanVelocity (f x)) 0) hξ

/-- This discharges the variance hypothesis of the high-density temperature-floor algebra. -/
theorem AdmissibleProfile.flux_variance_bound (hf : AdmissibleProfile n Ma f)
    (hMa : 1 < Ma) (x : ℝ) :
    (upstreamSpeed n Ma) ^ 2 + 1 - (upstreamSpeed n Ma) ^ 2 / density (f x) ≤
      gasDimension n * density (f x) * temperature (f x) := by
  rw [← momentumFlux, ← hf.longitudinal_variance_eq hMa x]
  exact hf.longitudinal_variance_le_thermal_energy x

theorem AdmissibleProfile.temperature_floor_high_density (hf : AdmissibleProfile n Ma f)
    (hMa : 1 < Ma) (x : ℝ) (hρ : 2 ≤ density (f x)) :
    (upstreamSpeed n Ma) ^ 2 / (2 * gasDimension n * density (f x)) ≤ temperature (f x) :=
  temperature_floor_at_high_density hρ
    (lt_of_lt_of_le (by norm_num) (gasDimension_ge_one n)) (hf.flux_variance_bound hMa x)

theorem AdmissibleProfile.longitudinal_temperature_eq (hf : AdmissibleProfile n Ma f)
    (hMa : 1 < Ma) (x : ℝ) :
    (∫ ξ, (ξ 0 - meanVelocity (f x) 0) ^ 2 * f x ξ ∂velocityMeasure n) / density (f x) =
      fluxTemperature (upstreamSpeed n Ma) (1 / density (f x)) := by
  rw [hf.longitudinal_variance_eq hMa x]
  unfold fluxTemperature
  ring

theorem AdmissibleProfile.flux_temperature_pos (hf : AdmissibleProfile n Ma f)
    (hMa : 1 < Ma) (x : ℝ) :
    0 < fluxTemperature (upstreamSpeed n Ma) (1 / density (f x)) := by
  rw [← hf.longitudinal_temperature_eq hMa x]
  exact div_pos (hf.longitudinal_variance_pos x) (hf.positive_density x)

theorem AdmissibleProfile.longitudinal_temperature_upper_bound (hf : AdmissibleProfile n Ma f)
    (hMa : 1 < Ma) (x : ℝ) :
    (∫ ξ, (ξ 0 - meanVelocity (f x) 0) ^ 2 * f x ξ ∂velocityMeasure n) / density (f x) ≤
      momentumFlux (upstreamSpeed n Ma) ^ 2 / (4 * (upstreamSpeed n Ma) ^ 2) := by
  rw [hf.longitudinal_temperature_eq hMa x]
  exact longitudinal_temperature_ceiling _ _ _ (upstream_supersonic n hMa).1

theorem kineticFlux_energy_double {n : ℕ} (g : Velocity n → ℝ) :
    2 * kineticFlux .energy g = ∫ ξ, ξ 0 * squaredSpeed ξ * g ξ ∂velocityMeasure n := by
  unfold kineticFlux
  simp only [momentWeight]
  have he (ξ : Velocity n) : ξ 0 * (squaredSpeed ξ / 2) * g ξ =
      (ξ 0 * squaredSpeed ξ * g ξ) / 2 := by ring
  simp_rw [he, div_eq_mul_inv, integral_mul_const]
  ring

theorem AdmissibleProfile.raw_energy_flux (hf : AdmissibleProfile n Ma f)
    (hMa : 1 < Ma) (x : ℝ) :
    (∫ ξ, ξ 0 * squaredSpeed ξ * f x ξ ∂velocityMeasure n) =
      upstreamSpeed n Ma * ((upstreamSpeed n Ma) ^ 2 + gasDimension n + 2) := by
  have hh := congrArg (fun y : ℝ => 2 * y) (hf.kinetic_flux_conserved hMa x .energy)
  rw [kineticFlux_energy_double, kineticFlux_energy_double] at hh
  rw [hh]
  unfold upstreamMaxwellian
  rw [maxwellian_energy_flux 1 _ (by norm_num : (0 : ℝ) < 1)]
  have hn : squaredSpeed (normalMean n (upstreamSpeed n Ma)) = (upstreamSpeed n Ma) ^ 2 := by
    simp [squaredSpeed, normalMean]
  simp only [hn, normalMean, ite_true, one_mul, mul_one]
  ring

def centeredNormalHeatFlux {n : ℕ} (g : Velocity n → ℝ) : ℝ :=
  ∫ ξ, (ξ 0 - meanVelocity g 0) * squaredSpeed (ξ - meanVelocity g) * g ξ ∂velocityMeasure n

/-- All three conserved fluxes give the exact centered heat flux, without an imposed heat-flux
or moment hypothesis. -/
theorem AdmissibleProfile.centered_heat_flux_eq (hf : AdmissibleProfile n Ma f)
    (hMa : 1 < Ma) (x : ℝ) :
    centeredNormalHeatFlux (f x) =
      upstreamSpeed n Ma * ((upstreamSpeed n Ma) ^ 2 + gasDimension n + 2 +
        (meanVelocity (f x) 0) ^ 2 - gasDimension n * temperature (f x)) -
      2 * momentumFlux (upstreamSpeed n Ma) * meanVelocity (f x) 0 := by
  let u := meanVelocity (f x) 0
  let ρ := density (f x)
  let d := gasDimension n
  let m := upstreamSpeed n Ma
  have hnormal : meanVelocity (f x) = normalMean n u := by
    rw [hf.mean_eq_normalMean hMa x, ← hf.normal_mean_eq hMa x]
  have hE : Integrable (fun ξ => ξ 0 * squaredSpeed ξ * f x ξ) (velocityMeasure n) := by
    convert (hf.kinetic_flux_integrable hMa x .energy).const_mul 2 using 1
    ext ξ
    simp only [momentWeight]
    ring
  have hraw := (hf.finite_mass x).raw_energy_integrable
  have hsecond : Integrable (fun ξ => (ξ 0) ^ 2 * f x ξ) (velocityMeasure n) := by
    simpa only [sub_zero] using (hf.finite_mass x).coordinate_second_integrable 0 0
  have hfirst := (hf.finite_mass x).coordinate_first_integrable 0
  have h0 := (hf.finite_mass x).integrable
  have he : (fun ξ => (ξ 0 - meanVelocity (f x) 0) * squaredSpeed (ξ - meanVelocity (f x)) * f x ξ) =
      fun ξ => ((ξ 0 * squaredSpeed ξ * f x ξ - u * (squaredSpeed ξ * f x ξ)) -
        (2 * u) * ((ξ 0) ^ 2 * f x ξ)) + (3 * u ^ 2) * (ξ 0 * f x ξ) - u ^ 3 * f x ξ := by
    funext ξ
    rw [hnormal, squaredSpeed_sub_normalMean]
    simp only [normalMean, ite_true]
    ring
  have I1 := integral_sub hE (hraw.const_mul u)
  have I2 := integral_sub (hE.sub (hraw.const_mul u)) (hsecond.const_mul (2 * u))
  have I3 := integral_add ((hE.sub (hraw.const_mul u)).sub (hsecond.const_mul (2 * u)))
    (hfirst.const_mul (3 * u ^ 2))
  have I4 := integral_sub (((hE.sub (hraw.const_mul u)).sub (hsecond.const_mul (2 * u))).add
    (hfirst.const_mul (3 * u ^ 2))) (h0.const_mul (u ^ 3))
  simp only [Pi.sub_apply, Pi.add_apply] at I1 I2 I3 I4
  unfold centeredNormalHeatFlux
  rw [he, I4, I3, I2, I1]
  simp only [integral_const_mul]
  rw [hf.raw_energy_flux hMa x, hf.normal_momentum_flux hMa x, hf.normal_mass_flux hMa x]
  change m * (m ^ 2 + d + 2) - u * (∫ ξ, squaredSpeed ξ * f x ξ ∂velocityMeasure n) -
    (2 * u) * momentumFlux m + (3 * u ^ 2) * m - u ^ 3 * ρ =
      m * (m ^ 2 + d + 2 + u ^ 2 - d * temperature (f x)) - 2 * momentumFlux m * u
  have hρu : u * ρ = m := by
    dsimp only [u, ρ, m]
    rw [hf.normal_mean_eq hMa x, div_mul_cancel₀ _ (hf.positive_density x).ne']
  have hthermal := temperature_eq_raw_energy (hf.finite_mass x) (hf.positive_density x)
  rw [hnormal, show squaredSpeed (normalMean n u) = u ^ 2 by simp [squaredSpeed, normalMean]] at hthermal
  have hden : gasDimension n * density (f x) ≠ 0 := mul_ne_zero
    (ne_of_gt (lt_of_lt_of_le (by norm_num) (gasDimension_ge_one n))) (hf.positive_density x).ne'
  have hrawEq := (eq_div_iff hden).mp hthermal
  change temperature (f x) * (d * ρ) =
    (∫ ξ, squaredSpeed ξ * f x ξ ∂velocityMeasure n) - u ^ 2 * ρ at hrawEq
  have hr : (∫ ξ, squaredSpeed ξ * f x ξ ∂velocityMeasure n) = d * ρ * temperature (f x) + u ^ 2 * ρ := by
    nlinarith
  rw [hr]
  nlinarith [congrArg (fun z : ℝ => u ^ 2 * z) hρu,
    congrArg (fun z : ℝ => d * temperature (f x) * z) hρu]

/-- Completing the square yields the heat-flux lower bound uniformly in density. -/
theorem AdmissibleProfile.centered_heat_flux_lower_bound (hf : AdmissibleProfile n Ma f)
    (hMa : 1 < Ma) (x : ℝ) :
    upstreamSpeed n Ma * (gasDimension n - 1 / (upstreamSpeed n Ma) ^ 2 -
      gasDimension n * temperature (f x)) ≤ centeredNormalHeatFlux (f x) := by
  rw [hf.centered_heat_flux_eq hMa x]
  have hm := (upstream_supersonic n hMa).1
  have hs := mul_nonneg hm.le
    (sq_nonneg (meanVelocity (f x) 0 - momentumFlux (upstreamSpeed n Ma) / upstreamSpeed n Ma))
  have he : upstreamSpeed n Ma * ((upstreamSpeed n Ma) ^ 2 + gasDimension n + 2 +
        (meanVelocity (f x) 0) ^ 2 - gasDimension n * temperature (f x)) -
      2 * momentumFlux (upstreamSpeed n Ma) * meanVelocity (f x) 0 -
      upstreamSpeed n Ma * (gasDimension n - 1 / (upstreamSpeed n Ma) ^ 2 -
        gasDimension n * temperature (f x)) =
      upstreamSpeed n Ma * (meanVelocity (f x) 0 -
        momentumFlux (upstreamSpeed n Ma) / upstreamSpeed n Ma) ^ 2 := by
    unfold momentumFlux
    field_simp [hm.ne']
    ring
  linarith

theorem centered_normal_heat_abs_le {n : ℕ} (u ξ : Velocity n) {g : ℝ} (hg : 0 ≤ g) :
    |(ξ 0 - u 0) * squaredSpeed (ξ - u) * g| ≤ centeredSpeed u ξ ^ 3 * g := by
  have hs := centeredSpeed_nonneg u ξ
  have hs2 := centeredSpeed_sq u ξ
  have hc := coordinate_square_le_squaredSpeed (ξ - u) 0
  have hcoord : |ξ 0 - u 0| ≤ centeredSpeed u ξ := by
    change (ξ 0 - u 0) ^ 2 ≤ squaredSpeed (ξ - u) at hc
    nlinarith [sq_abs (ξ 0 - u 0), abs_nonneg (ξ 0 - u 0)]
  rw [abs_mul, abs_mul, abs_of_nonneg (squaredSpeed_nonneg _), abs_of_nonneg hg,
    ← hs2]
  have hm := mul_le_mul_of_nonneg_right hcoord (mul_nonneg (sq_nonneg (centeredSpeed u ξ)) hg)
  nlinarith

theorem AdmissibleProfile.centered_heat_flux_le_third_moment (hf : AdmissibleProfile n Ma f)
    (hMa : 1 < Ma) (x : ℝ) :
    centeredNormalHeatFlux (f x) ≤
      ∫ ξ, centeredSpeed (meanVelocity (f x)) ξ ^ 3 * f x ξ ∂velocityMeasure n := by
  have hthird := hf.centered_third_moment_integrable hMa x
  have hmeas : Measurable (fun ξ => (ξ 0 - meanVelocity (f x) 0) *
      squaredSpeed (ξ - meanVelocity (f x)) * f x ξ) := by
    exact (((continuous_apply 0).sub continuous_const).mul
      (continuous_squaredSpeed.comp (continuous_id.sub continuous_const))).measurable.mul
        (hf.finite_mass x).1
  have hi : Integrable (fun ξ => (ξ 0 - meanVelocity (f x) 0) *
      squaredSpeed (ξ - meanVelocity (f x)) * f x ξ) (velocityMeasure n) := by
    apply hthird.mono' hmeas.aestronglyMeasurable
    filter_upwards [hf.nonnegative x] with ξ hξ
    exact centered_normal_heat_abs_le _ _ hξ
  apply integral_mono_ae hi hthird
  filter_upwards [hf.nonnegative x] with ξ hξ
  exact (le_abs_self _).trans (centered_normal_heat_abs_le _ _ hξ)

theorem sonic_heat_gap_pos (n : ℕ) {Ma : ℝ} (hMa : 1 < Ma) :
    0 < gasDimension n - 1 / (upstreamSpeed n Ma) ^ 2 := by
  obtain ⟨hm, hshock⟩ := upstream_supersonic n hMa
  apply sub_pos.mpr
  apply (div_lt_iff₀ (sq_pos_of_pos hm)).mpr
  nlinarith [gasDimension_ge_one n]

/-- Every sufficiently cold spatial section carries an explicit positive third moment. -/
theorem AdmissibleProfile.cold_third_moment_lower_bound (hf : AdmissibleProfile n Ma f)
    (hMa : 1 < Ma) (x : ℝ)
    (hcold : gasDimension n * temperature (f x) ≤
      (gasDimension n - 1 / (upstreamSpeed n Ma) ^ 2) / 2) :
    upstreamSpeed n Ma / 2 * (gasDimension n - 1 / (upstreamSpeed n Ma) ^ 2) ≤
      ∫ ξ, centeredSpeed (meanVelocity (f x)) ξ ^ 3 * f x ξ ∂velocityMeasure n := by
  have h1 := hf.centered_heat_flux_lower_bound hMa x
  have h2 := hf.centered_heat_flux_le_third_moment hMa x
  have hm := (upstream_supersonic n hMa).1
  nlinarith [mul_le_mul_of_nonneg_left hcold hm.le]

/-- On the hot region, the conserved fluxes supply the small-variance hypothesis in the
entropy dissipation bound; all kinetic integrability hypotheses are also discharged. -/
theorem AdmissibleProfile.dissipation_of_high_temperature (hf : AdmissibleProfile n Ma f)
    (hMa : 1 < Ma) (x : ℝ)
    (hhot : momentumFlux (upstreamSpeed n Ma) ^ 2 / (2 * (upstreamSpeed n Ma) ^ 2) ≤
      temperature (f x)) :
    varianceDissipationConstant * density (f x) ≤
      kineticDissipation (f x) (maxwellianSource f x) := by
  apply dissipation_from_small_longitudinal_variance (f x) (meanVelocity (f x))
    (hf.positive_density x) (hf.positive_temperature x) (hf.positive x)
    (hf.finite_mass x).integrable
    ((hf.finite_mass x).coordinate_second_integrable 0 (meanVelocity (f x) 0))
    (hf.entropy_integrable hMa x).2 rfl
  have hv := hf.longitudinal_temperature_upper_bound hMa x
  have he : momentumFlux (upstreamSpeed n Ma) ^ 2 / (2 * (upstreamSpeed n Ma) ^ 2) =
      2 * (momentumFlux (upstreamSpeed n Ma) ^ 2 / (4 * (upstreamSpeed n Ma) ^ 2)) := by ring
  rw [he] at hhot
  have hh : (∫ ξ, (ξ 0 - meanVelocity (f x) 0) ^ 2 * f x ξ ∂velocityMeasure n) /
      density (f x) ≤ temperature (f x) / 2 := by linarith
  have hh' := (div_le_iff₀ (hf.positive_density x)).mp hh
  nlinarith

end BGK

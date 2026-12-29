module

public import BGK.MomentContinuity
public import BGK.CharacteristicBounds

/-!
# Canonical reconstruction of every admissible profile

Incoming data are removed along a countable sequence of spatial sections.
No pointwise-in-velocity assumption is added to the mild profile definition.
The resulting representative is jointly continuous and has the same moments.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology

theorem density_congr_ae {n : ℕ} {f g : Velocity n → ℝ} (h : f =ᵐ[velocityMeasure n] g) :
    density f = density g := integral_congr_ae h

theorem meanVelocity_congr_ae {n : ℕ} {f g : Velocity n → ℝ} (h : f =ᵐ[velocityMeasure n] g) :
    meanVelocity f = meanVelocity g := by
  funext i
  unfold meanVelocity
  rw [density_congr_ae h]
  congr 1
  exact integral_congr_ae (h.mono fun ξ hξ => congrArg (fun a : ℝ => ξ i * a) hξ)

theorem temperature_congr_ae {n : ℕ} {f g : Velocity n → ℝ} (h : f =ᵐ[velocityMeasure n] g) :
    temperature f = temperature g := by
  unfold temperature
  rw [density_congr_ae h, meanVelocity_congr_ae h]
  congr 1
  exact integral_congr_ae (h.mono fun ξ hξ => congrArg (fun a : ℝ => squaredSpeed (ξ - meanVelocity g) * a) hξ)

theorem kineticMoment_congr_ae {n : ℕ} {f g : Velocity n → ℝ}
    (h : f =ᵐ[velocityMeasure n] g) (i : MomentIndex n) : kineticMoment i f = kineticMoment i g :=
  integral_congr_ae (h.mono fun ξ hξ => congrArg (fun a : ℝ => momentWeight i ξ * a) hξ)

theorem kineticFlux_congr_ae {n : ℕ} {f g : Velocity n → ℝ}
    (h : f =ᵐ[velocityMeasure n] g) (i : MomentIndex n) : kineticFlux i f = kineticFlux i g :=
  integral_congr_ae (h.mono fun ξ hξ => congrArg (fun a : ℝ => ξ 0 * momentWeight i ξ * a) hξ)

theorem AdmissibleProfile.eq_reconstruct_of_same_source
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma)
    (p : CompactMaxwellianPath n)
    (hs : ∀ x ξ, maxwellianSource f x ξ = p.source x ξ) (x : ℝ) :
    f x =ᵐ[velocityMeasure n] p.reconstruct x := by
  obtain ⟨H, _, hH⟩ := hf.density_bounded hMa
  have hEm : Measurable p.envelope := by
    exact (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_squaredSpeed))).measurable
  have hb (y : ℝ) : ∀ᵐ ξ ∂velocityMeasure n, |f y ξ| ≤ p.envelope ξ := by
    have h := hf.source_bound y hH univ MeasurableSet.univ p.envelope hEm
      (fun ξ => (p.envelope_pos ξ).le) (fun t ξ _ => by rw [hs]; exact p.source_le_envelope t ξ)
    filter_upwards [h, hf.nonnegative y] with ξ hξ hpos
    rw [abs_of_nonneg hpos]
    exact hξ (mem_univ ξ)
  have hdiff (a : ℝ) : ∀ᵐ ξ ∂velocityMeasure n, ξ 0 ≠ 0 →
      f x ξ - p.reconstruct x ξ = Real.exp (-(x - a) / ξ 0) * (f a ξ - p.reconstruct a ξ) := by
    filter_upwards [hf.characteristic_identity a x] with ξ hξ
    intro hv
    have hfξ := hξ hv
    have hpξ := p.reconstruct_duhamel a x ξ hv
    have hsource : characteristicSource f x ξ =
        (fun t => Real.exp (-(x - t) / ξ 0) / ξ 0 * p.source t ξ) := by
      funext t
      unfold characteristicSource
      rw [hs]
    rw [hsource] at hfξ
    linarith
  have hall : ∀ᵐ ξ ∂velocityMeasure n, ∀ k : ℕ, ξ 0 ≠ 0 →
      |f x ξ - p.reconstruct x ξ| ≤ Real.exp (-(k : ℝ) / |ξ 0|) * (2 * p.envelope ξ) := by
    apply ae_all_iff.mpr
    intro k
    filter_upwards [hdiff (x - k), hdiff (x + k), hb (x - k), hb (x + k)]
      with ξ hm hp hbm hbp
    intro hv
    have hbound (a : ℝ) (ha : |f a ξ| ≤ p.envelope ξ)
        (he : f x ξ - p.reconstruct x ξ =
          Real.exp (-(x - a) / ξ 0) * (f a ξ - p.reconstruct a ξ)) :
        |f x ξ - p.reconstruct x ξ| ≤ Real.exp (-(x - a) / ξ 0) * (2 * p.envelope ξ) := by
      rw [he, abs_mul, abs_of_pos (Real.exp_pos _)]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have h := (abs_sub (f a ξ) (p.reconstruct a ξ)).trans
        (add_le_add ha (p.abs_reconstruct_le_envelope a ξ))
      linarith
    rcases lt_or_gt_of_ne hv with hvneg | hvpos
    · have h := hbound (x + k) hbp (hp hv)
      have he : -(x - (x + (k : ℝ))) / ξ 0 = -(k : ℝ) / |ξ 0| := by
        rw [abs_of_neg hvneg]
        ring
      rwa [he] at h
    · have h := hbound (x - k) hbm (hm hv)
      have he : -(x - (x - (k : ℝ))) / ξ 0 = -(k : ℝ) / |ξ 0| := by
        rw [abs_of_pos hvpos]
        ring
      rwa [he] at h
  filter_upwards [hall, Measure.ae_eval_ne (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0 0]
    with ξ hξ hv
  have hlim : Tendsto (fun k : ℕ => Real.exp (-(k : ℝ) / |ξ 0|) * (2 * p.envelope ξ)) atTop (𝓝 0) := by
    have hnat : Tendsto (fun k : ℕ => (k : ℝ) / |ξ 0|) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const (abs_pos.mpr hv)
    simpa only [Function.comp_def, neg_div, zero_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hnat).mul_const (2 * p.envelope ξ)
  have hz := ge_of_tendsto hlim (Eventually.of_forall fun k => hξ k hv)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))

/-- Every admissible profile is represented by a compact physical moment path
and its canonical characteristic integral, with equality at each spatial point
almost everywhere in velocity. The compact-range constants may depend on the
profile. This does not assert uniform smallness near the sonic state. -/
theorem AdmissibleProfile.exists_canonical_representation
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma) :
    ∃ p : CompactMaxwellianPath n, p.MomentsMatch ∧
      p.rho = (fun x => density (f x)) ∧ p.mean = (fun x => meanVelocity (f x)) ∧
      p.temp = (fun x => temperature (f x)) ∧ ∀ x, f x =ᵐ[velocityMeasure n] p.reconstruct x := by
  obtain ⟨p, hρ, hu, hT⟩ := hf.exists_compactMomentPath hMa
  have hs (x : ℝ) (ξ : Velocity n) : maxwellianSource f x ξ = p.source x ξ := by
    simp only [maxwellianSource, CompactMaxwellianPath.source, hρ, hu, hT]
  have he (x : ℝ) := hf.eq_reconstruct_of_same_source hMa p hs x
  refine ⟨p, ⟨?_, ?_, ?_⟩, hρ, hu, hT, he⟩
  · intro x
    rw [← density_congr_ae (he x), hρ]
  · intro x
    rw [← meanVelocity_congr_ae (he x), hu]
  · intro x
    rw [← temperature_congr_ae (he x), hT]

namespace CompactMaxwellianPath

variable {n : ℕ} (p : CompactMaxwellianPath n)

theorem collision_moments_of_momentsMatch (h : p.MomentsMatch) (x : ℝ) (i : MomentIndex n) :
    kineticMoment i (p.reconstruct x) = kineticMoment i (p.source x) := by
  have hρ : 0 < density (p.reconstruct x) := by rw [h.density_eq]; exact p.positive_rho x
  cases i with
  | mass => rw [p.source_mass, kineticMoment_mass, h.density_eq]
  | momentum i =>
    rw [p.source_momentum]
    have he : kineticMoment (.momentum i) (p.reconstruct x) =
        meanVelocity (p.reconstruct x) i * density (p.reconstruct x) :=
      (div_mul_cancel₀ _ hρ.ne').symm
    rw [he, h.mean_eq, h.density_eq]
    ring
  | energy =>
    rw [p.source_energy]
    have hT := temperature_eq_conservative_moments (p.reconstruct_finiteWeightedMass x) hρ
    rw [h.temperature_eq, h.mean_eq, h.density_eq] at hT
    have hd : gasDimension n * p.rho x ≠ 0 := mul_ne_zero
      (ne_of_gt (lt_of_lt_of_le (by norm_num) (gasDimension_ge_one n))) (p.positive_rho x).ne'
    have he := (eq_div_iff hd).mp hT
    nlinarith

theorem kineticFlux_constant (h : p.MomentsMatch) (i : MomentIndex n) (a b : ℝ) :
    kineticFlux i (p.reconstruct a) = kineticFlux i (p.reconstruct b) := by
  have hD (x : ℝ) : HasDerivAt (fun y => kineticFlux i (p.reconstruct y)) 0 x := by
    have he := p.collision_moments_of_momentsMatch h x i
    simpa only [he, sub_self] using p.hasDerivAt_kineticFlux i x
  exact is_const_of_deriv_eq_zero (fun x => (hD x).differentiableAt) (fun x => (hD x).deriv) a b

theorem reconstruct_flux_limit_atBot {ρ T : ℝ} {u : Velocity n} (hT : 0 < T)
    (hρlim : Tendsto p.rho atBot (𝓝 ρ)) (hulim : Tendsto p.mean atBot (𝓝 u))
    (hTlim : Tendsto p.temp atBot (𝓝 T)) (i : MomentIndex n) :
    Tendsto (fun x => kineticFlux i (p.reconstruct x)) atBot (𝓝 (kineticFlux i (maxwellian ρ u T))) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun ξ => |ξ 0 * momentWeight i ξ| * p.envelope ξ)
  · exact Eventually.of_forall fun x => (p.reconstruct_flux_integrable i x).aestronglyMeasurable
  · apply Eventually.of_forall
    intro x
    apply Eventually.of_forall
    intro ξ
    change ‖ξ 0 * momentWeight i ξ * p.reconstruct x ξ‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (p.abs_reconstruct_le_envelope x ξ) (abs_nonneg _)
  · exact p.flux_envelope_integrable i
  · apply Eventually.of_forall
    intro ξ
    exact tendsto_const_nhds.mul (tendsto_transportAverage_atBot _ (p.continuous_source_spatial ξ)
      (fun x => p.abs_source_le_envelope x ξ) (p.source_tendsto hT hρlim hulim hTlim ξ))

theorem kineticFlux_eq_endstate (h : p.MomentsMatch) {ρ T : ℝ} {u : Velocity n} (hT : 0 < T)
    (hρlim : Tendsto p.rho atBot (𝓝 ρ)) (hulim : Tendsto p.mean atBot (𝓝 u))
    (hTlim : Tendsto p.temp atBot (𝓝 T)) (i : MomentIndex n) (x : ℝ) :
    kineticFlux i (p.reconstruct x) = kineticFlux i (maxwellian ρ u T) := by
  have hl := p.reconstruct_flux_limit_atBot hT hρlim hulim hTlim i
  have he : (fun y => kineticFlux i (p.reconstruct y)) =
      (fun _ => kineticFlux i (p.reconstruct x)) := funext fun y => p.kineticFlux_constant h i y x
  rw [he] at hl
  exact tendsto_nhds_unique tendsto_const_nhds hl

end CompactMaxwellianPath

theorem AdmissibleProfile.kinetic_flux_integrable
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma)
    (x : ℝ) (i : MomentIndex n) :
    Integrable (fun ξ => ξ 0 * momentWeight i ξ * f x ξ) (velocityMeasure n) := by
  obtain ⟨p, _, _, _, _, he⟩ := hf.exists_canonical_representation hMa
  apply (p.reconstruct_flux_integrable i x).congr
  exact (he x).symm.mono fun ξ hξ => congrArg (fun a : ℝ => ξ 0 * momentWeight i ξ * a) hξ

/-- Mass, all momentum fluxes, and energy flux are conserved for the original
mild profile and have the upstream Maxwellian values. No additional
regularity or third-moment assumption is imposed on the profile. -/
theorem AdmissibleProfile.kinetic_flux_conserved
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma)
    (x : ℝ) (i : MomentIndex n) :
    kineticFlux i (f x) = kineticFlux i (upstreamMaxwellian n Ma) := by
  obtain ⟨p, hmatch, hρ, hu, hT, he⟩ := hf.exists_canonical_representation hMa
  have hρlim := (hf.density_limits hMa).1
  have hlim := hf.mean_temperature_limits hMa
  rw [← hρ] at hρlim
  have hulim : Tendsto p.mean atBot (𝓝 (normalMean n (upstreamSpeed n Ma))) := by
    simpa only [hu] using hlim.1
  have hTlim : Tendsto p.temp atBot (𝓝 1) := by simpa only [hT] using hlim.2.1
  rw [kineticFlux_congr_ae (he x)]
  exact p.kineticFlux_eq_endstate hmatch (by norm_num) hρlim hulim hTlim i x

end BGK

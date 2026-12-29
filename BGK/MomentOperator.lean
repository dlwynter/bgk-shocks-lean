module

public import BGK.KineticReconstruction
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The actual nonlinear BGK moment operator

All momentum coordinates are retained. For a compact physical trial path,
`momentOperator` is `J + mom(f) - mom(M) - J₀`. The flux derivative is proved
under the velocity integral. Its domination has no grazing-velocity singularity:
the factor of normal velocity in the flux cancels the transport denominator.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology

inductive MomentIndex (n : ℕ)
  | mass
  | momentum (i : Fin (n + 1))
  | energy
  deriving DecidableEq

def momentWeight {n : ℕ} : MomentIndex n → Velocity n → ℝ
  | .mass, _ => 1
  | .momentum i, ξ => ξ i
  | .energy, ξ => squaredSpeed ξ / 2

def kineticMoment {n : ℕ} (i : MomentIndex n) (f : Velocity n → ℝ) : ℝ :=
  ∫ ξ, momentWeight i ξ * f ξ ∂velocityMeasure n

def kineticFlux {n : ℕ} (i : MomentIndex n) (f : Velocity n → ℝ) : ℝ :=
  ∫ ξ, ξ 0 * momentWeight i ξ * f ξ ∂velocityMeasure n

theorem kineticMoment_mass {n : ℕ} (f : Velocity n → ℝ) :
    kineticMoment .mass f = density f := by simp [kineticMoment, momentWeight, density]

theorem kineticMoment_energy {n : ℕ} (f : Velocity n → ℝ) :
    kineticMoment .energy f = (∫ ξ, squaredSpeed ξ * f ξ ∂velocityMeasure n) / 2 := by
  unfold kineticMoment
  simp_rw [momentWeight, div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, integral_mul_const]

theorem temperature_eq_raw_energy {n : ℕ} {f : Velocity n → ℝ}
    (hf : finiteWeightedMass f) (hρ : 0 < density f) :
    temperature f = ((∫ ξ, squaredSpeed ξ * f ξ ∂velocityMeasure n) -
      squaredSpeed (meanVelocity f) * density f) / (gasDimension n * density f) := by
  have hraw (i : Fin (n + 1)) : Integrable (fun ξ => ξ i ^ 2 * f ξ) (velocityMeasure n) := by
    simpa only [sub_zero] using hf.coordinate_second_integrable i 0
  have hc : (∫ ξ, squaredSpeed (ξ - meanVelocity f) * f ξ ∂velocityMeasure n) =
      (∫ ξ, squaredSpeed ξ * f ξ ∂velocityMeasure n) - squaredSpeed (meanVelocity f) * density f := by
    simp only [squaredSpeed, Pi.sub_apply, Finset.sum_mul]
    rw [integral_finsetSum Finset.univ (fun i _ => hf.coordinate_second_integrable i _),
      integral_finsetSum Finset.univ (fun i _ => hraw i)]
    simp_rw [centered_coordinate_second_moment hf hρ]
    simp only [Finset.sum_sub_distrib]
  exact congrArg (fun a => a / (gasDimension n * density f)) hc

theorem continuous_momentWeight {n : ℕ} (i : MomentIndex n) : Continuous (momentWeight i) := by
  cases i with
  | mass => exact continuous_const
  | momentum i => exact continuous_apply i
  | energy => exact continuous_squaredSpeed.div_const 2

theorem momentWeight_gaussian_integrable {n : ℕ} (i : MomentIndex n) {c : ℝ} (hc : 0 < c) :
    Integrable (fun ξ => momentWeight i ξ * Real.exp (-c * squaredSpeed ξ)) (velocityMeasure n) := by
  have hT : 0 < 1 / (2 * c) := by positivity
  have hρ : 0 < Real.sqrt (Real.pi / c) ^ (n + 1) :=
    pow_pos (Real.sqrt_pos.mpr (by positivity)) _
  have he (ξ : Velocity n) : Real.exp (-c * squaredSpeed ξ) =
      maxwellian (Real.sqrt (Real.pi / c) ^ (n + 1)) (0 : Velocity n) (1 / (2 * c)) ξ := by
    simpa only [sub_zero] using gaussian_as_maxwellian hc (0 : Velocity n) ξ
  simp_rw [he]
  cases i with
  | mass => simpa only [momentWeight, one_mul] using maxwellian_integrable _ (0 : Velocity n) hT
  | momentum i => exact maxwellian_coordinate_first_integrable _ _ hT i
  | energy =>
    convert ((maxwellian_finiteWeightedMass hρ hT (0 : Velocity n)).raw_energy_integrable).div_const 2 using 1
    funext ξ
    simp only [momentWeight]
    ring

theorem fluxWeight_gaussian_integrable {n : ℕ} (i : MomentIndex n) {c : ℝ} (hc : 0 < c) :
    Integrable (fun ξ => ξ 0 * momentWeight i ξ * Real.exp (-c * squaredSpeed ξ))
      (velocityMeasure n) := by
  have hT : 0 < 1 / (2 * c) := by positivity
  have he (ξ : Velocity n) : Real.exp (-c * squaredSpeed ξ) =
      maxwellian (Real.sqrt (Real.pi / c) ^ (n + 1)) (0 : Velocity n) (1 / (2 * c)) ξ := by
    simpa only [sub_zero] using gaussian_as_maxwellian hc (0 : Velocity n) ξ
  simp_rw [he]
  cases i with
  | mass =>
    simpa only [momentWeight, mul_one] using maxwellian_coordinate_first_integrable _ (0 : Velocity n) hT 0
  | momentum i =>
    simpa only [momentWeight, Pi.zero_apply, sub_zero, pow_one] using
      maxwellian_centered_mixed_integrable _ (0 : Velocity n) hT 0 i 1 1
  | energy =>
    convert (maxwellian_energy_flux_integrable
      (Real.sqrt (Real.pi / c) ^ (n + 1)) (0 : Velocity n) hT 0).div_const 2 using 1
    funext ξ
    simp only [momentWeight]
    ring

namespace CompactMaxwellianPath

variable {n : ℕ} (p : CompactMaxwellianPath n)

def momentOperator (J₀ : MomentIndex n → ℝ) (x : ℝ) (i : MomentIndex n) : ℝ :=
  kineticFlux i (p.reconstruct x) + kineticMoment i (p.reconstruct x) -
    kineticMoment i (p.source x) - J₀ i

theorem moment_envelope_integrable (i : MomentIndex n) :
    Integrable (fun ξ => |momentWeight i ξ| * p.envelope ξ) (velocityMeasure n) := by
  have h := ((momentWeight_gaussian_integrable i p.envelopeRate_pos).const_mul p.envelopeCoefficient).abs
  convert h using 1
  funext ξ
  simp only [abs_mul, abs_of_pos p.envelopeCoefficient_pos, abs_of_pos (Real.exp_pos _)]
  unfold envelope
  ring

theorem flux_envelope_integrable (i : MomentIndex n) :
    Integrable (fun ξ => |ξ 0 * momentWeight i ξ| * p.envelope ξ) (velocityMeasure n) := by
  have h := ((fluxWeight_gaussian_integrable i p.envelopeRate_pos).const_mul p.envelopeCoefficient).abs
  convert h using 1
  funext ξ
  simp only [abs_mul, abs_of_pos p.envelopeCoefficient_pos, abs_of_pos (Real.exp_pos _)]
  unfold envelope
  ring

theorem weighted_integrable_of_envelope {φ f : Velocity n → ℝ} (hφ : Continuous φ)
    (hf : Measurable f) (hb : ∀ ξ, |f ξ| ≤ p.envelope ξ)
    (hint : Integrable (fun ξ => |φ ξ| * p.envelope ξ) (velocityMeasure n)) :
    Integrable (fun ξ => φ ξ * f ξ) (velocityMeasure n) := by
  apply hint.mono' (hφ.measurable.mul hf).aestronglyMeasurable
  apply Eventually.of_forall
  intro ξ
  change ‖φ ξ * f ξ‖ ≤ |φ ξ| * p.envelope ξ
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hb ξ) (abs_nonneg _)

theorem source_moment_integrable (i : MomentIndex n) (x : ℝ) :
    Integrable (fun ξ => momentWeight i ξ * p.source x ξ) (velocityMeasure n) :=
  p.weighted_integrable_of_envelope (continuous_momentWeight i)
    (continuous_maxwellian _ _ _).measurable (p.abs_source_le_envelope x)
    (p.moment_envelope_integrable i)

theorem reconstruct_moment_integrable (i : MomentIndex n) (x : ℝ) :
    Integrable (fun ξ => momentWeight i ξ * p.reconstruct x ξ) (velocityMeasure n) :=
  p.weighted_integrable_of_envelope (continuous_momentWeight i)
    (p.continuous_reconstruct_velocity x).measurable (p.abs_reconstruct_le_envelope x)
    (p.moment_envelope_integrable i)

theorem reconstruct_flux_integrable (i : MomentIndex n) (x : ℝ) :
    Integrable (fun ξ => ξ 0 * momentWeight i ξ * p.reconstruct x ξ) (velocityMeasure n) :=
  p.weighted_integrable_of_envelope ((continuous_apply 0).mul (continuous_momentWeight i))
    (p.continuous_reconstruct_velocity x).measurable (p.abs_reconstruct_le_envelope x)
    (p.flux_envelope_integrable i)

theorem reconstruct_flux_bound (i : MomentIndex n) (x : ℝ) :
    |kineticFlux i (p.reconstruct x)| ≤ ∫ ξ, |ξ 0 * momentWeight i ξ| * p.envelope ξ ∂velocityMeasure n := by
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae (p.reconstruct_flux_integrable i x).abs (p.flux_envelope_integrable i)
  exact Eventually.of_forall fun ξ => by
    change |ξ 0 * momentWeight i ξ * p.reconstruct x ξ| ≤ |ξ 0 * momentWeight i ξ| * p.envelope ξ
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (p.abs_reconstruct_le_envelope x ξ) (abs_nonneg _)

/-- The normal velocity cancels before domination. The exceptional grazing
hyperplane is removed using its zero product-Lebesgue measure. -/
theorem hasDerivAt_kineticFlux (i : MomentIndex n) (x : ℝ) :
    HasDerivAt (fun y => kineticFlux i (p.reconstruct y))
      (kineticMoment i (p.source x) - kineticMoment i (p.reconstruct x)) x := by
  let F : ℝ → Velocity n → ℝ := fun y ξ => ξ 0 * momentWeight i ξ * p.reconstruct y ξ
  let F' : ℝ → Velocity n → ℝ := fun y ξ => momentWeight i ξ * (p.source y ξ - p.reconstruct y ξ)
  have hmeas (y : ℝ) : AEStronglyMeasurable (F y) (velocityMeasure n) :=
    (p.reconstruct_flux_integrable i y).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable (F' x) (velocityMeasure n) := by
    exact ((continuous_momentWeight i).mul
      ((continuous_maxwellian _ _ _).sub (p.continuous_reconstruct_velocity x))).aestronglyMeasurable
  have hbound : ∀ᵐ ξ ∂velocityMeasure n, ∀ y ∈ (univ : Set ℝ),
      ‖F' y ξ‖ ≤ 2 * (|momentWeight i ξ| * p.envelope ξ) := by
    apply Eventually.of_forall
    intro ξ y _
    change ‖momentWeight i ξ * (p.source y ξ - p.reconstruct y ξ)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul]
    have h := (abs_sub (p.source y ξ) (p.reconstruct y ξ)).trans
      (add_le_add (p.abs_source_le_envelope y ξ) (p.abs_reconstruct_le_envelope y ξ))
    nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg (momentWeight i ξ))]
  have hdiff : ∀ᵐ ξ ∂velocityMeasure n, ∀ y ∈ (univ : Set ℝ),
      HasDerivAt (fun t => F t ξ) (F' y ξ) y := by
    filter_upwards [Measure.ae_eval_ne (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0 0] with ξ hξ
    intro y _
    convert (p.hasDerivAt_reconstruct y ξ hξ).const_mul (ξ 0 * momentWeight i ξ) using 1
    dsimp [F']
    field_simp
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := univ) (μ := velocityMeasure n) (F := F) (F' := F')
    (bound := fun ξ => 2 * (|momentWeight i ξ| * p.envelope ξ)) (Filter.univ_mem)
    (Eventually.of_forall hmeas) (p.reconstruct_flux_integrable i x) hmeas' hbound
    ((p.moment_envelope_integrable i).const_mul 2) hdiff).2
  have hI : (∫ ξ, F' x ξ ∂velocityMeasure n) =
      kineticMoment i (p.source x) - kineticMoment i (p.reconstruct x) := by
    simp only [F', mul_sub, integral_sub (p.source_moment_integrable i x)
      (p.reconstruct_moment_integrable i x), kineticMoment]
  simpa only [F, hI, kineticFlux] using h

/-- A zero of the actual moment operator has both the prescribed flux and
collision-invariant moment closure. Boundedness rules out the spurious
homogeneous solution of `J' = J - J₀`. -/
theorem momentOperator_zero_iff (J₀ : MomentIndex n → ℝ) :
    (∀ x i, p.momentOperator J₀ x i = 0) ↔
      (∀ x i, kineticFlux i (p.reconstruct x) = J₀ i) ∧
      (∀ x i, kineticMoment i (p.reconstruct x) = kineticMoment i (p.source x)) := by
  constructor
  · intro h
    have hflux (i : MomentIndex n) : (fun x => kineticFlux i (p.reconstruct x) - J₀ i) = 0 := by
      apply bounded_deriv_eq_self_zero
      · intro x
        have he : kineticMoment i (p.source x) - kineticMoment i (p.reconstruct x) =
            kineticFlux i (p.reconstruct x) - J₀ i := by
          have hx := h x i
          unfold momentOperator at hx
          linarith
        simpa only [he] using (p.hasDerivAt_kineticFlux i x).sub_const (J₀ i)
      · intro x
        exact (abs_sub _ _).trans (add_le_add (p.reconstruct_flux_bound i x) (le_refl |J₀ i|))
    have hJ : ∀ x i, kineticFlux i (p.reconstruct x) = J₀ i :=
      fun x i => sub_eq_zero.mp (congrFun (hflux i) x)
    refine ⟨hJ, ?_⟩
    intro x i
    have hx := h x i
    unfold momentOperator at hx
    rw [hJ] at hx
    linarith
  · rintro ⟨hJ, hM⟩ x i
    simp only [momentOperator, hJ, hM]
    ring

theorem source_mass (x : ℝ) : kineticMoment .mass (p.source x) = p.rho x := by
  rw [kineticMoment_mass]
  exact maxwellian_mass _ _ (p.temp_pos x)

theorem source_momentum (x : ℝ) (i : Fin (n + 1)) :
    kineticMoment (.momentum i) (p.source x) = p.rho x * p.mean x i :=
  maxwellian_first_moment _ _ (p.temp_pos x) i

theorem source_energy (x : ℝ) : kineticMoment .energy (p.source x) =
    p.rho x * (squaredSpeed (p.mean x) + gasDimension n * p.temp x) / 2 := by
  rw [kineticMoment_energy]
  exact congrArg (fun a : ℝ => a / 2) (maxwellian_raw_energy (p.positive_rho x) _ (p.temp_pos x))

theorem momentsMatch_of_collision_moments
    (h : ∀ x i, kineticMoment i (p.reconstruct x) = kineticMoment i (p.source x)) :
    p.MomentsMatch := by
  have hρ (x : ℝ) : density (p.reconstruct x) = p.rho x := by
    have hx := h x .mass
    rw [p.source_mass, kineticMoment_mass] at hx
    exact hx
  have hu (x : ℝ) : meanVelocity (p.reconstruct x) = p.mean x := by
    funext i
    have hi := h x (.momentum i)
    rw [p.source_momentum] at hi
    change (∫ ξ, ξ i * p.reconstruct x ξ ∂velocityMeasure n) = _ at hi
    unfold meanVelocity
    rw [hρ, hi, mul_div_cancel_left₀ _ (p.positive_rho x).ne']
  refine ⟨hρ, hu, ?_⟩
  intro x
  have he := h x .energy
  rw [kineticMoment_energy, p.source_energy] at he
  have henergy : (∫ ξ, squaredSpeed ξ * p.reconstruct x ξ ∂velocityMeasure n) =
      p.rho x * (squaredSpeed (p.mean x) + gasDimension n * p.temp x) := by linarith
  have hp : 0 < density (p.reconstruct x) := by rw [hρ]; exact p.positive_rho x
  rw [temperature_eq_raw_energy (p.reconstruct_finiteWeightedMass x) hp, hρ, hu, henergy]
  have hd : gasDimension n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (gasDimension_ge_one n))
  field_simp [(p.positive_rho x).ne', hd]
  ring

theorem momentsMatch_of_momentOperator_zero (J₀ : MomentIndex n → ℝ)
    (h : ∀ x i, p.momentOperator J₀ x i = 0) : p.MomentsMatch :=
  p.momentsMatch_of_collision_moments ((p.momentOperator_zero_iff J₀).mp h).2

/-- Concrete reconstruction theorem for zeros of the manuscript's operator,
retaining all transverse momentum equations. Existence of a nonconstant zero
is the separate sonic-reduction problem. -/
theorem admissible_of_momentOperator_zero {Ma : ℝ} (hMa : 1 < Ma)
    (J₀ : MomentIndex n → ℝ) (hF : ∀ x i, p.momentOperator J₀ x i = 0)
    (hρminus : Tendsto p.rho atBot (𝓝 1))
    (huminus : Tendsto p.mean atBot (𝓝 (normalMean n (upstreamSpeed n Ma))))
    (hTminus : Tendsto p.temp atBot (𝓝 1))
    (hρplus : Tendsto p.rho atTop
      (𝓝 (1 / downstreamVolume (gasDimension n) (upstreamSpeed n Ma))))
    (huplus : Tendsto p.mean atTop (𝓝 (normalMean n (upstreamSpeed n Ma *
      downstreamVolume (gasDimension n) (upstreamSpeed n Ma)))))
    (hTplus : Tendsto p.temp atTop (𝓝 (fluxTemperature (upstreamSpeed n Ma)
      (downstreamVolume (gasDimension n) (upstreamSpeed n Ma))))) :
    AdmissibleProfile n Ma p.reconstruct :=
  p.reconstruct_admissible hMa (p.momentsMatch_of_momentOperator_zero J₀ hF)
    hρminus huminus hTminus hρplus huplus hTplus

end CompactMaxwellianPath

end BGK

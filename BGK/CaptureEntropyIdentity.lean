module

public import BGK.CaptureEntropy
public import BGK.CaptureRigidity

/-! # The BGK entropy identity and rigidity

Collision-moment consistency cancels the logarithm of the Maxwellian.
Combined with the proved logarithmic domination, this yields the actual
entropy identity, its monotonicity, and rigidity of constant entropy.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology

namespace CompactMaxwellianPath

variable {n : ℕ} (p : CompactMaxwellianPath n)

theorem collision_weight_integrable (x : ℝ) (i : MomentIndex n) :
    Integrable (fun ξ => momentWeight i ξ * (p.source x ξ - p.reconstruct x ξ))
      (velocityMeasure n) := by
  have hh := (p.source_moment_integrable i x).sub (p.reconstruct_moment_integrable i x)
  change Integrable (fun ξ => momentWeight i ξ * p.source x ξ - momentWeight i ξ * p.reconstruct x ξ)
    (velocityMeasure n) at hh
  simpa only [mul_sub] using hh

theorem collision_weight_integral_zero (hm : p.MomentsMatch) (x : ℝ) (i : MomentIndex n) :
    (∫ ξ, momentWeight i ξ * (p.source x ξ - p.reconstruct x ξ) ∂velocityMeasure n) = 0 := by
  simp_rw [mul_sub]
  rw [integral_sub (p.source_moment_integrable i x) (p.reconstruct_moment_integrable i x)]
  exact sub_eq_zero.mpr (p.collision_moments_of_momentsMatch hm x i).symm

theorem collision_naturalPhase (hm : p.MomentsMatch) (x : ℝ) (a : NaturalState n) :
    Integrable (fun ξ => (p.source x ξ - p.reconstruct x ξ) * (1 + naturalPhase a ξ))
        (velocityMeasure n) ∧
      (∫ ξ, (p.source x ξ - p.reconstruct x ξ) * (1 + naturalPhase a ξ) ∂velocityMeasure n) = 0 := by
  let f (i : MomentIndex n) (ξ : Velocity n) := momentWeight i ξ * (p.source x ξ - p.reconstruct x ξ)
  have hi (i : MomentIndex n) : Integrable (f i) (velocityMeasure n) := p.collision_weight_integrable x i
  have hz (i : MomentIndex n) : (∫ ξ, f i ξ ∂velocityMeasure n) = 0 := p.collision_weight_integral_zero hm x i
  have he : (fun ξ => (p.source x ξ - p.reconstruct x ξ) * (1 + naturalPhase a ξ)) =
      fun ξ => (1 + a.1) * f .mass ξ + (∑ i, a.2.1 i * f (.momentum i) ξ) -
        (2 * a.2.2) * f .energy ξ := by
    funext ξ
    dsimp [f, momentWeight, naturalPhase]
    have hsum : (∑ i, a.2.1 i * (ξ i * (p.source x ξ - p.reconstruct x ξ))) =
        (∑ i, a.2.1 i * ξ i) * (p.source x ξ - p.reconstruct x ξ) := by
      simp_rw [← mul_assoc]
      exact (Finset.sum_mul ..).symm
    rw [hsum]
    ring
  rw [he]
  have hiSum := integrable_finsetSum Finset.univ (fun i _ => (hi (.momentum i)).const_mul (a.2.1 i))
  have hiMass := (hi .mass).const_mul (1 + a.1)
  have hiEnergy := (hi .energy).const_mul (2 * a.2.2)
  have hiAdd := hiMass.add hiSum
  change Integrable (fun ξ => (1 + a.1) * f .mass ξ + ∑ i, a.2.1 i * f (.momentum i) ξ)
    (velocityMeasure n) at hiAdd
  refine ⟨hiAdd.sub hiEnergy, ?_⟩
  rw [integral_sub hiAdd hiEnergy, integral_add hiMass hiSum,
    integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ (fun i _ => (hi (.momentum i)).const_mul (a.2.1 i))]
  simp only [integral_const_mul, hz, mul_zero, Finset.sum_const_zero, add_zero, sub_zero]

theorem collision_log_source (hm : p.MomentsMatch) (x : ℝ) :
    Integrable (fun ξ => (p.source x ξ - p.reconstruct x ξ) * (1 + Real.log (p.source x ξ)))
        (velocityMeasure n) ∧
      (∫ ξ, (p.source x ξ - p.reconstruct x ξ) * (1 + Real.log (p.source x ξ)) ∂velocityMeasure n) = 0 := by
  have he (ξ : Velocity n) : Real.log (p.source x ξ) =
      naturalPhase (physicalToNatural (p.rho x) (p.mean x) (p.temp x)) ξ := by
    rw [source, ← naturalMaxwellian_physicalToNatural (p.positive_rho x) (p.temp_pos x),
      naturalMaxwellian, Real.log_exp]
  simp_rw [he]
  exact p.collision_naturalPhase hm x _

namespace EntropyControl

variable {p} (c : p.EntropyControl)
include c

theorem hasDerivAt_entropyFlux (hm : p.MomentsMatch) (x : ℝ) :
    HasDerivAt (fun y => kineticEntropyFlux (p.reconstruct y))
      (-kineticDissipation (p.reconstruct x) (p.source x)) x := by
  have he : (fun ξ => (p.source x ξ - p.reconstruct x ξ) * (1 + Real.log (p.reconstruct x ξ))) =
      fun ξ => (p.source x ξ - p.reconstruct x ξ) * (1 + Real.log (p.source x ξ)) -
        entropyDissipationDensity (p.reconstruct x ξ) (p.source x ξ) := by
    funext ξ
    rw [entropyDissipationDensity, Real.log_div (c.reconstruct_pos x ξ).ne' (p.source_pos x ξ).ne']
    ring
  have h := c.hasDerivAt_entropyFlux_integral x
  rw [he, integral_sub (p.collision_log_source hm x).1 (c.dissipation_integrable x),
    (p.collision_log_source hm x).2, zero_sub] at h
  exact h

theorem entropyFlux_antitone (hm : p.MomentsMatch) :
    Antitone (fun x => kineticEntropyFlux (p.reconstruct x)) :=
  antitone_of_hasDerivAt_nonpos (c.hasDerivAt_entropyFlux hm)
    (fun x => neg_nonpos.mpr (c.dissipation_nonneg x))

theorem reconstruct_constant_of_entropyFlux_constant (hm : p.MomentsMatch)
    (hH : ∀ a b, kineticEntropyFlux (p.reconstruct a) = kineticEntropyFlux (p.reconstruct b)) :
    ∀ a b, p.reconstruct a = p.reconstruct b := by
  apply p.reconstruct_constant_of_equilibrium
  intro x
  apply (c.dissipation_eq_zero_iff x).mp
  have he : (fun y => kineticEntropyFlux (p.reconstruct y)) = fun _ => kineticEntropyFlux (p.reconstruct 0) :=
    funext fun y => hH y 0
  have hh := c.hasDerivAt_entropyFlux hm x
  rw [he] at hh
  have hz := hh.unique (hasDerivAt_const x (kineticEntropyFlux (p.reconstruct 0)))
  exact neg_eq_zero.mp hz

end EntropyControl

theorem IsShockMomentPath.entropy_identity {p : CompactMaxwellianPath n} {Ma : ℝ}
    (hp : p.IsShockMomentPath Ma) (hMa : 1 < Ma) (x : ℝ) :
    HasDerivAt (fun y => kineticEntropyFlux (p.reconstruct y))
        (-kineticDissipation (p.reconstruct x) (p.source x)) x ∧
      0 ≤ kineticDissipation (p.reconstruct x) (p.source x) ∧
      (kineticDissipation (p.reconstruct x) (p.source x) = 0 ↔
        p.reconstruct x =ᵐ[velocityMeasure n] p.source x) := by
  obtain ⟨r, hr, hf⟩ := hp.density_floor hMa
  let c := p.entropyControl hr hf
  exact ⟨c.hasDerivAt_entropyFlux hp.momentsMatch x, c.dissipation_nonneg x,
    c.dissipation_eq_zero_iff x⟩

theorem IsShockMomentPath.entropyFlux_antitone {p : CompactMaxwellianPath n} {Ma : ℝ}
    (hp : p.IsShockMomentPath Ma) (hMa : 1 < Ma) :
    Antitone (fun x => kineticEntropyFlux (p.reconstruct x)) := by
  obtain ⟨r, hr, hf⟩ := hp.density_floor hMa
  exact (p.entropyControl hr hf).entropyFlux_antitone hp.momentsMatch

end CompactMaxwellianPath

theorem kineticEntropyFlux_congr_ae {n : ℕ} {f g : Velocity n → ℝ}
    (h : f =ᵐ[velocityMeasure n] g) : kineticEntropyFlux f = kineticEntropyFlux g :=
  integral_congr_ae (h.mono fun ξ hξ => by simp only [hξ])

theorem kineticDissipation_congr_ae {n : ℕ} {f g M N : Velocity n → ℝ}
    (h : f =ᵐ[velocityMeasure n] g) (hM : M =ᵐ[velocityMeasure n] N) :
    kineticDissipation f M = kineticDissipation g N := by
  apply integral_congr_ae
  filter_upwards [h, hM] with ξ hf hN
  rw [hf, hN]

theorem maxwellianSource_congr_ae {n : ℕ} {f g : ℝ → Velocity n → ℝ}
    (h : ∀ x, f x =ᵐ[velocityMeasure n] g x) (x : ℝ) :
    maxwellianSource f x = maxwellianSource g x := by
  funext ξ
  simp only [maxwellianSource, density_congr_ae (h x), meanVelocity_congr_ae (h x),
    temperature_congr_ae (h x)]

/-- Entropy differentiation and dissipation rigidity for the unchanged
admissible kinetic profile, including arbitrary null-set representatives. -/
theorem AdmissibleProfile.entropy_identity {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ}
    (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma) (x : ℝ) :
    HasDerivAt (fun y => kineticEntropyFlux (f y))
        (-kineticDissipation (f x) (maxwellianSource f x)) x ∧
      0 ≤ kineticDissipation (f x) (maxwellianSource f x) ∧
      (kineticDissipation (f x) (maxwellianSource f x) = 0 ↔
        f x =ᵐ[velocityMeasure n] maxwellianSource f x) := by
  obtain ⟨p, hp, he⟩ := hf.exists_shockMomentPath hMa
  have hsource (y : ℝ) : maxwellianSource f y = p.source y :=
    (maxwellianSource_congr_ae he y).trans (funext (p.maxwellianSource_eq hp.momentsMatch y))
  have hH : (fun y => kineticEntropyFlux (f y)) = fun y => kineticEntropyFlux (p.reconstruct y) :=
    funext fun y => kineticEntropyFlux_congr_ae (he y)
  have hD : kineticDissipation (f x) (maxwellianSource f x) =
      kineticDissipation (p.reconstruct x) (p.source x) := by
    rw [hsource]
    exact kineticDissipation_congr_ae (he x) (Eventually.of_forall fun _ => rfl)
  have hid := hp.entropy_identity hMa x
  refine ⟨?_, by simpa only [hD] using hid.2.1, ?_⟩
  · rw [hH, hD]
    exact hid.1
  · rw [hD, hid.2.2, hsource]
    constructor
    · intro hh
      exact (he x).trans hh
    · intro hh
      exact (he x).symm.trans hh

theorem AdmissibleProfile.entropyFlux_antitone {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ}
    (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma) :
    Antitone (fun x => kineticEntropyFlux (f x)) :=
  antitone_of_hasDerivAt_nonpos (fun x => (hf.entropy_identity hMa x).1)
    (fun x => neg_nonpos.mpr (hf.entropy_identity hMa x).2.1)

theorem AdmissibleProfile.entropy_integrable {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ}
    (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma) (x : ℝ) :
    Integrable (fun ξ => ξ 0 * f x ξ * Real.log (f x ξ)) (velocityMeasure n) ∧
      Integrable (fun ξ => entropyDissipationDensity (f x ξ) (maxwellianSource f x ξ))
        (velocityMeasure n) := by
  obtain ⟨p, hp, he⟩ := hf.exists_shockMomentPath hMa
  obtain ⟨r, hr, hfloor⟩ := hp.density_floor hMa
  let c := p.entropyControl hr hfloor
  have hsource : maxwellianSource f x = p.source x :=
    (maxwellianSource_congr_ae he x).trans (funext (p.maxwellianSource_eq hp.momentsMatch x))
  constructor
  · apply (c.entropyFlux_integrable x).congr
    filter_upwards [he x] with ξ hξ
    rw [hξ]
  · apply (c.dissipation_integrable x).congr
    filter_upwards [he x] with ξ hξ
    rw [hξ, hsource]

theorem AdmissibleProfile.entropyFlux_not_constant {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ}
    (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma) :
    ¬ ∀ a b, kineticEntropyFlux (f a) = kineticEntropyFlux (f b) := by
  intro hH
  obtain ⟨x, hx⟩ := hf.exists_nonequilibrium_section hMa
  apply hx
  apply (hf.entropy_identity hMa x).2.2.mp
  have he : (fun y => kineticEntropyFlux (f y)) = fun _ => kineticEntropyFlux (f 0) :=
    funext fun y => hH y 0
  have hh := (hf.entropy_identity hMa x).1
  rw [he] at hh
  exact neg_eq_zero.mp (hh.unique (hasDerivAt_const x (kineticEntropyFlux (f 0))))

end BGK

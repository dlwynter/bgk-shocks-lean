module

public import BGK.CanonicalProfiles

/-!
# Equivalence of the kinetic and moment shock problems

Existence and exhaustive uniqueness modulo translation are reduced to the
actual nonlinear moment operator, without dropping transverse moment equations.
The equivalence does not assert that the moment problem has a nonconstant zero.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology

def upstreamFlux (n : ℕ) (Ma : ℝ) (i : MomentIndex n) : ℝ :=
  kineticFlux i (upstreamMaxwellian n Ma)

namespace CompactMaxwellianPath

variable {n : ℕ} (p : CompactMaxwellianPath n)

structure ShockEndpoints (Ma : ℝ) : Prop where
  rho_minus : Tendsto p.rho atBot (𝓝 1)
  mean_minus : Tendsto p.mean atBot (𝓝 (normalMean n (upstreamSpeed n Ma)))
  temp_minus : Tendsto p.temp atBot (𝓝 1)
  rho_plus : Tendsto p.rho atTop
    (𝓝 (1 / downstreamVolume (gasDimension n) (upstreamSpeed n Ma)))
  mean_plus : Tendsto p.mean atTop (𝓝 (normalMean n (upstreamSpeed n Ma *
    downstreamVolume (gasDimension n) (upstreamSpeed n Ma))))
  temp_plus : Tendsto p.temp atTop (𝓝 (fluxTemperature (upstreamSpeed n Ma)
    (downstreamVolume (gasDimension n) (upstreamSpeed n Ma))))

def IsShockMomentPath (Ma : ℝ) : Prop :=
  p.ShockEndpoints Ma ∧ ∀ x i, p.momentOperator (upstreamFlux n Ma) x i = 0

theorem IsShockMomentPath.momentsMatch {p : CompactMaxwellianPath n}
    {Ma : ℝ} (hp : p.IsShockMomentPath Ma) : p.MomentsMatch :=
  p.momentsMatch_of_momentOperator_zero _ hp.2

theorem IsShockMomentPath.admissible {p : CompactMaxwellianPath n}
    {Ma : ℝ} (hp : p.IsShockMomentPath Ma) (hMa : 1 < Ma) :
    AdmissibleProfile n Ma p.reconstruct :=
  p.admissible_of_momentOperator_zero hMa _ hp.2 hp.1.rho_minus hp.1.mean_minus hp.1.temp_minus
    hp.1.rho_plus hp.1.mean_plus hp.1.temp_plus

theorem isShockMomentPath_of_match_endpoints {Ma : ℝ}
    (hm : p.MomentsMatch) (he : p.ShockEndpoints Ma) : p.IsShockMomentPath Ma := by
  refine ⟨he, (p.momentOperator_zero_iff _).mpr ⟨?_, ?_⟩⟩
  · intro x i
    exact p.kineticFlux_eq_endstate hm (by norm_num) he.rho_minus he.mean_minus he.temp_minus i x
  · exact p.collision_moments_of_momentsMatch hm

def TranslateEq (q : CompactMaxwellianPath n) (s : ℝ) : Prop :=
  ∀ x, p.rho x = q.rho (x + s) ∧ p.mean x = q.mean (x + s) ∧ p.temp x = q.temp (x + s)

theorem reconstruct_eq_of_translateEq {q : CompactMaxwellianPath n} {s : ℝ}
    (h : p.TranslateEq q s) (x : ℝ) (ξ : Velocity n) :
    p.reconstruct x ξ = q.reconstruct (x + s) ξ := by
  have hs : (fun y => p.source y ξ) = (fun y => q.source (y + s) ξ) := by
    funext y
    unfold source
    rw [(h y).1, (h y).2.1, (h y).2.2]
  unfold reconstruct
  rw [hs]
  exact transportAverage_translate (ξ 0) s x (fun y => q.source y ξ)

theorem translateEq_iff_reconstruct {q : CompactMaxwellianPath n} (hp : p.MomentsMatch)
    (hq : q.MomentsMatch) (s : ℝ) :
    p.TranslateEq q s ↔ ∀ x, p.reconstruct x =ᵐ[velocityMeasure n] q.reconstruct (x + s) := by
  constructor
  · intro h x
    exact Eventually.of_forall (p.reconstruct_eq_of_translateEq h x)
  · intro h x
    refine ⟨?_, ?_, ?_⟩
    · simpa only [hp.density_eq, hq.density_eq] using density_congr_ae (h x)
    · simpa only [hp.mean_eq, hq.mean_eq] using meanVelocity_congr_ae (h x)
    · simpa only [hp.temperature_eq, hq.temperature_eq] using temperature_congr_ae (h x)

end CompactMaxwellianPath

/-- The uniqueness relation appropriate for measurable velocity representatives.
Literal equality at every velocity would not be invariant under null-set changes. -/
def ProfilesTranslateEquivalent {n : ℕ} (f g : ℝ → Velocity n → ℝ) : Prop :=
  ∃ s : ℝ, ∀ x, f x =ᵐ[velocityMeasure n] g (x + s)

/-- The requested small-shock theorem, including exhaustive uniqueness. This
is an unproved target proposition, not an existence theorem or axiom. -/
def WeakShockExistenceUniqueness : Prop :=
  ∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ Ma : ℝ, 1 < Ma → Ma < 1 + δ →
    ∃ f : ℝ → Velocity n → ℝ, AdmissibleProfile n Ma f ∧
      ∀ g : ℝ → Velocity n → ℝ, AdmissibleProfile n Ma g → ProfilesTranslateEquivalent g f

theorem AdmissibleProfile.exists_shockMomentPath
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma) :
    ∃ p : CompactMaxwellianPath n, p.IsShockMomentPath Ma ∧
      ∀ x, f x =ᵐ[velocityMeasure n] p.reconstruct x := by
  obtain ⟨p, hm, hρ, hu, hT, he⟩ := hf.exists_canonical_representation hMa
  have hρlim := hf.density_limits hMa
  have hulim := hf.mean_temperature_limits hMa
  have hep : p.ShockEndpoints Ma := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [hρ] using hρlim.1
    · simpa only [hu] using hulim.1
    · simpa only [hT] using hulim.2.1
    · simpa only [hρ] using hρlim.2
    · simpa only [hu] using hulim.2.2.1
    · simpa only [hT] using hulim.2.2.2
  exact ⟨p, p.isShockMomentPath_of_match_endpoints hm hep, he⟩

theorem exists_admissible_iff_shockMomentPath {n : ℕ} {Ma : ℝ} (hMa : 1 < Ma) :
    (∃ f : ℝ → Velocity n → ℝ, AdmissibleProfile n Ma f) ↔
      ∃ p : CompactMaxwellianPath n, p.IsShockMomentPath Ma := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨p, hp, _⟩ := hf.exists_shockMomentPath hMa
    exact ⟨p, hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨p.reconstruct, hp.admissible hMa⟩

/-- Exhaustive kinetic uniqueness is equivalent to uniqueness of all moment
zeros with the correct endpoints, not just zeros in a contraction ball. -/
theorem exists_unique_admissible_iff_shockMomentPath {n : ℕ} {Ma : ℝ} (hMa : 1 < Ma) :
    (∃ f : ℝ → Velocity n → ℝ, AdmissibleProfile n Ma f ∧
      ∀ g : ℝ → Velocity n → ℝ, AdmissibleProfile n Ma g → ProfilesTranslateEquivalent g f) ↔
    (∃ p : CompactMaxwellianPath n, p.IsShockMomentPath Ma ∧
      ∀ q : CompactMaxwellianPath n, q.IsShockMomentPath Ma → ∃ s : ℝ, q.TranslateEq p s) := by
  constructor
  · rintro ⟨f, hf, huniq⟩
    obtain ⟨p, hp, he⟩ := hf.exists_shockMomentPath hMa
    refine ⟨p, hp, ?_⟩
    intro q hq
    obtain ⟨s, hs⟩ := huniq q.reconstruct (hq.admissible hMa)
    refine ⟨s, (q.translateEq_iff_reconstruct hq.momentsMatch hp.momentsMatch s).mpr ?_⟩
    intro x
    exact (hs x).trans (he (x + s))
  · rintro ⟨p, hp, huniq⟩
    refine ⟨p.reconstruct, hp.admissible hMa, ?_⟩
    intro g hg
    obtain ⟨q, hq, he⟩ := hg.exists_shockMomentPath hMa
    obtain ⟨s, hs⟩ := huniq q hq
    refine ⟨s, ?_⟩
    intro x
    exact (he x).trans ((q.translateEq_iff_reconstruct hq.momentsMatch hp.momentsMatch s).mp hs x)

end BGK

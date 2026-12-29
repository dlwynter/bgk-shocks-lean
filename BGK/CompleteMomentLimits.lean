module

public import BGK.EquilibriumFluxFibre
public import BGK.FiniteMachCanonicalRange

/-! # Complete BGK moment solutions and closure of their physical limits

Complete solutions have the actual moment equation at every spatial point;
endpoint limits are deliberately not part of this intermediate definition.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

theorem continuous_upstreamEntropyFlux (n : ℕ) :
    Continuous (fun Ma => kineticEntropyFlux (upstreamMaxwellian n Ma)) := by
  have he (Ma : ℝ) : kineticEntropyFlux (upstreamMaxwellian n Ma) =
      upstreamSpeed n Ma * (-gasDimension n / 2 * Real.log (2 * Real.pi) - gasDimension n / 2) := by
    rw [upstreamMaxwellian, kineticEntropyFlux_maxwellian (by norm_num) (by norm_num)]
    simp only [normalMean, ite_true, one_mul, mul_one, Real.log_one, zero_sub]
    ring
  simp_rw [he]
  unfold upstreamSpeed
  fun_prop

theorem continuousAt_downstreamEntropyFlux {n : ℕ} {Ma : ℝ} (hMa : 1 < Ma) :
    ContinuousAt (fun q => kineticEntropyFlux (downstreamMaxwellian n q)) Ma := by
  apply ((continuous_upstreamEntropyFlux n).continuousAt.sub
    (continuousAt_shockEntropyBudget (n := n) hMa)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hMa] with q hq
  have hh := endstate_entropy_difference (n := n) hq
  change kineticEntropyFlux (downstreamMaxwellian n q) =
    kineticEntropyFlux (upstreamMaxwellian n q) - shockEntropyBudget n q
  linarith

namespace CompactMaxwellianPath
variable {n : ℕ}

def IsCompleteMomentPath (p : CompactMaxwellianPath n) (Ma : ℝ) : Prop :=
  ∀ x i, p.momentOperator (upstreamFlux n Ma) x i = 0

def ShockEntropyBounds (p : CompactMaxwellianPath n) (Ma : ℝ) : Prop :=
  ∀ x, kineticEntropyFlux (downstreamMaxwellian n Ma) ≤ kineticEntropyFlux (p.reconstruct x) ∧
    kineticEntropyFlux (p.reconstruct x) ≤ kineticEntropyFlux (upstreamMaxwellian n Ma)

theorem IsShockMomentPath.isComplete {p : CompactMaxwellianPath n} {Ma : ℝ}
    (hp : p.IsShockMomentPath Ma) : p.IsCompleteMomentPath Ma := hp.2

theorem IsCompleteMomentPath.momentsMatch {p : CompactMaxwellianPath n} {Ma : ℝ}
    (hp : p.IsCompleteMomentPath Ma) : p.MomentsMatch :=
  p.momentsMatch_of_momentOperator_zero _ hp

theorem IsCompleteMomentPath.flux {p : CompactMaxwellianPath n} {Ma : ℝ}
    (hp : p.IsCompleteMomentPath Ma) (x : ℝ) (i : MomentIndex n) :
    kineticFlux i (p.reconstruct x) = upstreamFlux n Ma i :=
  ((p.momentOperator_zero_iff _).mp hp).1 x i

theorem IsCompleteMomentPath.translated {p : CompactMaxwellianPath n} {Ma : ℝ}
    (hp : p.IsCompleteMomentPath Ma) (s : ℝ) : (p.translated s).IsCompleteMomentPath Ma := by
  intro x i
  rw [p.translated_momentOperator]
  exact hp (x + s) i

theorem IsShockMomentPath.shockEntropyBounds {p : CompactMaxwellianPath n} {Ma : ℝ}
    (hp : p.IsShockMomentPath Ma) (hMa : 1 < Ma) : p.ShockEntropyBounds Ma := by
  have ha := hp.entropyFlux_antitone hMa
  have hl := hp.entropyFlux_limits hMa
  exact fun x => ⟨ha.le_of_tendsto hl.2 x, ha.ge_of_tendsto hl.1 x⟩

theorem ShockEntropyBounds.translated {p : CompactMaxwellianPath n} {Ma : ℝ}
    (hp : p.ShockEntropyBounds Ma) (s : ℝ) : (p.translated s).ShockEntropyBounds Ma := by
  intro x
  simpa only [p.translated_reconstruct] using hp (x + s)

theorem isComplete_of_state_tendsto (p : CompactMaxwellianPath n)
    (q : ℕ → CompactMaxwellianPath n) (Ma : ℕ → ℝ) {Ma₀ : ℝ}
    (hq : ∀ k, (q k).IsCompleteMomentPath (Ma k)) (hMa : Tendsto Ma atTop (𝓝 Ma₀))
    (he : ∀ k, (q k).envelope = p.envelope)
    (hρ : ∀ x, Tendsto (fun k => (q k).rho x) atTop (𝓝 (p.rho x)))
    (hu : ∀ x, Tendsto (fun k => (q k).mean x) atTop (𝓝 (p.mean x)))
    (hT : ∀ x, Tendsto (fun k => (q k).temp x) atTop (𝓝 (p.temp x))) :
    p.IsCompleteMomentPath Ma₀ := by
  have hm := p.momentsMatch_of_state_tendsto q (fun k => (hq k).momentsMatch) he hρ hu hT
  apply (p.momentOperator_zero_iff _).mpr
  refine ⟨?_, p.collision_moments_of_momentsMatch hm⟩
  intro x i
  have hl := p.kineticFlux_tendsto_of_state_tendsto q he hρ hu hT x i
  simp only [(hq _).flux] at hl
  exact tendsto_nhds_unique hl ((continuous_upstreamFlux n i).tendsto Ma₀ |>.comp hMa)

theorem shockEntropyBounds_of_state_tendsto (p : CompactMaxwellianPath n)
    (q : ℕ → CompactMaxwellianPath n) (Ma : ℕ → ℝ) {Ma₀ : ℝ}
    (hq : ∀ k, (q k).ShockEntropyBounds (Ma k)) (hMa₀ : 1 < Ma₀)
    (hMa : Tendsto Ma atTop (𝓝 Ma₀))
    {r : ℝ} (hr : 0 < r) (hpf : ∀ x, r ≤ p.rho x) (hf : ∀ k x, r ≤ (q k).rho x)
    (hρ : ∀ k, (q k).densityCeiling = p.densityCeiling)
    (hu : ∀ k, (q k).speedSquaredCeiling = p.speedSquaredCeiling)
    (hl : ∀ k, (q k).temperatureFloor = p.temperatureFloor)
    (ht : ∀ k, (q k).temperatureCeiling = p.temperatureCeiling)
    (hρlim : ∀ x, Tendsto (fun k => (q k).rho x) atTop (𝓝 (p.rho x)))
    (hulim : ∀ x, Tendsto (fun k => (q k).mean x) atTop (𝓝 (p.mean x)))
    (hTlim : ∀ x, Tendsto (fun k => (q k).temp x) atTop (𝓝 (p.temp x))) :
    p.ShockEntropyBounds Ma₀ := by
  intro x
  have hH := p.entropyFlux_tendsto_of_state_tendsto q hr hpf hf hρ hu hl ht hρlim hulim hTlim x
  exact ⟨le_of_tendsto_of_tendsto'
    ((continuousAt_downstreamEntropyFlux hMa₀).tendsto.comp hMa) hH (fun k => (hq k x).1),
    le_of_tendsto_of_tendsto' hH ((continuous_upstreamEntropyFlux n).tendsto Ma₀ |>.comp hMa)
      (fun k => (hq k x).2)⟩

/-- A common-range sequence of actual complete solutions has a subsequence
whose limit still solves the BGK equation with the limiting fluxes. -/
theorem exists_complete_physical_subsequence (q : ℕ → CompactMaxwellianPath n)
    (Ma : ℕ → ℝ) {Ma₀ : ℝ} (hq : ∀ k, (q k).IsCompleteMomentPath (Ma k))
    (hMa : Tendsto Ma atTop (𝓝 Ma₀)) {r : ℝ} (hr : 0 < r) (hf : ∀ k x, r ≤ (q k).rho x)
    (hρ : ∀ k, (q k).densityCeiling = (q 0).densityCeiling)
    (hu : ∀ k, (q k).speedSquaredCeiling = (q 0).speedSquaredCeiling)
    (hl : ∀ k, (q k).temperatureFloor = (q 0).temperatureFloor)
    (ht : ∀ k, (q k).temperatureCeiling = (q 0).temperatureCeiling) :
    ∃ p : CompactMaxwellianPath n, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      p.densityCeiling = (q 0).densityCeiling ∧ p.speedSquaredCeiling = (q 0).speedSquaredCeiling ∧
      p.temperatureFloor = (q 0).temperatureFloor ∧ p.temperatureCeiling = (q 0).temperatureCeiling ∧
      (∀ x, r ≤ p.rho x) ∧ p.IsCompleteMomentPath Ma₀ ∧
      (∀ x, Tendsto (fun k => (q (φ k)).rho x) atTop (𝓝 (p.rho x))) ∧
      (∀ x, Tendsto (fun k => (q (φ k)).mean x) atTop (𝓝 (p.mean x))) ∧
      (∀ x, Tendsto (fun k => (q (φ k)).temp x) atTop (𝓝 (p.temp x))) := by
  obtain ⟨p, φ, hφ, hpρ, hpu, hpl, hpt, hpf, hρlim, hulim, hTlim⟩ :=
    (q 0).exists_physical_subsequence q (fun k => (hq k).momentsMatch) hr hf hρ hu hl ht
  have he (k : ℕ) := (q (φ k)).envelope_eq_of_bounds p ((hρ _).trans hpρ.symm)
    ((hu _).trans hpu.symm) ((hl _).trans hpl.symm) ((ht _).trans hpt.symm)
  exact ⟨p, φ, hφ, hpρ, hpu, hpl, hpt, hpf,
    p.isComplete_of_state_tendsto (fun k => q (φ k)) (fun k => Ma (φ k)) (fun k => hq (φ k))
      (hMa.comp hφ.tendsto_atTop) he hρlim hulim hTlim, hρlim, hulim, hTlim⟩

end CompactMaxwellianPath
end BGK

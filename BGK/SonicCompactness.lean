module

public import BGK.SonicEquilibriumClassification

/-! # Identification of every compact sonic limit with the upstream state -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

def sonicUpstreamPhysicalState (n : ℕ) : NaturalState n :=
  (1, (normalMean n (upstreamSpeed n 1), 1))

namespace CompactMaxwellianPath
variable {n : ℕ}

def physicalState (p : CompactMaxwellianPath n) (x : ℝ) : NaturalState n :=
  (p.rho x, (p.mean x, p.temp x))

theorem state_eq_sonic_of_limit (p : CompactMaxwellianPath n)
    (q : ℕ → CompactMaxwellianPath n) (Ma : ℕ → ℝ)
    (hq : ∀ k, (q k).IsShockMomentPath (Ma k)) (hMa : ∀ k, 1 < Ma k)
    (hsonic : Tendsto Ma atTop (𝓝 1))
    {r : ℝ} (hr : 0 < r) (hpf : ∀ x, r ≤ p.rho x) (hf : ∀ k x, r ≤ (q k).rho x)
    (hρ : ∀ k, (q k).densityCeiling = p.densityCeiling)
    (hu : ∀ k, (q k).speedSquaredCeiling = p.speedSquaredCeiling)
    (hl : ∀ k, (q k).temperatureFloor = p.temperatureFloor)
    (ht : ∀ k, (q k).temperatureCeiling = p.temperatureCeiling)
    (hρlim : ∀ x, Tendsto (fun k => (q k).rho x) atTop (𝓝 (p.rho x)))
    (hulim : ∀ x, Tendsto (fun k => (q k).mean x) atTop (𝓝 (p.mean x)))
    (hTlim : ∀ x, Tendsto (fun k => (q k).temp x) atTop (𝓝 (p.temp x))) :
    ∀ x, p.physicalState x = sonicUpstreamPhysicalState n := by
  obtain ⟨_, heq, _⟩ := p.equilibrium_of_sonic_state_limit q Ma hq hMa hsonic
    hr hpf hf hρ hu hl ht hρlim hulim hTlim
  have he (k : ℕ) := (q k).envelope_eq_of_bounds p (hρ k) (hu k) (hl k) (ht k)
  have hflux (x : ℝ) (i : MomentIndex n) : kineticFlux i (p.source x) = upstreamFlux n 1 i := by
    have hfl := p.kineticFlux_tendsto_of_state_tendsto q he hρlim hulim hTlim x i
    have hqe (k : ℕ) : kineticFlux i ((q k).reconstruct x) = upstreamFlux n (Ma k) i :=
      (((q k).momentOperator_zero_iff _).mp (hq k).2).1 x i
    simp only [hqe] at hfl
    rw [kineticFlux_congr_ae (heq x)] at hfl
    exact tendsto_nhds_unique hfl ((continuous_upstreamFlux n i).tendsto 1 |>.comp hsonic)
  intro x
  obtain ⟨h1, h2, h3⟩ := maxwellian_sonic_flux_unique (p.positive_rho x) (p.temp_pos x)
    (p.mean x) (hflux x)
  simp only [physicalState, sonicUpstreamPhysicalState, h1, h2, h3]

/-- The compactness, physical recovery, BGK closure, entropy argument and
Euler classification are all included. No limit-equation assumption is needed. -/
theorem exists_sonic_physical_subsequence (q : ℕ → CompactMaxwellianPath n) (Ma : ℕ → ℝ)
    (hq : ∀ k, (q k).IsShockMomentPath (Ma k)) (hMa : ∀ k, 1 < Ma k)
    (hsonic : Tendsto Ma atTop (𝓝 1))
    {r : ℝ} (hr : 0 < r) (hf : ∀ k x, r ≤ (q k).rho x)
    (hρ : ∀ k, (q k).densityCeiling = (q 0).densityCeiling)
    (hu : ∀ k, (q k).speedSquaredCeiling = (q 0).speedSquaredCeiling)
    (hl : ∀ k, (q k).temperatureFloor = (q 0).temperatureFloor)
    (ht : ∀ k, (q k).temperatureCeiling = (q 0).temperatureCeiling) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ x,
      Tendsto (fun k => (q (φ k)).physicalState x) atTop (𝓝 (sonicUpstreamPhysicalState n)) := by
  obtain ⟨p, φ, hφ, hpρ, hpu, hpl, hpt, hpf, hρlim, hulim, hTlim⟩ :=
    (q 0).exists_physical_subsequence q (fun k => (hq k).momentsMatch) hr hf hρ hu hl ht
  have heq := p.state_eq_sonic_of_limit (fun k => q (φ k)) (fun k => Ma (φ k))
    (fun k => hq (φ k)) (fun k => hMa (φ k)) (hsonic.comp hφ.tendsto_atTop)
    hr hpf (fun k => hf (φ k)) (fun k => (hρ (φ k)).trans hpρ.symm)
    (fun k => (hu (φ k)).trans hpu.symm) (fun k => (hl (φ k)).trans hpl.symm)
    (fun k => (ht (φ k)).trans hpt.symm) hρlim hulim hTlim
  refine ⟨φ, hφ, fun x => ?_⟩
  rw [← heq x]
  exact (hρlim x).prodMk_nhds ((hulim x).prodMk_nhds (hTlim x))

end CompactMaxwellianPath
end BGK

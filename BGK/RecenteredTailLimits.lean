module

public import BGK.PhysicalLocalUniform
public import BGK.TailEntropySqueeze

/-! # Recentered BGK limits at either spatial tail

All entropy convergence is obtained from the common Gaussian logarithmic
majorant. The scalar squeeze then forces the appropriate constant Maxwellian.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology
namespace CompactMaxwellianPath
variable {n : ℕ}

theorem recentered_subsequence_endstate (p : CompactMaxwellianPath n)
    (q : ℕ → CompactMaxwellianPath n) (Ma : ℕ → ℝ) {m : ℝ}
    (hp : p.IsShockMomentPath m) (hm : 1 < m)
    (hq : ∀ k, (q k).IsShockMomentPath (Ma k)) (hMa : ∀ k, 1 < Ma k)
    (hM : Tendsto Ma atTop (𝓝 m))
    {r : ℝ} (hr : 0 < r) (hpf : ∀ x, r ≤ p.rho x) (hf : ∀ k x, r ≤ (q k).rho x)
    (hρ : ∀ k, (q k).densityCeiling = p.densityCeiling)
    (hu : ∀ k, (q k).speedSquaredCeiling = p.speedSquaredCeiling)
    (hl : ∀ k, (q k).temperatureFloor = p.temperatureFloor)
    (ht : ∀ k, (q k).temperatureCeiling = p.temperatureCeiling)
    (hρlim : ∀ x, Tendsto (fun k => (q k).rho x) atTop (𝓝 (p.rho x)))
    (hulim : ∀ x, Tendsto (fun k => (q k).mean x) atTop (𝓝 (p.mean x)))
    (hTlim : ∀ x, Tendsto (fun k => (q k).temp x) atTop (𝓝 (p.temp x)))
    (right : Bool) (s : ℕ → ℝ) (hs : Tendsto s atTop (if right then atTop else atBot)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => (q (φ k)).physicalState (s (φ k))) atTop
        (𝓝 (if right then downstreamPhysicalState n m else upstreamPhysicalState n m)) := by
  let z : ℕ → CompactMaxwellianPath n := fun k => (q k).translated (s k)
  obtain ⟨a, φ, hφ, haρ, hau, hal, hat, haf, hac, hρshift, hushift, hTshift⟩ :=
    exists_complete_physical_subsequence z Ma (fun k => (hq k).isComplete.translated (s k)) hM hr
      (fun k x => hf k (x + s k)) (fun k => (hρ k).trans (hρ 0).symm)
      (fun k => (hu k).trans (hu 0).symm) (fun k => (hl k).trans (hl 0).symm)
      (fun k => (ht k).trans (ht 0).symm)
  have hF (x : ℝ) : Tendsto (fun k => kineticEntropyFlux ((q (φ k)).reconstruct x)) atTop
      (𝓝 (kineticEntropyFlux (p.reconstruct x))) :=
    (p.entropyFlux_tendsto_of_state_tendsto q hr hpf hf hρ hu hl ht hρlim hulim hTlim x).comp hφ.tendsto_atTop
  have hE (x : ℝ) : Tendsto (fun k => kineticEntropyFlux ((q (φ k)).reconstruct (x + s (φ k)))) atTop
      (𝓝 (kineticEntropyFlux (a.reconstruct x))) := by
    have hh := a.entropyFlux_tendsto_of_state_tendsto (fun k => z (φ k)) hr haf
      (fun k x => hf (φ k) (x + s (φ k)))
      (fun k => ((hρ (φ k)).trans (hρ 0).symm).trans haρ.symm)
      (fun k => ((hu (φ k)).trans (hu 0).symm).trans hau.symm)
      (fun k => ((hl (φ k)).trans (hl 0).symm).trans hal.symm)
      (fun k => ((ht (φ k)).trans (ht 0).symm).trans hat.symm) hρshift hushift hTshift x
    simpa only [z, translated_reconstruct] using hh
  have hH : ∀ x, kineticEntropyFlux (a.reconstruct x) =
      if right then kineticEntropyFlux (downstreamMaxwellian n m) else kineticEntropyFlux (upstreamMaxwellian n m) := by
    cases right with
    | false =>
      exact entropy_squeeze_atBot (fun k => (hq (φ k)).entropyFlux_antitone (hMa _))
        (fun k x => ((hq _).shockEntropyBounds (hMa _) x).2) hF hE
        (hp.entropyFlux_limits hm).1
        ((continuous_upstreamEntropyFlux n).tendsto m |>.comp (hM.comp hφ.tendsto_atTop))
        (hs.comp hφ.tendsto_atTop)
    | true =>
      exact entropy_squeeze_atTop (fun k => (hq (φ k)).entropyFlux_antitone (hMa _))
        (fun k x => ((hq _).shockEntropyBounds (hMa _) x).1) hF hE
        (hp.entropyFlux_limits hm).2
        ((continuousAt_downstreamEntropyFlux hm).tendsto.comp (hM.comp hφ.tendsto_atTop))
        (hs.comp hφ.tendsto_atTop)
  have hstate : a.physicalState 0 =
      if right then downstreamPhysicalState n m else upstreamPhysicalState n m := by
    cases right with
    | false => exact hp.select_upstream_equilibrium hm hac hr haf hH 0
    | true => exact hp.select_downstream_equilibrium hm hac hr haf hH 0
  refine ⟨φ, hφ, ?_⟩
  rw [← hstate]
  have hh := (hρshift 0).prodMk_nhds ((hushift 0).prodMk_nhds (hTshift 0))
  change Tendsto (fun k => ((q (φ k)).rho (0 + s (φ k)),
    ((q (φ k)).mean (0 + s (φ k)), (q (φ k)).temp (0 + s (φ k))))) atTop
    (𝓝 (a.physicalState 0)) at hh
  simpa only [zero_add, physicalState] using hh

end CompactMaxwellianPath
end BGK

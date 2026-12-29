module

public import BGK.CompleteMomentLimits

/-! # Entropy classification of complete phased BGK limits -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology
namespace CompactMaxwellianPath
variable {n : ℕ} {p : CompactMaxwellianPath n} {Ma : ℝ}

theorem IsCompleteMomentPath.fibre_of_equilibrium
    (hp : p.IsCompleteMomentPath Ma) (hMa : 1 < Ma) (x : ℝ)
    (he : p.reconstruct x =ᵐ[velocityMeasure n] p.source x) :
    p.physicalState x = upstreamPhysicalState n Ma ∨
      p.physicalState x = downstreamPhysicalState n Ma := by
  apply maxwellian_flux_fibre hMa (p.positive_rho x) (p.temp_pos x)
  intro i
  exact (kineticFlux_congr_ae he i).symm.trans (hp.flux x i)

theorem IsCompleteMomentPath.entropy_not_constant_of_phase
    (hp : p.IsCompleteMomentPath Ma) (hMa : 1 < Ma)
    {r : ℝ} (hr : 0 < r) (hf : ∀ x, r ≤ p.rho x)
    (hphase : 1 / p.rho 0 = sonicVolume (gasDimension n) (upstreamSpeed n Ma)) :
    ¬ ∀ x y, kineticEntropyFlux (p.reconstruct x) = kineticEntropyFlux (p.reconstruct y) := by
  intro hc
  have he := (p.entropyControl hr hf).equilibrium_of_entropyFlux_constant hp.momentsMatch hc 0
  have hlt := downstream_volume_lt_one (gasDimension_ge_one n)
    (upstream_supersonic n hMa).1 (upstream_supersonic n hMa).2
  rcases hp.fibre_of_equilibrium hMa 0 he with hu | hd
  · have hρ : p.rho 0 = 1 := congrArg Prod.fst hu
    rw [hρ] at hphase
    unfold sonicVolume at hphase
    norm_num at hphase
    linarith
  · have hρ : p.rho 0 = 1 / downstreamVolume (gasDimension n) (upstreamSpeed n Ma) := congrArg Prod.fst hd
    rw [hρ, one_div_one_div] at hphase
    unfold sonicVolume at hphase
    linarith

theorem IsCompleteMomentPath.entropy_limits
    (hp : p.IsCompleteMomentPath Ma) (hb : p.ShockEntropyBounds Ma)
    {r : ℝ} (hr : 0 < r) (hf : ∀ x, r ≤ p.rho x) :
    ∃ L R : ℝ,
      Tendsto (fun x => kineticEntropyFlux (p.reconstruct x)) atBot (𝓝 L) ∧
      Tendsto (fun x => kineticEntropyFlux (p.reconstruct x)) atTop (𝓝 R) := by
  have ha := (p.entropyControl hr hf).entropyFlux_antitone hp.momentsMatch
  refine ⟨_, _, tendsto_atBot_ciSup ha ?_, tendsto_atTop_ciInf ha ?_⟩
  · exact ⟨kineticEntropyFlux (upstreamMaxwellian n Ma), by rintro _ ⟨x, rfl⟩; exact (hb x).2⟩
  · exact ⟨kineticEntropyFlux (downstreamMaxwellian n Ma), by rintro _ ⟨x, rfl⟩; exact (hb x).1⟩

/-- A limit of translated complete solutions whose entropy becomes spatially
constant is one of the two actual Maxwellians. The equilibrium and its flux
classification are conclusions of the BGK entropy identity. -/
theorem IsCompleteMomentPath.translated_subsequence_fibre
    (hp : p.IsCompleteMomentPath Ma) (hMa : 1 < Ma)
    {r : ℝ} (hr : 0 < r) (hf : ∀ x, r ≤ p.rho x)
    (s : ℕ → ℝ) {L : ℝ}
    (hH : ∀ x, Tendsto (fun k => kineticEntropyFlux (p.reconstruct (x + s k))) atTop (𝓝 L)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((Tendsto (fun k => p.physicalState (s (φ k))) atTop (𝓝 (upstreamPhysicalState n Ma)) ∧
        L = kineticEntropyFlux (upstreamMaxwellian n Ma)) ∨
       (Tendsto (fun k => p.physicalState (s (φ k))) atTop (𝓝 (downstreamPhysicalState n Ma)) ∧
        L = kineticEntropyFlux (downstreamMaxwellian n Ma))) := by
  let q : ℕ → CompactMaxwellianPath n := fun k => p.translated (s k)
  obtain ⟨a, φ, hφ, haρ, hau, hal, hat, haf, hac, hρlim, hulim, hTlim⟩ :=
    exists_complete_physical_subsequence q (fun _ => Ma) (fun k => hp.translated (s k)) tendsto_const_nhds
      hr (fun k x => hf (x + s k)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hAlim (x : ℝ) : Tendsto (fun k => kineticEntropyFlux ((q (φ k)).reconstruct x))
      atTop (𝓝 (kineticEntropyFlux (a.reconstruct x))) :=
    a.entropyFlux_tendsto_of_state_tendsto (fun k => q (φ k)) hr haf
      (fun k x => hf (x + s (φ k))) (fun _ => haρ.symm) (fun _ => hau.symm)
      (fun _ => hal.symm) (fun _ => hat.symm) hρlim hulim hTlim x
  have hAL (x : ℝ) : kineticEntropyFlux (a.reconstruct x) = L := by
    have hh := (hH x).comp hφ.tendsto_atTop
    have hh' := hAlim x
    simp only [q, translated_reconstruct] at hh'
    exact tendsto_nhds_unique hh' hh
  have he := (a.entropyControl hr haf).equilibrium_of_entropyFlux_constant hac.momentsMatch
    (fun x y => (hAL x).trans (hAL y).symm) 0
  have hstate : Tendsto (fun k => p.physicalState (s (φ k))) atTop (𝓝 (a.physicalState 0)) := by
    have hstate' := (hρlim 0).prodMk_nhds ((hulim 0).prodMk_nhds (hTlim 0))
    change Tendsto (fun k => (p.rho (0 + s (φ k)), (p.mean (0 + s (φ k)), p.temp (0 + s (φ k)))))
      atTop (𝓝 (a.physicalState 0)) at hstate'
    simpa only [physicalState, zero_add] using hstate'
  have hsource : kineticEntropyFlux (a.source 0) = L := (kineticEntropyFlux_congr_ae he).symm.trans (hAL 0)
  refine ⟨φ, hφ, ?_⟩
  rcases hac.fibre_of_equilibrium hMa 0 he with hu | hd
  · left
    refine ⟨by simpa only [hu] using hstate, ?_⟩
    have hs : a.source 0 = upstreamMaxwellian n Ma :=
      congrArg (fun b : NaturalState n => maxwellian b.1 b.2.1 b.2.2) hu
    rw [hs] at hsource
    exact hsource.symm
  · right
    refine ⟨by simpa only [hd] using hstate, ?_⟩
    have hs : a.source 0 = downstreamMaxwellian n Ma :=
      congrArg (fun b : NaturalState n => maxwellian b.1 b.2.1 b.2.2) hd
    rw [hs] at hsource
    exact hsource.symm

/-- Every nonconstant complete limit with the inherited endstate entropy
bounds has precisely the prescribed physical limits at both spatial ends. -/
theorem IsCompleteMomentPath.physical_limits_of_nonconstant
    (hp : p.IsCompleteMomentPath Ma) (hMa : 1 < Ma) (hb : p.ShockEntropyBounds Ma)
    {r : ℝ} (hr : 0 < r) (hf : ∀ x, r ≤ p.rho x)
    (hn : ¬ ∀ x y, kineticEntropyFlux (p.reconstruct x) = kineticEntropyFlux (p.reconstruct y)) :
    Tendsto p.physicalState atBot (𝓝 (upstreamPhysicalState n Ma)) ∧
      Tendsto p.physicalState atTop (𝓝 (downstreamPhysicalState n Ma)) := by
  obtain ⟨L, R, hL, hR⟩ := hp.entropy_limits hb hr hf
  have ha := (p.entropyControl hr hf).entropyFlux_antitone hp.momentsMatch
  constructor
  · apply tendsto_of_subseq_tendsto
    intro s hs
    have hH (x : ℝ) := hL.comp (tendsto_atBot_add_const_left atTop x hs)
    obtain ⟨φ, _, hφ⟩ := hp.translated_subsequence_fibre hMa hr hf s hH
    rcases hφ with hu | hd
    · exact ⟨φ, hu.1⟩
    · exfalso
      apply hn
      have he (x : ℝ) : kineticEntropyFlux (p.reconstruct x) =
          kineticEntropyFlux (downstreamMaxwellian n Ma) := by
        have hx := ha.ge_of_tendsto hL x
        rw [hd.2] at hx
        exact le_antisymm hx (hb x).1
      exact fun x y => (he x).trans (he y).symm
  · apply tendsto_of_subseq_tendsto
    intro s hs
    have hH (x : ℝ) := hR.comp (tendsto_atTop_add_const_left atTop x hs)
    obtain ⟨φ, _, hφ⟩ := hp.translated_subsequence_fibre hMa hr hf s hH
    rcases hφ with hu | hd
    · exfalso
      apply hn
      have he (x : ℝ) : kineticEntropyFlux (p.reconstruct x) =
          kineticEntropyFlux (upstreamMaxwellian n Ma) := by
        have hx := ha.le_of_tendsto hR x
        rw [hu.2] at hx
        exact le_antisymm (hb x).2 hx
      exact fun x y => (he x).trans (he y).symm
    · exact ⟨φ, hd.1⟩

/-- The sonic-volume phase excludes both constant equilibria, so a complete
limit of phased shocks is again a shock, with all original endpoints. -/
theorem IsCompleteMomentPath.isShock_of_phase
    (hp : p.IsCompleteMomentPath Ma) (hMa : 1 < Ma) (hb : p.ShockEntropyBounds Ma)
    {r : ℝ} (hr : 0 < r) (hf : ∀ x, r ≤ p.rho x)
    (hphase : 1 / p.rho 0 = sonicVolume (gasDimension n) (upstreamSpeed n Ma)) :
    p.IsShockMomentPath Ma := by
  have hh := hp.physical_limits_of_nonconstant hMa hb hr hf
    (hp.entropy_not_constant_of_phase hMa hr hf hphase)
  exact ⟨⟨hh.1.fst_nhds, hh.1.snd_nhds.fst_nhds, hh.1.snd_nhds.snd_nhds,
    hh.2.fst_nhds, hh.2.snd_nhds.fst_nhds, hh.2.snd_nhds.snd_nhds⟩, hp⟩

end CompactMaxwellianPath
end BGK

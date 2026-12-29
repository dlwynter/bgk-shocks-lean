module

public import BGK.RecenteredTailLimits
public import Mathlib.Topology.Instances.EReal.Lemmas

/-! # Global uniform convergence from physical compactness and tail entropy -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

theorem real_subsequence_trichotomy (s : ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ x : ℝ, Tendsto (fun k => s (φ k)) atTop (𝓝 x)) ∨
        Tendsto (fun k => s (φ k)) atTop atTop ∨ Tendsto (fun k => s (φ k)) atTop atBot) := by
  obtain ⟨a, _, φ, hφ, ha⟩ := (isCompact_univ : IsCompact (univ : Set EReal)).tendsto_subseq
    (fun k => mem_univ (s k : EReal))
  refine ⟨φ, hφ, ?_⟩
  by_cases hb : a = ⊥
  · subst a
    exact Or.inr (Or.inr (EReal.tendsto_coe_nhds_bot_iff.mp ha))
  by_cases ht : a = ⊤
  · subst a
    exact Or.inr (Or.inl (EReal.tendsto_coe_nhds_top_iff.mp ha))
  left
  refine ⟨a.toReal, ?_⟩
  have he := EReal.coe_toReal ht hb
  rw [← he] at ha
  exact EReal.tendsto_coe.mp ha

theorem tendstoUniformly_of_subsequence_dist {E : Type*} [PseudoMetricSpace E]
    (F : ℕ → ℝ → E) (g : ℝ → E)
    (h : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∀ s : ℕ → ℝ,
      ∃ ms : ℕ → ℕ, Tendsto (fun k => dist (g (s (ms k))) (F (ns (ms k)) (s (ms k)))) atTop (𝓝 0)) :
    TendstoUniformly F g atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  by_contra hh
  have hfreq : ∃ᶠ k in atTop, ∃ x, ε ≤ dist (g x) (F k x) := by
    simpa only [Filter.Frequently, not_exists, not_le] using hh
  obtain ⟨ns, hns, hbad⟩ := exists_seq_forall_of_frequently hfreq
  choose s hs using hbad
  obtain ⟨ms, hms⟩ := h ns hns s
  have he := ge_of_tendsto' hms (fun k => hs (ms k))
  linarith

namespace CompactMaxwellianPath
variable {n : ℕ}

theorem continuous_physicalState (p : CompactMaxwellianPath n) : Continuous p.physicalState :=
  p.continuous_rho.prodMk (p.continuous_mean.prodMk p.continuous_temp)

theorem IsShockMomentPath.physicalState_limits {p : CompactMaxwellianPath n} {Ma : ℝ}
    (hp : p.IsShockMomentPath Ma) :
    Tendsto p.physicalState atBot (𝓝 (upstreamPhysicalState n Ma)) ∧
      Tendsto p.physicalState atTop (𝓝 (downstreamPhysicalState n Ma)) :=
  ⟨hp.1.rho_minus.prodMk_nhds (hp.1.mean_minus.prodMk_nhds hp.1.temp_minus),
    hp.1.rho_plus.prodMk_nhds (hp.1.mean_plus.prodMk_nhds hp.1.temp_plus)⟩

/-- The actual entropy argument upgrades common-range pointwise shock
convergence to global uniform convergence; no uniform tails are assumed. -/
theorem tendstoUniformly_physicalState (p : CompactMaxwellianPath n)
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
    (hTlim : ∀ x, Tendsto (fun k => (q k).temp x) atTop (𝓝 (p.temp x))) :
    TendstoUniformly (fun k => (q k).physicalState) p.physicalState atTop := by
  apply tendstoUniformly_of_subsequence_dist
  intro ns hns s
  obtain ⟨ψ, hψ, hsp⟩ := real_subsequence_trichotomy s
  have hN := hns.comp hψ.tendsto_atTop
  have htail (right : Bool)
      (hs : Tendsto (fun k => s (ψ k)) atTop (if right then atTop else atBot)) :
      ∃ ms : ℕ → ℕ, Tendsto (fun k => dist (p.physicalState (s (ms k)))
        ((q (ns (ms k))).physicalState (s (ms k)))) atTop (𝓝 0) := by
    obtain ⟨φ, hφ, hQ⟩ := p.recentered_subsequence_endstate
      (fun k => q (ns (ψ k))) (fun k => Ma (ns (ψ k))) hp hm
      (fun k => hq _) (fun k => hMa _) (hM.comp hN) hr hpf (fun k => hf _)
      (fun k => hρ _) (fun k => hu _) (fun k => hl _) (fun k => ht _)
      (fun x => (hρlim x).comp hN) (fun x => (hulim x).comp hN)
      (fun x => (hTlim x).comp hN) right (fun k => s (ψ k)) hs
    have hP : Tendsto (fun k => p.physicalState (s (ψ (φ k)))) atTop
        (𝓝 (if right then downstreamPhysicalState n m else upstreamPhysicalState n m)) := by
      cases right with
      | false => exact hp.physicalState_limits.1.comp (hs.comp hφ.tendsto_atTop)
      | true => exact hp.physicalState_limits.2.comp (hs.comp hφ.tendsto_atTop)
    exact ⟨ψ ∘ φ, by simpa only [dist_self, Function.comp_apply] using hP.dist hQ⟩
  rcases hsp with ⟨x, hs⟩ | hs | hs
  · have hQ := p.physicalState_tendsto_moving (fun k => q (ns (ψ k))) hp.momentsMatch
      (fun k => (hq _).momentsMatch) (fun k => hρ _) (fun k => hu _) (fun k => hl _)
      (fun k => ht _) (fun y => (hρlim y).comp hN) (fun y => (hulim y).comp hN)
      (fun y => (hTlim y).comp hN) (fun k => s (ψ k)) hs
    have hP := p.continuous_physicalState.continuousAt.tendsto.comp hs
    exact ⟨ψ, by simpa only [dist_self, Function.comp_apply] using hP.dist hQ⟩
  · exact htail true hs
  · exact htail false hs

end CompactMaxwellianPath
end BGK

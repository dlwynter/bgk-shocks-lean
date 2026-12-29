module

public import BGK.CompleteEntropyClassification

/-! # The entropy squeeze excluding spatial tail excursions -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

theorem entropy_squeeze_atTop {F : ℕ → ℝ → ℝ} {G E : ℝ → ℝ} {s b : ℕ → ℝ} {B : ℝ}
    (ha : ∀ k, Antitone (F k)) (hb : ∀ k x, b k ≤ F k x)
    (hF : ∀ x, Tendsto (fun k => F k x) atTop (𝓝 (G x)))
    (hE : ∀ x, Tendsto (fun k => F k (x + s k)) atTop (𝓝 (E x)))
    (hG : Tendsto G atTop (𝓝 B)) (hbL : Tendsto b atTop (𝓝 B))
    (hs : Tendsto s atTop atTop) : ∀ x, E x = B := by
  intro x
  have hlo : B ≤ E x := le_of_tendsto_of_tendsto' hbL (hE x) (fun k => hb k _)
  have hu (R : ℝ) : E x ≤ G R := by
    apply le_of_tendsto_of_tendsto (hE x) (hF R)
    filter_upwards [(tendsto_atTop_add_const_left atTop x hs).eventually (eventually_ge_atTop R)] with k hk
    exact ha k hk
  exact le_antisymm (ge_of_tendsto' hG hu) hlo

theorem entropy_squeeze_atBot {F : ℕ → ℝ → ℝ} {G E : ℝ → ℝ} {s b : ℕ → ℝ} {B : ℝ}
    (ha : ∀ k, Antitone (F k)) (hb : ∀ k x, F k x ≤ b k)
    (hF : ∀ x, Tendsto (fun k => F k x) atTop (𝓝 (G x)))
    (hE : ∀ x, Tendsto (fun k => F k (x + s k)) atTop (𝓝 (E x)))
    (hG : Tendsto G atBot (𝓝 B)) (hbL : Tendsto b atTop (𝓝 B))
    (hs : Tendsto s atTop atBot) : ∀ x, E x = B := by
  intro x
  have hup : E x ≤ B := le_of_tendsto_of_tendsto' (hE x) hbL (fun k => hb k _)
  have hl (R : ℝ) : G R ≤ E x := by
    apply le_of_tendsto_of_tendsto (hF R) (hE x)
    filter_upwards [(tendsto_atBot_add_const_left atTop x hs).eventually (eventually_le_atBot R)] with k hk
    exact ha k hk
  exact le_antisymm hup (le_of_tendsto' hG hl)

namespace CompactMaxwellianPath
variable {n : ℕ} {p a : CompactMaxwellianPath n} {Ma : ℝ}

theorem IsShockMomentPath.entropy_endstates_ne (hp : p.IsShockMomentPath Ma) (hMa : 1 < Ma) :
    kineticEntropyFlux (upstreamMaxwellian n Ma) ≠ kineticEntropyFlux (downstreamMaxwellian n Ma) := by
  intro he
  apply (hp.admissible hMa).entropyFlux_not_constant hMa
  have hb := hp.shockEntropyBounds hMa
  have hx (x : ℝ) : kineticEntropyFlux (p.reconstruct x) = kineticEntropyFlux (upstreamMaxwellian n Ma) := by
    apply le_antisymm (hb x).2
    rw [he]
    exact (hb x).1
  exact fun x y => (hx x).trans (hx y).symm

theorem IsShockMomentPath.select_downstream_equilibrium (hp : p.IsShockMomentPath Ma) (hMa : 1 < Ma)
    (ha : a.IsCompleteMomentPath Ma) {r : ℝ} (hr : 0 < r) (hf : ∀ x, r ≤ a.rho x)
    (hH : ∀ x, kineticEntropyFlux (a.reconstruct x) = kineticEntropyFlux (downstreamMaxwellian n Ma)) :
    ∀ x, a.physicalState x = downstreamPhysicalState n Ma := by
  have he := (a.entropyControl hr hf).equilibrium_of_entropyFlux_constant ha.momentsMatch
    (fun x y => (hH x).trans (hH y).symm)
  intro x
  rcases ha.fibre_of_equilibrium hMa x (he x) with hu | hd
  · exfalso
    apply hp.entropy_endstates_ne hMa
    have hs : a.source x = upstreamMaxwellian n Ma :=
      congrArg (fun b : NaturalState n => maxwellian b.1 b.2.1 b.2.2) hu
    rw [← hs, ← kineticEntropyFlux_congr_ae (he x)]
    exact hH x
  · exact hd

theorem IsShockMomentPath.select_upstream_equilibrium (hp : p.IsShockMomentPath Ma) (hMa : 1 < Ma)
    (ha : a.IsCompleteMomentPath Ma) {r : ℝ} (hr : 0 < r) (hf : ∀ x, r ≤ a.rho x)
    (hH : ∀ x, kineticEntropyFlux (a.reconstruct x) = kineticEntropyFlux (upstreamMaxwellian n Ma)) :
    ∀ x, a.physicalState x = upstreamPhysicalState n Ma := by
  have he := (a.entropyControl hr hf).equilibrium_of_entropyFlux_constant ha.momentsMatch
    (fun x y => (hH x).trans (hH y).symm)
  intro x
  rcases ha.fibre_of_equilibrium hMa x (he x) with hu | hd
  · exact hu
  · exfalso
    apply hp.entropy_endstates_ne hMa
    have hs : a.source x = downstreamMaxwellian n Ma :=
      congrArg (fun b : NaturalState n => maxwellian b.1 b.2.1 b.2.2) hd
    rw [← hs, ← kineticEntropyFlux_congr_ae (he x)]
    exact (hH x).symm

end CompactMaxwellianPath
end BGK

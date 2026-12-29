module

public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Choose

/-!
# A continuation interface that does not assume weak-shock uniqueness

For a compact zero set, an odd number of initial regular zeros and a parity
rule for isolated subsets force at least one connected component to reach the
terminal face. This is more general than the manuscript's single-initial-zero
argument. Proving the parity rule from Fredholm theory is NOT done here.
-/

@[expose] public noncomputable section

namespace BGK.Continuation

open Set

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]

/-- Compact separation, manuscript §7.2, using Mathlib's identification of
connected components with intersections of clopen neighborhoods. -/
theorem separate_component (p : X) (B : Set X) (hB : IsClosed B)
    (hdis : Disjoint (connectedComponent p) B) :
    ∃ U : Set X, IsClopen U ∧ p ∈ U ∧ Disjoint U B := by
  classical
  let I := {U : Set X // IsClopen U ∧ p ∈ U}
  have hsep : Disjoint B (⋂ U : I, (U : Set X)) := by
    rw [← connectedComponent_eq_iInter_isClopen p]
    exact hdis.symm
  obtain ⟨F, hF⟩ := hB.isCompact.elim_finite_subfamily_closed
    (fun U : I => (U : Set X)) (fun U => U.property.1.1) hsep
  refine ⟨⋂ U ∈ F, (U : Set X), ?_, ?_, hF.symm⟩
  · exact isClopen_biInter_finset (fun U _ => U.property.1)
  · exact mem_iInter₂.mpr (fun U _ => U.property.2)

def initialCount (A : Finset X) (U : Set X) : ℕ := by
  classical
  exact (A.filter (fun p => p ∈ U)).card

omit [TopologicalSpace X] [T2Space X] [CompactSpace X] in
theorem initialCount_eq_card (A : Finset X) (U : Set X)
    (h : ∀ p ∈ A, p ∈ U) : initialCount A U = A.card := by
  classical
  unfold initialCount
  rw [Finset.filter_eq_self.mpr h]

/-- This is a genuine topological consequence, with the analytic/topological
parity principle exposed as `hparity`. Multiple initial zeros are allowed.
An application to BGK must prove finiteness, oddness, compactness and parity.
-/
theorem component_crossing_of_odd_initial_count (A : Finset X) (B : Set X)
    (hB : IsClosed B) (hodd : A.card % 2 = 1)
    (hparity : ∀ U : Set X, IsClopen U → Disjoint U B → initialCount A U % 2 = 0) :
    ∃ p ∈ A, ∃ q ∈ connectedComponent p, q ∈ B := by
  classical
  by_contra hnot
  have hsep : ∀ p : A, ∃ U : Set X, IsClopen U ∧ (p : X) ∈ U ∧ Disjoint U B := by
    intro p
    apply separate_component (p : X) B hB
    apply disjoint_left.mpr
    intro q hq hqB
    exact hnot ⟨p, p.property, q, hq, hqB⟩
  choose V hV hpV hVB using hsep
  let U : Set X := ⋃ p : A, V p
  have hU : IsClopen U := isClopen_iUnion_of_finite hV
  have hUB : Disjoint U B := disjoint_iUnion_left.mpr hVB
  have hAU : ∀ p ∈ A, p ∈ U := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, hpV ⟨p, hp⟩⟩
  have heven := hparity U hU hUB
  rw [initialCount_eq_card A U hAU] at heven
  omega

end BGK.Continuation

module

public import BGK.Model
public import BGK.Continuation

/-!
# Connecting the abstract continuation interface to the kinetic target

This module proves a CONDITIONAL existence result. It does not construct the
compact zero set or establish its parity property for BGK. Those hypotheses
are exactly where the unfinished Fredholm/compactness analysis must enter.
-/

@[expose] public noncomputable section

namespace BGK

open Set

/-- A compact family of BGK zeros with odd initial count and the isolated-set
parity rule yields profiles at every intermediate parameter. No uniqueness
assumption appears. A finite odd count is one possible replacement for the
manuscript's exhaustive weak uniqueness, and remains unproved for BGK here. -/
theorem existence_on_slab_of_compact_parity
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (n : ℕ) (a b : ℝ) (parameter : X → ℝ) (hparameter : Continuous parameter)
    (profile : X → ℝ → Velocity n → ℝ)
    (hprofile : ∀ z, AdmissibleProfile n (parameter z) (profile z))
    (A : Finset X) (hA : ∀ z, z ∈ A ↔ parameter z = a) (hodd : A.card % 2 = 1)
    (hparity : ∀ U : Set X, IsClopen U → Disjoint U {z | parameter z = b} →
      Continuation.initialCount A U % 2 = 0) :
    ∀ Ma ∈ Icc a b, ∃ f : ℝ → Velocity n → ℝ, AdmissibleProfile n Ma f := by
  have hB : IsClosed {z | parameter z = b} := isClosed_eq hparameter continuous_const
  obtain ⟨p, hp, q, hq, hqb⟩ :=
    Continuation.component_crossing_of_odd_initial_count A _ hB hodd hparity
  have hiv := isPreconnected_connectedComponent.intermediate_value
    (mem_connectedComponent : p ∈ connectedComponent p) hq hparameter.continuousOn
  rw [(hA p).mp hp, hqb] at hiv
  intro Ma hMa
  obtain ⟨z, hz, heq⟩ := hiv hMa
  refine ⟨profile z, ?_⟩
  simpa only [heq] using hprofile z

end BGK

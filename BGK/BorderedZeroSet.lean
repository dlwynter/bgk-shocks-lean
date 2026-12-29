module

public import BGK.BorderedMomentMap

/-! # Exhaustive identification of bordered zeros with the original phased profiles -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter MeasureTheory
open scoped Topology ZeroAtInfty

namespace CompactMaxwellianPath

theorem source_eq_of_physicalState_eq {n : ℕ} {p q : CompactMaxwellianPath n}
    (h : ∀ x, p.physicalState x = q.physicalState x) : p.source = q.source := by
  funext x ξ
  change maxwellian (p.physicalState x).1 (p.physicalState x).2.1 (p.physicalState x).2.2 ξ = _
  rw [h x]
  rfl

theorem reconstruct_eq_of_physicalState_eq {n : ℕ} {p q : CompactMaxwellianPath n}
    (h : ∀ x, p.physicalState x = q.physicalState x) : p.reconstruct = q.reconstruct := by
  unfold reconstruct
  rw [source_eq_of_physicalState_eq h]

theorem momentOperator_eq_of_physicalState_eq {n : ℕ} {p q : CompactMaxwellianPath n}
    (h : ∀ x, p.physicalState x = q.physicalState x) (J : MomentIndex n → ℝ) :
    p.momentOperator J = q.momentOperator J := by
  unfold momentOperator
  rw [reconstruct_eq_of_physicalState_eq h, source_eq_of_physicalState_eq h]

end CompactMaxwellianPath

theorem conservativeStatePath_eq_of_deviation {n : ℕ} {z : ℝ × ConservativeDeviation}
    {p : CompactMaxwellianPath n} (hp : p.IsShockMomentPath z.1)
    (he : z.2 = hp.conservativeDeviation) (x : ℝ) :
    conservativeStatePath n z x = conservativePhysicalState (p.physicalState x) := by
  change conservativeReference n z.1 x + z.2 x = _
  rw [he]
  exact add_sub_cancel _ _

theorem conservativeContinuationDomain_of_deviation {n : ℕ} {z : ℝ × ConservativeDeviation}
    {p : CompactMaxwellianPath n} (hMa : 1 < z.1) (hp : p.IsShockMomentPath z.1)
    (he : z.2 = hp.conservativeDeviation) : z ∈ ConservativeContinuationDomain n := by
  refine ⟨hMa, fun x => ?_⟩
  rw [conservativeStatePath_eq_of_deviation hp he]
  exact conservativePhysicalState_mem_domain _ (p.positive_rho x) (p.temp_pos x)

theorem continuationSourcePath_eq_of_deviation {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) {p : CompactMaxwellianPath n}
    (hp : p.IsShockMomentPath z.1) (he : z.2 = hp.conservativeDeviation) (x : ℝ) :
    (continuationSourcePath hz).physicalState x = p.physicalState x := by
  rw [continuationSourcePath_state]
  unfold continuationPhysicalState
  rw [conservativeStatePath_eq_of_deviation hp he]
  unfold CompactMaxwellianPath.physicalState
  rw [hp.mean_normal x]
  exact conservativeToPhysical_conservativePhysicalState n (p.positive_rho x)

theorem borderedBGKMap_zero_mem_complete {n : ℕ} {Ma₀ Ma₁ : ℝ}
    (hMa₀ : 1 < Ma₀) {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) (hI : z.1 ∈ Icc Ma₀ Ma₁)
    (hzero : borderedBGKMap n z = 0) : z ∈ completePhasedBGKZeroSet n Ma₀ Ma₁ := by
  obtain ⟨hp, hphase⟩ := (borderedBGKMap_zero_iff hz).mp hzero
  apply (mem_completePhasedBGKZeroSet_iff_moment hMa₀ z).mpr
  refine ⟨hI, continuationSourcePath hz, hp, hphase, ?_⟩
  apply ZeroAtInftyContinuousMap.ext
  intro x
  change z.2 x = conservativePhysicalState ((continuationSourcePath hz).physicalState x) -
    conservativeReference n z.1 x
  rw [continuationSourcePath_conservativeState]
  exact (add_sub_cancel_left _ _).symm

theorem mem_complete_borderedBGKMap_zero {n : ℕ} {Ma₀ Ma₁ : ℝ}
    (hMa₀ : 1 < Ma₀) {z : ℝ × ConservativeDeviation}
    (hz : z ∈ completePhasedBGKZeroSet n Ma₀ Ma₁) :
    z ∈ ConservativeContinuationDomain n ∧ borderedBGKMap n z = 0 := by
  obtain ⟨hI, p, hp, hphase, he⟩ := (mem_completePhasedBGKZeroSet_iff_moment hMa₀ z).mp hz
  have hdom := conservativeContinuationDomain_of_deviation (hMa₀.trans_le hI.1) hp he
  refine ⟨hdom, (borderedBGKMap_zero_iff hdom).mpr ?_⟩
  have hs := continuationSourcePath_eq_of_deviation hdom hp he
  constructor
  · refine ⟨continuationSourcePath_endpoints hdom, ?_⟩
    rw [CompactMaxwellianPath.momentOperator_eq_of_physicalState_eq hs]
    exact hp.2
  · have hr := congrArg Prod.fst (hs 0)
    change (continuationSourcePath hdom).rho 0 = p.rho 0 at hr
    rw [hr]
    exact hphase

/-- The complete original admissible set is exactly the zero set of the
actual C₀ bordered equation on its open physical domain. -/
theorem completePhasedBGKZeroSet_eq_bordered {n : ℕ} {Ma₀ Ma₁ : ℝ} (hMa₀ : 1 < Ma₀) :
    completePhasedBGKZeroSet n Ma₀ Ma₁ =
      {z | z.1 ∈ Icc Ma₀ Ma₁ ∧ z ∈ ConservativeContinuationDomain n ∧ borderedBGKMap n z = 0} := by
  ext z
  exact ⟨fun h => ⟨h.1, mem_complete_borderedBGKMap_zero hMa₀ h⟩,
    fun h => borderedBGKMap_zero_mem_complete hMa₀ h.2.1 h.1 h.2.2⟩

theorem isCompact_borderedBGKZeroSet (n : ℕ) {Ma₀ Ma₁ : ℝ}
    (hMa₀ : 1 < Ma₀) (horder : Ma₀ ≤ Ma₁) :
    IsCompact {z : ℝ × ConservativeDeviation | z.1 ∈ Icc Ma₀ Ma₁ ∧
      z ∈ ConservativeContinuationDomain n ∧ borderedBGKMap n z = 0} := by
  rw [← completePhasedBGKZeroSet_eq_bordered hMa₀]
  exact isCompact_completePhasedBGKZeroSet n hMa₀ horder

end BGK

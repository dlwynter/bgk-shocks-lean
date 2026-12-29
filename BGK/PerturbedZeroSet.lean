module

public import BGK.CompactPerturbation

/-! # Compact perturbed zero sets in the physical BGK reduction -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter Metric
open scoped Topology ZeroAtInfty

def borderedBGKPerturbedZeroSet (n : ℕ) (Ma₀ Ma₁ : ℝ)
    (C : Set (ℝ × ConservativeDeviation)) (v : ConservativeDeviation × ℝ) :
    Set (ℝ × ConservativeDeviation) :=
  {z | z ∈ C ∧ z.1 ∈ Icc Ma₀ Ma₁ ∧ borderedBGKMap n z = v}

theorem isCompact_borderedBGKPerturbedZeroSet {n : ℕ} {Ma₀ Ma₁ : ℝ}
    {C : Set (ℝ × ConservativeDeviation)} (hC : IsCompact C)
    (hCD : C ⊆ ConservativeContinuationDomain n) (v : ConservativeDeviation × ℝ) :
    IsCompact (borderedBGKPerturbedZeroSet n Ma₀ Ma₁ C v) := by
  have hc : ContinuousOn (borderedBGKMap n) C :=
    (contDiffOn_borderedBGKMap n).continuousOn.mono hCD
  have hclosed := hc.preimage_isClosed_of_isClosed hC.isClosed (isClosed_singleton (x := v))
  have hcv : IsCompact (C ∩ borderedBGKMap n ⁻¹' {v}) :=
    hC.of_isClosed_subset hclosed inter_subset_left
  convert hcv.inter_right ((isClosed_Icc (a := Ma₀) (b := Ma₁)).preimage continuous_fst) using 1
  ext z
  simp [borderedBGKPerturbedZeroSet, and_assoc, and_comm, and_left_comm]

theorem borderedBGKPerturbedZeroSet_subset_open {n : ℕ} {Ma₀ Ma₁ ε : ℝ}
    {C U : Set (ℝ × ConservativeDeviation)}
    (htrap : ∀ z ∈ C, z.1 ∈ Icc Ma₀ Ma₁ → ‖borderedBGKMap n z‖ < ε → z ∈ U)
    {v : ConservativeDeviation × ℝ} (hv : ‖v‖ < ε) :
    borderedBGKPerturbedZeroSet n Ma₀ Ma₁ C v ⊆ U := by
  intro z hz
  exact htrap z hz.1 hz.2.1 (by simpa only [hz.2.2] using hv)

/-- A terminal face without zeros stays empty under sufficiently small
target perturbations inside the compact reduced neighborhood. -/
theorem exists_borderedBGK_terminal_perturbation_gap {n : ℕ} {Ma : ℝ}
    {C : Set (ℝ × ConservativeDeviation)} (hC : IsCompact C)
    (hCD : C ⊆ ConservativeContinuationDomain n)
    (hno : ∀ w : ConservativeDeviation, (Ma, w) ∈ ConservativeContinuationDomain n →
      borderedBGKMap n (Ma, w) ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ C, z.1 = Ma → ε ≤ ‖borderedBGKMap n z‖ := by
  have hc : IsCompact (C ∩ Prod.fst ⁻¹' {Ma}) :=
    hC.inter_right (isClosed_singleton.preimage continuous_fst)
  obtain ⟨ε, hε, htrap⟩ := exists_small_perturbations_trapped
    hc ((contDiffOn_borderedBGKMap n).continuousOn.mono (fun z hz => hCD hz.1))
    isOpen_empty (by
      rintro ⟨m, w⟩ ⟨hz, hm⟩ hzero
      change m = Ma at hm
      subst m
      exact (hno w (hCD hz) hzero).elim)
  refine ⟨ε, hε, fun z hz hm => ?_⟩
  by_contra! hlt
  exact htrap z ⟨hz, hm⟩ hlt

end BGK

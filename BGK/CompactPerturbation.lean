module

public import BGK.CompactReducedNeighborhood

/-! # Compact trapping of small perturbations of the actual BGK equation -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter Metric
open scoped Topology ZeroAtInfty

theorem exists_small_perturbations_trapped {X Y : Type*} [TopologicalSpace X]
    [NormedAddCommGroup Y] {f : X → Y} {C U : Set X}
    (hC : IsCompact C) (hf : ContinuousOn f C) (hU : IsOpen U)
    (hzero : ∀ x ∈ C, f x = 0 → x ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ C, ‖f x‖ < ε → x ∈ U := by
  have himage : IsCompact (f '' (C \ U)) :=
    (hC.diff hU).image_of_continuousOn (hf.mono diff_subset)
  have hnot : (0 : Y) ∉ f '' (C \ U) := by
    rintro ⟨x, hx, he⟩
    exact hx.2 (hzero x hx.1 he)
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp (himage.isClosed.isOpen_compl.mem_nhds hnot)
  refine ⟨ε, hε, fun x hx hfx => ?_⟩
  by_contra hxU
  exact hεsub (by simpa using hfx) ⟨x, ⟨hx, hxU⟩, rfl⟩

/-- Small actual bordered residuals on the compact reduced neighborhood
cannot hit its lateral boundary inside the prescribed Mach slab. -/
theorem exists_borderedBGK_perturbation_radius {n : ℕ} {Ma₀ Ma₁ : ℝ}
    {C U : Set (ℝ × ConservativeDeviation)} (hC : IsCompact C)
    (hCD : C ⊆ ConservativeContinuationDomain n) (hU : IsOpen U)
    (hKU : {z | z.1 ∈ Icc Ma₀ Ma₁ ∧ z ∈ ConservativeContinuationDomain n ∧
      borderedBGKMap n z = 0} ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ C, z.1 ∈ Icc Ma₀ Ma₁ →
      ‖borderedBGKMap n z‖ < ε → z ∈ U := by
  have hcs : IsCompact (C ∩ Prod.fst ⁻¹' Icc Ma₀ Ma₁) :=
    hC.inter_right (isClosed_Icc.preimage continuous_fst)
  have hcont : ContinuousOn (borderedBGKMap n) (C ∩ Prod.fst ⁻¹' Icc Ma₀ Ma₁) :=
    (contDiffOn_borderedBGKMap n).continuousOn.mono (fun z hz => hCD hz.1)
  obtain ⟨ε, hε, he⟩ := exists_small_perturbations_trapped hcs hcont hU
    (fun z hz hzero => hKU ⟨hz.2, hCD hz.1, hzero⟩)
  exact ⟨ε, hε, fun z hz hs => he z ⟨hz, hs⟩⟩

end BGK

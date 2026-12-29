module

public import BGK.PerturbedZeroSet

/-! # The weak starting face under finite-dimensional target perturbations -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter Metric
open scoped Topology ZeroAtInfty ContDiff

attribute [local irreducible] borderedBGKMap borderedBGKDerivative

/-- The actual inverse function theorem in the original C0 spaces, with
control of the physical domain and regularity of nearby starting points. -/
theorem exists_regular_bordered_inverse_chart {n : ℕ} {Ma : ℝ}
    {w : ConservativeDeviation} (hw : (Ma, w) ∈ ConservativeContinuationDomain n)
    (hzero : borderedBGKMap n (Ma, w) = 0)
    (L : ConservativeDeviation ≃L[ℝ] (ConservativeDeviation × ℝ))
    (hL : borderedBGKDerivative n (Ma, w) = L.toContinuousLinearMap)
    {N : Set (ℝ × ConservativeDeviation)} (hN : IsOpen N) (hwN : (Ma, w) ∈ N) :
    ∃ e : OpenPartialHomeomorph ConservativeDeviation (ConservativeDeviation × ℝ),
      w ∈ e.source ∧ (∀ u, e u = borderedBGKMap n (Ma, u)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ v : ConservativeDeviation × ℝ, ‖v‖ < ε →
        v ∈ e.target ∧ (Ma, e.symm v) ∈ N ∧
        (Ma, e.symm v) ∈ ConservativeContinuationDomain n ∧
        (borderedBGKDerivative n (Ma, e.symm v)).IsInvertible := by
  let f := fun u : ConservativeDeviation => borderedBGKMap n (Ma, u)
  have hc : ContDiffAt ℝ ∞ f w :=
    (contDiffAt_borderedBGKMap hw).comp w (contDiffAt_const.prodMk contDiffAt_id)
  have hd : HasFDerivAt f L.toContinuousLinearMap w :=
    hL ▸ hasFDerivAt_borderedBGK_fiber hw
  let e := hc.toOpenPartialHomeomorph f hd (by simp)
  have hwsource : w ∈ e.source := hc.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hemap (u : ConservativeDeviation) : e u = borderedBGKMap n (Ma, u) := rfl
  have hew : e w = 0 := (hemap w).trans hzero
  have htarget : (0 : ConservativeDeviation × ℝ) ∈ e.target := hew ▸ e.map_source hwsource
  have hinv : e.symm 0 = w := hew ▸ e.left_inv hwsource
  have hcont : ContinuousAt (fun v => (Ma, e.symm v)) 0 :=
    continuousAt_const.prodMk (e.continuousAt_symm htarget)
  have hreg : (borderedBGKDerivative n (Ma, w)).IsInvertible := by
    rw [hL]
    exact ContinuousLinearMap.isInvertible_equiv
  have hevent : ∀ᶠ z in 𝓝 (Ma, w), (borderedBGKDerivative n z).IsInvertible :=
    ((continuousOn_borderedBGKDerivative n).continuousAt
      ((isOpen_conservativeContinuationDomain n).mem_nhds hw)).eventually hreg.eventually_nhds
  have hct : Tendsto (fun v => (Ma, e.symm v)) (𝓝 0) (𝓝 (Ma, w)) := by
    simpa only [hinv] using hcont.tendsto
  have hall : ∀ᶠ v : ConservativeDeviation × ℝ in 𝓝 0,
      v ∈ e.target ∧ (Ma, e.symm v) ∈ N ∧
      (Ma, e.symm v) ∈ ConservativeContinuationDomain n ∧
      (borderedBGKDerivative n (Ma, e.symm v)).IsInvertible := by
    filter_upwards [e.open_target.mem_nhds htarget,
      hct.eventually (hN.mem_nhds hwN),
      hct.eventually ((isOpen_conservativeContinuationDomain n).mem_nhds hw),
      hct.eventually hevent] with v hv hNv hDv hIv
    exact ⟨hv, hNv, hDv, hIv⟩
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hall
  exact ⟨e, hwsource, hemap, ε, hε, fun v hv => hεsub (by simpa using hv)⟩

/-- Exhaustive uniqueness and compactness upgrade the local inverse to
exactly one point on the entire perturbed initial face of the reduced set.
The point remains regular in the full original C0 fibre spaces. -/
theorem exists_unique_regular_perturbed_start {n : ℕ} {Ma : ℝ}
    {w : ConservativeDeviation} (hw : (Ma, w) ∈ ConservativeContinuationDomain n)
    (hzero : borderedBGKMap n (Ma, w) = 0)
    (L : ConservativeDeviation ≃L[ℝ] (ConservativeDeviation × ℝ))
    (hL : borderedBGKDerivative n (Ma, w) = L.toContinuousLinearMap)
    (huniq : ∀ u : ConservativeDeviation, (Ma, u) ∈ ConservativeContinuationDomain n →
      borderedBGKMap n (Ma, u) = 0 → u = w)
    (V : Submodule ℝ (ConservativeDeviation × ℝ))
    {U C : Set (ℝ × ConservativeDeviation)} (hU : IsOpen U) (hwU : (Ma, w) ∈ U)
    (hC : IsCompact C) (hCD : C ⊆ ConservativeContinuationDomain n)
    (hUC : U ∩ {z | V.mkQL (borderedBGKMap n z) = 0} ⊆ C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : ConservativeDeviation × ℝ, v ∈ V → ‖v‖ < ε →
      ∃ u : ConservativeDeviation, (Ma, u) ∈ C ∧ borderedBGKMap n (Ma, u) = v ∧
        (borderedBGKDerivative n (Ma, u)).IsInvertible ∧
        ∀ u' : ConservativeDeviation, (Ma, u') ∈ C →
          borderedBGKMap n (Ma, u') = v → u' = u := by
  obtain ⟨e, hwsource, hemap, ε₁, hε₁, he⟩ :=
    exists_regular_bordered_inverse_chart hw hzero L hL hU hwU
  have hslice : IsCompact (C ∩ Prod.fst ⁻¹' {Ma}) :=
    hC.inter_right (isClosed_singleton.preimage continuous_fst)
  have hc : ContinuousOn (borderedBGKMap n) (C ∩ Prod.fst ⁻¹' {Ma}) :=
    (contDiffOn_borderedBGKMap n).continuousOn.mono (fun z hz => hCD hz.1)
  obtain ⟨ε₂, hε₂, htrap⟩ := exists_small_perturbations_trapped hslice hc
    (e.open_source.preimage continuous_snd) (by
      rintro ⟨m, u⟩ ⟨hCu, hm⟩ hzu
      change m = Ma at hm
      subst m
      change u ∈ e.source
      rw [huniq u (hCD hCu) hzu]
      exact hwsource)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun v hv hsmall => ?_⟩
  obtain ⟨hvtarget, hvU, _, hvI⟩ := he v (hsmall.trans_le (min_le_left _ _))
  have hvalue : borderedBGKMap n (Ma, e.symm v) = v := by
    rw [← hemap]
    exact e.right_inv hvtarget
  have hvq : V.mkQL v = 0 := by
    change v ∈ V.mkQ.ker
    rw [V.ker_mkQ]
    exact hv
  have huC : (Ma, e.symm v) ∈ C := hUC ⟨hvU, by simp only [hvalue, hvq, mem_setOf_eq]⟩
  refine ⟨e.symm v, huC, hvalue, hvI, fun u huC huval => ?_⟩
  have husource : u ∈ e.source := htrap (Ma, u) ⟨huC, rfl⟩
    (by rw [huval]; exact hsmall.trans_le (min_le_right _ _))
  have hi := e.left_inv husource
  rw [hemap, huval] at hi
  exact hi.symm

end BGK

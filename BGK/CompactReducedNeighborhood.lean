module

public import BGK.FredholmLevelChart

/-! # Relatively compact neighborhoods in the actual reduced BGK level -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter Metric
open scoped Topology ZeroAtInfty

attribute [local irreducible] borderedBGKMap borderedBGKDerivative

variable {E F K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

/-- Finite-dimensional level coordinates give a compact local patch inside
any prescribed open neighborhood. Compactness of the ambient Banach ball
is neither asserted nor used. -/
theorem exists_compact_level_neighborhood (f : E → F) {a : E}
    (e : OpenPartialHomeomorph E (F × K)) (ha : a ∈ e.source)
    (hea : e a = (f a, 0)) (hfst : ∀ x, (e x).1 = f x)
    {N : Set E} (ho : IsOpen N) (haN : a ∈ N) :
    ∃ U C : Set E, IsOpen U ∧ a ∈ U ∧ IsCompact C ∧
      C ⊆ N ∩ {x | f x = f a} ∧ U ∩ {x | f x = f a} ⊆ C := by
  have hat : (f a, (0 : K)) ∈ e.target := hea ▸ e.map_source ha
  have hinv : e.symm (f a, (0 : K)) = a := hea ▸ e.left_inv ha
  have hnb : e.target ∩ e.symm ⁻¹' N ∈ 𝓝 (f a, (0 : K)) :=
    inter_mem (e.open_target.mem_nhds hat)
      ((e.continuousAt_symm hat).preimage_mem_nhds (by simpa [hinv] using ho.mem_nhds haN))
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hnb
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hre : r < ε := half_lt_self hε
  have hmap (k : K) (hk : k ∈ closedBall 0 r) :
      (f a, k) ∈ e.target ∩ e.symm ⁻¹' N := by
    apply hεsub
    apply closedBall_subset_ball hre
    simpa using hk
  let C : Set E := (fun k : K => e.symm (f a, k)) '' closedBall 0 r
  have hC : IsCompact C := (isCompact_closedBall (0 : K) r).image_of_continuousOn
    (e.continuousOn_symm.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun k hk => (hmap k hk).1))
  have hCN : C ⊆ N ∩ {x | f x = f a} := by
    rintro x ⟨k, hk, rfl⟩
    refine ⟨(hmap k hk).2, ?_⟩
    change f (e.symm (f a, k)) = f a
    rw [← hfst, e.right_inv (hmap k hk).1]
  have hu : {x : E | x ∈ e.source ∧ (e x).2 ∈ ball (0 : K) r} ∈ 𝓝 a := by
    have hb : ball (0 : K) r ∈ 𝓝 (e a).2 := by simpa [hea] using ball_mem_nhds (0 : K) hr
    exact inter_mem (e.open_source.mem_nhds ha) ((e.continuousAt ha).snd.preimage_mem_nhds hb)
  obtain ⟨U, hU, hUo, haU⟩ := _root_.mem_nhds_iff.mp hu
  refine ⟨U, C, hUo, haU, hC, hCN, ?_⟩
  rintro x ⟨hxU, hx⟩
  refine ⟨(e x).2, ball_subset_closedBall (hU hxU).2, ?_⟩
  have hfx : f x = f a := hx
  simpa only [← hfx, ← hfst x, Prod.mk.eta] using e.left_inv (hU hxU).1

/-- The compact level-neighborhood construction for the actual BGK quotient
equation, at an actual zero and inside the specified physical neighborhood. -/
theorem exists_compact_borderedBGK_level_neighborhood {n : ℕ}
    {z : ℝ × ConservativeDeviation} (hz : z ∈ ConservativeContinuationDomain n)
    (hzero : borderedBGKMap n z = 0)
    (V : Submodule ℝ (ConservativeDeviation × ℝ)) [FiniteDimensional ℝ V]
    (h : (borderedBGKDerivative n z).range ⊔ V = ⊤)
    {N : Set (ℝ × ConservativeDeviation)} (ho : IsOpen N) (hzN : z ∈ N) :
    ∃ U C : Set (ℝ × ConservativeDeviation), IsOpen U ∧ z ∈ U ∧ IsCompact C ∧
      C ⊆ N ∩ {x | V.mkQL (borderedBGKMap n x) = 0} ∧
      U ∩ {x | V.mkQL (borderedBGKMap n x) = 0} ⊆ C := by
  letI : IsClosed (V : Set (ConservativeDeviation × ℝ)) := V.closed_of_finiteDimensional
  obtain ⟨hfinite, _, e, he, hea, hef, _, _⟩ := exists_borderedBGK_reduction_chart hz V h
  letI := hfinite
  have hgz : V.mkQL (borderedBGKMap n z) = 0 := by rw [hzero, map_zero]
  simpa only [hgz] using
    exists_compact_level_neighborhood (E := ℝ × ConservativeDeviation)
      (F := (ConservativeDeviation × ℝ) ⧸ V)
      (K := (V.mkQL.comp (fderiv ℝ (borderedBGKMap n) z)).ker)
      (fun x => V.mkQL (borderedBGKMap n x)) e he hea hef ho hzN

/-- A compact set of actual BGK zeros has a neighborhood whose intersection
with the reduced level is contained in a compact subset of the physical
domain. This supplies compact control of sufficiently small perturbations
in the common finite-dimensional target space. -/
theorem exists_compact_borderedBGK_reduced_neighborhood {n : ℕ}
    {K₀ : Set (ℝ × ConservativeDeviation)} (hK : IsCompact K₀)
    (hzero : ∀ z ∈ K₀, borderedBGKMap n z = 0)
    (V : Submodule ℝ (ConservativeDeviation × ℝ)) [FiniteDimensional ℝ V]
    {N : Set (ℝ × ConservativeDeviation)} (ho : IsOpen N) (hKN : K₀ ⊆ N)
    (hND : N ⊆ ConservativeContinuationDomain n)
    (hV : ∀ z ∈ N, (borderedBGKDerivative n z).range ⊔ V = ⊤) :
    ∃ U C : Set (ℝ × ConservativeDeviation), IsOpen U ∧ K₀ ⊆ U ∧ U ⊆ N ∧
      IsCompact C ∧ C ⊆ N ∩ {x | V.mkQL (borderedBGKMap n x) = 0} ∧
      U ∩ {x | V.mkQL (borderedBGKMap n x) = 0} ⊆ C := by
  classical
  have hlocal (z : K₀) := exists_compact_borderedBGK_level_neighborhood
    (hND (hKN z.property)) (hzero z z.property) V (hV z (hKN z.property)) ho (hKN z.property)
  choose U C hUo hzU hC hCN hUC using hlocal
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hUo (by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩)
  refine ⟨(⋃ z ∈ s, U z) ∩ N, ⋃ z ∈ s, C z,
    (isOpen_biUnion fun z _ => hUo z).inter ho,
    fun z hz => ⟨hs hz, hKN hz⟩, inter_subset_right,
    s.isCompact_biUnion (fun z _ => hC z), ?_, ?_⟩
  · intro x hx
    obtain ⟨z, _, hxz⟩ := mem_iUnion₂.mp hx
    exact hCN z hxz
  · rintro x ⟨⟨hx, _⟩, hxzero⟩
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨z, hz, hUC z ⟨hxz, hxzero⟩⟩

/-- The finite-dimensional reduction has a compact trapping neighborhood
for the entire actual BGK zero set on any closed finite Mach interval. All
physical-domain, Fredholm and compactness hypotheses are instantiated. -/
theorem exists_compact_borderedBGK_finite_reduction (n : ℕ) {Ma₀ Ma₁ : ℝ}
    (hMa₀ : 1 < Ma₀) (horder : Ma₀ ≤ Ma₁) :
    ∃ V : Submodule ℝ (ConservativeDeviation × ℝ), FiniteDimensional ℝ V ∧
      ∃ N U C : Set (ℝ × ConservativeDeviation), IsOpen N ∧ IsOpen U ∧
        {z | z.1 ∈ Icc Ma₀ Ma₁ ∧ z ∈ ConservativeContinuationDomain n ∧ borderedBGKMap n z = 0} ⊆ U ∧
        U ⊆ N ∧ N ⊆ ConservativeContinuationDomain n ∧
        (∀ z ∈ N, (borderedBGKDerivative n z).range ⊔ V = ⊤) ∧
        IsCompact C ∧ C ⊆ N ∩ {x | V.mkQL (borderedBGKMap n x) = 0} ∧
        U ∩ {x | V.mkQL (borderedBGKMap n x) = 0} ⊆ C := by
  obtain ⟨V, hfinite, N, ho, hKN, hND, hV⟩ :=
    exists_common_borderedBGK_cokernel n hMa₀ horder
  letI := hfinite
  obtain ⟨U, C, hUo, hKU, hUN, hC, hCN, hUC⟩ :=
    exists_compact_borderedBGK_reduced_neighborhood
      (isCompact_borderedBGKZeroSet n hMa₀ horder) (fun z hz => hz.2.2) V ho hKN hND hV
  exact ⟨V, hfinite, N, U, C, ho, hUo, hKU, hUN, hND, hV, hC, hCN, hUC⟩

end BGK

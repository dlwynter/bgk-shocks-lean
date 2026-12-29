module

public import BGK.RegularValueTransfer

/-! # Finite-dimensional C2 charts covering the actual reduced BGK level -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter
open scoped Topology ZeroAtInfty

section LocalParameterization
variable {E F K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

theorem exists_smooth_level_parameterization (f : E → F) {a : E}
    (e : OpenPartialHomeomorph E (F × K)) (ha : a ∈ e.source)
    (hea : e a = (f a, 0)) (hfst : ∀ x, (e x).1 = f x)
    (hc : ContDiffAt ℝ 2 e.symm (f a, 0))
    {N : Set E} (hN : IsOpen N) (haN : a ∈ N) :
    ∃ D : Set K, ∃ U : Set E, IsOpen D ∧ (0 : K) ∈ D ∧ IsOpen U ∧ a ∈ U ∧
      ContDiffOn ℝ 2 (fun k => e.symm (f a, k)) D ∧
      (∀ k ∈ D, e.symm (f a, k) ∈ N ∧ f (e.symm (f a, k)) = f a) ∧
      U ∩ {x | f x = f a} ⊆ (fun k => e.symm (f a, k)) '' D := by
  obtain ⟨S, hS, hcS⟩ := hc.contDiffOn le_rfl (by simp)
  obtain ⟨O, hOS, hO, haO⟩ := mem_nhds_iff.mp hS
  let W : Set (F × K) := O ∩ (e.target ∩ e.symm ⁻¹' N)
  have hWo : IsOpen W := hO.inter (e.isOpen_inter_preimage_symm hN)
  have hWa : (f a, (0 : K)) ∈ W := by
    refine ⟨haO, hea ▸ e.map_source ha, ?_⟩
    change e.symm (f a, 0) ∈ N
    rw [← hea, e.left_inv ha]
    exact haN
  let D : Set K := (fun k => (f a, k)) ⁻¹' W
  let U : Set E := e.source ∩ e ⁻¹' W
  refine ⟨D, U, hWo.preimage (continuous_const.prodMk continuous_id), hWa,
    e.isOpen_inter_preimage hWo, ⟨ha, by change e a ∈ W; rw [hea]; exact hWa⟩, ?_, ?_, ?_⟩
  · exact hcS.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun k hk => hOS hk.1)
  · intro k hk
    refine ⟨hk.2.2, ?_⟩
    rw [← hfst, e.right_inv hk.2.1]
  · rintro x ⟨hx, hfx⟩
    have hx' : e x = (f a, (e x).2) := Prod.ext ((hfst x).trans hfx) rfl
    refine ⟨(e x).2, ?_, ?_⟩
    · change (f a, (e x).2) ∈ W
      rw [← hx']
      exact hx.2
    · change e.symm (f a, (e x).2) = x
      rw [← hx', e.left_inv hx.1]

end LocalParameterization

abbrev BGKReductionCoordinates (V : Submodule ℝ (ConservativeDeviation × ℝ)) :=
  Fin (Module.finrank ℝ V + 1) → ℝ

structure BGKReducedChart (n : ℕ) (V : Submodule ℝ (ConservativeDeviation × ℝ))
    (N : Set (ℝ × ConservativeDeviation)) where
  param : BGKReductionCoordinates V → (ℝ × ConservativeDeviation)
  domain : Set (BGKReductionCoordinates V)
  source : Set (ℝ × ConservativeDeviation)
  open_domain : IsOpen domain
  open_source : IsOpen source
  smooth : ContDiffOn ℝ 2 param domain
  mapsTo : MapsTo param domain N
  level : ∀ k ∈ domain, V.mkQL (borderedBGKMap n (param k)) = 0
  covers : source ∩ {z | V.mkQL (borderedBGKMap n z) = 0} ⊆ param '' domain

attribute [local irreducible] borderedBGKMap borderedBGKDerivative

theorem exists_BGKReducedChart_at {n : ℕ}
    (V : Submodule ℝ (ConservativeDeviation × ℝ)) [FiniteDimensional ℝ V]
    {N : Set (ℝ × ConservativeDeviation)} (hN : IsOpen N)
    (hND : N ⊆ ConservativeContinuationDomain n) {z : ℝ × ConservativeDeviation}
    (hzN : z ∈ N) (hzq : V.mkQL (borderedBGKMap n z) = 0)
    (hV : (borderedBGKDerivative n z).range ⊔ V = ⊤) :
    ∃ c : BGKReducedChart n V N, z ∈ c.source := by
  letI : IsClosed (V : Set (ConservativeDeviation × ℝ)) := V.closed_of_finiteDimensional
  obtain ⟨hfinite, hdim, e, he, hea, hef, hc, _⟩ :=
    exists_borderedBGK_reduction_chart (hND hzN) V hV
  letI := hfinite
  obtain ⟨D, U, hDo, _, hUo, hzU, hcd, hDN, hcover⟩ :=
    exists_smooth_level_parameterization (E := ℝ × ConservativeDeviation)
      (F := (ConservativeDeviation × ℝ) ⧸ V)
      (K := (V.mkQL.comp (fderiv ℝ (borderedBGKMap n) z)).ker)
      (fun x => V.mkQL (borderedBGKMap n x)) e he hea hef hc hN hzN
  let i : BGKReductionCoordinates V ≃L[ℝ]
      (V.mkQL.comp (fderiv ℝ (borderedBGKMap n) z)).ker :=
    ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := BGKReductionCoordinates V)
      (F := (V.mkQL.comp (fderiv ℝ (borderedBGKMap n) z)).ker)
      (by simpa only [BGKReductionCoordinates, Module.finrank_fin_fun] using hdim.symm)
  let g := fun k => e.symm (V.mkQL (borderedBGKMap n z), i k)
  have hci : ContDiff ℝ 2 i := ContinuousLinearEquiv.contDiff (𝕜 := ℝ)
    (E := BGKReductionCoordinates V)
    (F := (V.mkQL.comp (fderiv ℝ (borderedBGKMap n) z)).ker) (n := 2) i
  refine ⟨{
    param := g
    domain := i ⁻¹' D
    source := U
    open_domain := hDo.preimage i.continuous
    open_source := hUo
    smooth := hcd.comp hci.contDiffOn (fun k hk => hk)
    mapsTo := fun k hk => (hDN (i k) hk).1
    level := fun k hk => (hDN (i k) hk).2.trans hzq
    covers := ?_ }, hzU⟩
  intro x hx
  obtain ⟨k, hk, heq⟩ := hcover ⟨hx.1, hx.2.trans hzq.symm⟩
  refine ⟨i.symm k, ?_, ?_⟩
  · change i (i.symm k) ∈ D
    rw [i.apply_symm_apply]
    exact hk
  · simpa only [g, i.apply_symm_apply] using heq

theorem exists_finite_BGKReducedChart_cover {n : ℕ}
    (V : Submodule ℝ (ConservativeDeviation × ℝ)) [FiniteDimensional ℝ V]
    {N C : Set (ℝ × ConservativeDeviation)} (hN : IsOpen N)
    (hND : N ⊆ ConservativeContinuationDomain n) (hC : IsCompact C) (hCN : C ⊆ N)
    (hlevel : ∀ z ∈ C, V.mkQL (borderedBGKMap n z) = 0)
    (hV : ∀ z ∈ N, (borderedBGKDerivative n z).range ⊔ V = ⊤) :
    ∃ s : Finset (BGKReducedChart n V N), C ⊆ ⋃ c ∈ s, c.source := by
  classical
  have hlocal (z : C) := exists_BGKReducedChart_at V hN hND (hCN z.property)
    (hlevel z z.property) (hV z (hCN z.property))
  choose c hc using hlocal
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun z => (c z).source)
    (fun z => (c z).open_source) (by
      intro z hz
      exact mem_iUnion.mpr ⟨⟨z, hz⟩, hc ⟨z, hz⟩⟩)
  refine ⟨s.image c, fun z hz => ?_⟩
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hs hz)
  exact mem_iUnion₂.mpr ⟨c i, Finset.mem_image.mpr ⟨i, hi, rfl⟩, hzi⟩

end BGK

module

public import BGK.BGKCrossingPreparation
public import BGK.LevelSetArcs

/-! # Compact crossing for the actual full-gas BGK equation

The contradiction level is compact and regular by the previously proved
BGK estimates and Sard reduction. Its genuine interval and half-interval
charts are constructed below, and the checked incidence parity theorem
excludes its single boundary point.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter Topology Classical
open scoped ZeroAtInfty

attribute [local irreducible] borderedBGKMap borderedBGKDerivative

theorem exists_physical_borderedBGK_zero (n : ℕ) (Ma : ℝ) (hMa : 1 < Ma) :
    ∃ w : ConservativeDeviation, (Ma, w) ∈ ConservativeContinuationDomain n ∧
      borderedBGKMap n (Ma, w) = 0 := by
  by_contra hno
  have hno' : ∀ w : ConservativeDeviation, (Ma, w) ∈ ConservativeContinuationDomain n →
      borderedBGKMap n (Ma, w) ≠ 0 := by
    intro w hw hz
    exact hno ⟨w, hw, hz⟩
  obtain ⟨a, v, U, ha, haMa, hU, hUD, hcompact, hregular, hstart, hterminal⟩ :=
    exists_compact_regular_BGK_level_of_no_terminal n hMa hno'
  obtain ⟨w, hwU, hwv, hwreg, hwuniq⟩ := hstart
  let Z : Set (ℝ × ConservativeDeviation) :=
    {z | z ∈ U ∧ z.1 ∈ Icc a Ma ∧ borderedBGKMap n z = v}
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp hcompact
  let p : Z := ⟨(a, w), hwU, ⟨le_rfl, haMa.le⟩, hwv⟩
  have hZ (z : ℝ × ConservativeDeviation) (hz : z ∈ Z) : borderedBGKMap n z = v := hz.2.2
  have hcp : ∃ c : CompactIntervalArc Z, c.map c.left = p ∧ c.closedRange ∈ 𝓝 p := by
    have hc : ContDiffAt ℝ 2 (borderedBGKMap n) (a, w) :=
      (contDiffAt_borderedBGKMap (hUD hwU)).of_le (by simp)
    have hd := hc.differentiableAt (by norm_num)
    have hstrict := hc.hasStrictFDerivAt' hd.hasFDerivAt (by norm_num)
    have hpart : ((fderiv ℝ (borderedBGKMap n) (a, w)).comp
        (ContinuousLinearMap.inr ℝ ℝ ConservativeDeviation)).IsInvertible := by
      rw [borderedBGKDerivative_eq_total_inr (hUD hwU)]
      exact hwreg
    let φ := hstrict.implicitFunctionDataOfProdDomain hpart
    let e := φ.toOpenPartialHomeomorph
    have hp : (p : ℝ × ConservativeDeviation) ∈ e.source := by
      have hh := φ.pt_mem_toOpenPartialHomeomorph_source
      have hpt : φ.pt = (a, w) := HasStrictFDerivAt.pt_implicitFunctionDataOfProdDomain _ _
      rw [hpt] at hh
      exact hh
    have he (z : ℝ × ConservativeDeviation) : e z = (borderedBGKMap n z, z.1) := by
      rw [ImplicitFunctionData.toOpenPartialHomeomorph_apply]
      simp only [φ, HasStrictFDerivAt.leftFun_implicitFunctionDataOfProdDomain,
        HasStrictFDerivAt.rightFun_implicitFunctionDataOfProdDomain]
    have hep : e p = (v, a) := by rw [he]; exact Prod.ext hwv rfl
    have htarget : (v, a) ∈ e.target := hep ▸ e.map_source hp
    have hinv : e.symm (v, a) = (p : ℝ × ConservativeDeviation) := hep ▸ e.left_inv hp
    have hg : Tendsto (fun t : ℝ => e.symm (v, t)) (𝓝 a)
        (𝓝 (p : ℝ × ConservativeDeviation)) := by
      have hpair : ContinuousAt (fun t : ℝ => (v, t)) a :=
        continuousAt_const.prodMk continuousAt_id
      have hcomp : ContinuousAt (fun t : ℝ => e.symm (v, t)) a :=
        (e.continuousAt_symm htarget).comp hpair
      have htend := hcomp.tendsto
      rw [hinv] at htend
      exact htend
    have ht : ∀ᶠ t : ℝ in 𝓝 a, (v, t) ∈ e.target :=
      (e.open_target.preimage (continuous_const.prodMk continuous_id)).mem_nhds htarget
    have hnear : ∀ᶠ t : ℝ in 𝓝 a,
        (v, t) ∈ e.target ∧ (a ≤ t → e.symm (v, t) ∈ Z) := by
      filter_upwards [ht, hg.eventually (hU.mem_nhds hwU),
        isOpen_Iio.mem_nhds haMa] with t htt htU htMa
      refine ⟨htt, fun hat => ?_⟩
      have heq := e.right_inv htt
      rw [he] at heq
      have hparam : (e.symm (v, t)).1 = t := congrArg Prod.snd heq
      have hvalue : borderedBGKMap n (e.symm (v, t)) = v := congrArg Prod.fst heq
      exact ⟨htU, by change (e.symm (v, t)).1 ∈ Icc a Ma; rw [hparam]; exact ⟨hat, htMa.le⟩,
        hvalue⟩
    exact exists_initial_level_arc p hZ e he hp (fun z hz => hz.2.1.1) hnear
  obtain ⟨cp, hcp0, hcpN⟩ := hcp
  apply no_single_boundary_compact_interval_atlas p cp hcp0 hcpN
  intro z hzp
  have hzU : (z : ℝ × ConservativeDeviation) ∈ U := z.property.1
  have hzv := z.property.2.2
  have hza : a < (z : ℝ × ConservativeDeviation).1 := by
    apply lt_of_le_of_ne z.property.2.1.1
    intro heq
    apply hzp
    apply Subtype.ext
    have hzparam : (z : ℝ × ConservativeDeviation).1 = a := heq.symm
    have hzu : (z : ℝ × ConservativeDeviation) = (a, (z : ℝ × ConservativeDeviation).2) :=
      Prod.ext hzparam rfl
    have hw := hwuniq (z : ℝ × ConservativeDeviation).2 (hzu ▸ hzU) (hzu ▸ hzv)
    exact Prod.ext hzparam hw
  have hzMa : (z : ℝ × ConservativeDeviation).1 < Ma := by
    apply lt_of_le_of_ne z.property.2.1.2
    intro heq
    have hzu : (z : ℝ × ConservativeDeviation) = (Ma, (z : ℝ × ConservativeDeviation).2) :=
      Prod.ext heq rfl
    exact hterminal (z : ℝ × ConservativeDeviation).2 (hzu ▸ hzU) (hzu ▸ hzv)
  have hzD := hUD hzU
  obtain ⟨hs, hdim⟩ := hregular z hzU z.property.2.1 hzv
  have hc : ContDiffAt ℝ 2 (borderedBGKMap n) z :=
    (contDiffAt_borderedBGKMap hzD).of_le (by simp)
  obtain ⟨e, hze, hef⟩ := exists_real_fredholm_level_chart hc
    (hc.differentiableAt (by norm_num)).hasFDerivAt
    (borderedBGKTotalDerivative_isFredholm hzD) hs hdim
  have hez : e z = (v, (e z).2) := Prod.ext ((hef z).trans hzv) rfl
  have htarget : (v, (e z).2) ∈ e.target := hez ▸ e.map_source hze
  have hinv : e.symm (v, (e z).2) = (z : ℝ × ConservativeDeviation) := hez ▸ e.left_inv hze
  have hg : Tendsto (fun t : ℝ => e.symm (v, t)) (𝓝 (e z).2)
      (𝓝 (z : ℝ × ConservativeDeviation)) := by
    have hpair : ContinuousAt (fun t : ℝ => (v, t)) (e z).2 :=
      continuousAt_const.prodMk continuousAt_id
    have hcomp : ContinuousAt (fun t : ℝ => e.symm (v, t)) (e z).2 :=
      (e.continuousAt_symm htarget).comp hpair
    have htend := hcomp.tendsto
    rw [hinv] at htend
    exact htend
  have ht : ∀ᶠ t : ℝ in 𝓝 (e z).2, (v, t) ∈ e.target :=
    (e.open_target.preimage (continuous_const.prodMk continuous_id)).mem_nhds htarget
  have hslab : {q : ℝ × ConservativeDeviation | q.1 ∈ Ioo a Ma} ∈ 𝓝 (z : ℝ × ConservativeDeviation) :=
    (isOpen_Ioo.preimage continuous_fst).mem_nhds ⟨hza, hzMa⟩
  apply exists_interior_level_arc z hZ e hef hze
  filter_upwards [ht, hg.eventually (hU.mem_nhds hzU), hg.eventually hslab] with t htt htU htM
  refine ⟨htt, htU, ⟨htM.1.le, htM.2.le⟩, ?_⟩
  exact (hef (e.symm (v, t))).symm.trans (congrArg Prod.fst (e.right_inv htt))

end BGK

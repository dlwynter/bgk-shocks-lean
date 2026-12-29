module

public import BGK.BGKRegularValues
public import BGK.WeakPerturbedStart

/-! # Actual BGK preparation of the compact crossing contradiction

Under absence of a terminal shock, all analytic hypotheses are instantiated
to produce a compact regular level with exactly one regular initial point
and no terminal points. Excluding such a compact one-dimensional level by
boundary parity is a separate topological obligation.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter
open scoped Topology ZeroAtInfty

attribute [local irreducible] borderedBGKMap borderedBGKDerivative

/-- The complete BGK-specific analytic preparation for the crossing
argument. No Fredholm, compactness, regular-value or weak-uniqueness
hypothesis is left unproved here. The terminal absence assumption is the
contradiction hypothesis, not a continuation axiom. -/
theorem exists_compact_regular_BGK_level_of_no_terminal (n : ℕ) {Ma₁ : ℝ}
    (hMa₁ : 1 < Ma₁)
    (hno : ∀ w : ConservativeDeviation, (Ma₁, w) ∈ ConservativeContinuationDomain n →
      borderedBGKMap n (Ma₁, w) ≠ 0) :
    ∃ Ma₀ : ℝ, ∃ v : ConservativeDeviation × ℝ,
      ∃ U : Set (ℝ × ConservativeDeviation),
        1 < Ma₀ ∧ Ma₀ < Ma₁ ∧ IsOpen U ∧ U ⊆ ConservativeContinuationDomain n ∧
        IsCompact {z | z ∈ U ∧ z.1 ∈ Icc Ma₀ Ma₁ ∧ borderedBGKMap n z = v} ∧
        (∀ z ∈ U, z.1 ∈ Icc Ma₀ Ma₁ → borderedBGKMap n z = v →
          Function.Surjective (fderiv ℝ (borderedBGKMap n) z) ∧
            Module.finrank ℝ (fderiv ℝ (borderedBGKMap n) z).ker = 1) ∧
        (∃ w : ConservativeDeviation, (Ma₀, w) ∈ U ∧ borderedBGKMap n (Ma₀, w) = v ∧
          (borderedBGKDerivative n (Ma₀, w)).IsInvertible ∧
          ∀ u : ConservativeDeviation, (Ma₀, u) ∈ U →
            borderedBGKMap n (Ma₀, u) = v → u = w) ∧
        (∀ w : ConservativeDeviation, (Ma₁, w) ∈ U → borderedBGKMap n (Ma₁, w) ≠ v) := by
  obtain ⟨δ, hδ, hweak⟩ := exists_uniform_weak_bordered_unique_regular n
  let Ma₀ := 1 + min δ (Ma₁ - 1) / 2
  have hp : 0 < min δ (Ma₁ - 1) := lt_min hδ (sub_pos.mpr hMa₁)
  have hleft := min_le_left δ (Ma₁ - 1)
  have hright := min_le_right δ (Ma₁ - 1)
  have hMa₀ : 1 < Ma₀ := by dsimp [Ma₀]; linarith
  have hweakMa : Ma₀ < 1 + δ := by dsimp [Ma₀]; linarith
  have horder : Ma₀ < Ma₁ := by dsimp [Ma₀]; linarith
  obtain ⟨w₀, hw₀, hzw₀, ⟨L, hL⟩, huniq⟩ := hweak Ma₀ hMa₀ hweakMa
  obtain ⟨V, hfinite, N, U, C, hN, hU, hKU, hUN, hND, hV, hC, hCN, hUC⟩ :=
    exists_compact_borderedBGK_finite_reduction n hMa₀ horder.le
  letI := hfinite
  have hCD : C ⊆ ConservativeContinuationDomain n := fun z hz => hND (hCN hz).1
  have hwU : (Ma₀, w₀) ∈ U := hKU ⟨⟨le_rfl, horder.le⟩, hw₀, hzw₀⟩
  obtain ⟨εs, hεs, hstart⟩ := exists_unique_regular_perturbed_start hw₀ hzw₀ L hL huniq
    V hU hwU hC hCD hUC
  obtain ⟨εe, hεe, hend⟩ := exists_borderedBGK_terminal_perturbation_gap hC hCD hno
  obtain ⟨εt, hεt, htrap⟩ := exists_borderedBGK_perturbation_radius hC hCD hU hKU
  obtain ⟨v, hvV, hsmall, hregular⟩ := exists_small_regular_borderedBGK_value V hN hND hC
    (fun z hz => (hCN hz).1) (fun z hz => (hCN hz).2) hV
    (lt_min hεs (lt_min hεe hεt))
  have hvs : ‖v‖ < εs := hsmall.trans_le (min_le_left _ _)
  have hve : ‖v‖ < εe := hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hvt : ‖v‖ < εt := hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hvq : V.mkQL v = 0 := by
    change v ∈ V.mkQ.ker
    rw [V.ker_mkQ]
    exact hvV
  have htoC {z : ℝ × ConservativeDeviation} (hz : z ∈ U)
      (hval : borderedBGKMap n z = v) : z ∈ C :=
    hUC ⟨hz, by change V.mkQL (borderedBGKMap n z) = 0; rw [hval]; exact hvq⟩
  have htoU {z : ℝ × ConservativeDeviation} (hz : z ∈ C)
      (hm : z.1 ∈ Icc Ma₀ Ma₁) (hval : borderedBGKMap n z = v) : z ∈ U :=
    htrap z hz hm (by simpa only [hval] using hvt)
  have heq : borderedBGKPerturbedZeroSet n Ma₀ Ma₁ C v =
      {z | z ∈ U ∧ z.1 ∈ Icc Ma₀ Ma₁ ∧ borderedBGKMap n z = v} := by
    ext z
    exact ⟨fun hz => ⟨htoU hz.1 hz.2.1 hz.2.2, hz.2⟩,
      fun hz => ⟨htoC hz.1 hz.2.2, hz.2⟩⟩
  obtain ⟨w, hwC, hwv, hwreg, hwuniq⟩ := hstart v hvV hvs
  refine ⟨Ma₀, v, U, hMa₀, horder, hU, hUN.trans hND,
    heq ▸ isCompact_borderedBGKPerturbedZeroSet hC hCD v, ?_, ?_, ?_⟩
  · intro z hz _ hval
    have hs := hregular z (htoC hz hval) hval
    exact ⟨hs, borderedBGKTotalDerivative_kernel_dim_one (hND (hUN hz)) hs⟩
  · exact ⟨w, htoU hwC ⟨le_rfl, horder.le⟩ hwv, hwv, hwreg,
      fun u hu huv => hwuniq u (htoC hu huv) huv⟩
  · intro w hwU hwval
    have hh := hend (Ma₁, w) (htoC hwU hwval) rfl
    rw [hwval] at hh
    exact (not_lt_of_ge hh) hve

end BGK

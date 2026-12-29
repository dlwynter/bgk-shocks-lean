module

public import BGK.WeakBorderedUniqueStart
public import Mathlib.Analysis.Normed.Operator.Fredholm.Open
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # A common finite-dimensional cokernel space near a compact Fredholm set -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology ZeroAtInfty

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem range_sup_of_fredholm_restriction {T₀ T : E →L[ℝ] F}
    (pkg : T₀.FredholmPackage)
    (hi : (pkg.decCodom.proj.comp (T.comp pkg.decDom.X₁.subtypeL)).IsInvertible) :
    T.range ⊔ pkg.decCodom.X₀ = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨x, hx⟩ := hi.surjective (pkg.decCodom.proj y)
  change pkg.decCodom.proj (T (x : E)) = pkg.decCodom.proj y at hx
  have hker : y - T (x : E) ∈ pkg.decCodom.X₀ := by
    apply (Submodule.projectionOntoL_apply_eq_zero_iff pkg.decCodom.isTopCompl).mp
    change pkg.decCodom.proj (y - T (x : E)) = 0
    rw [map_sub, hx, sub_self]
  exact Submodule.mem_sup.mpr ⟨T x, ⟨x, rfl⟩, y - T x, hker, add_sub_cancel _ _⟩

theorem exists_finite_cokernel_neighborhood {T₀ : E →L[ℝ] F} (hT : T₀.IsFredholm) :
    ∃ V : Submodule ℝ F, FiniteDimensional ℝ V ∧
      ∀ᶠ T : E →L[ℝ] F in 𝓝 T₀, T.range ⊔ V = ⊤ := by
  obtain ⟨pkg⟩ := hT.nonempty_fredholmPackage
  refine ⟨pkg.decCodom.X₀, pkg.decCodom.finite_X₀, ?_⟩
  filter_upwards [pkg.eventually_nhds_isInvertible] with T hT
  exact range_sup_of_fredholm_restriction pkg hT

/-- Compactness makes one finite-dimensional target space suffice for every
nearby derivative. Neither surjectivity nor invertibility of the original
derivatives is assumed along the compact set. -/
theorem exists_common_finite_cokernel {Z : Type*} [TopologicalSpace Z]
    (L : Z → E →L[ℝ] F) {K : Set Z} (hK : IsCompact K)
    (hcont : ∀ z ∈ K, ContinuousAt L z) (hFred : ∀ z ∈ K, (L z).IsFredholm) :
    ∃ V : Submodule ℝ F, FiniteDimensional ℝ V ∧
      ∃ N : Set Z, IsOpen N ∧ K ⊆ N ∧ ∀ z ∈ N, (L z).range ⊔ V = ⊤ := by
  classical
  have hlocal (z : K) : ∃ V : Submodule ℝ F, FiniteDimensional ℝ V ∧
      ∃ U : Set Z, IsOpen U ∧ (z : Z) ∈ U ∧ ∀ y ∈ U, (L y).range ⊔ V = ⊤ := by
    obtain ⟨V, hV, he⟩ := exists_finite_cokernel_neighborhood (hFred z z.property)
    obtain ⟨U, hU, ho, hz⟩ := mem_nhds_iff.mp ((hcont z z.property).eventually he)
    exact ⟨V, hV, U, ho, hz, hU⟩
  choose V hV U hUopen hUmem hU using hlocal
  letI : ∀ z : K, FiniteDimensional ℝ (V z) := hV
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hUopen (by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hz⟩, hUmem ⟨z,hz⟩⟩)
  refine ⟨s.sup V, inferInstance, ⋃ z ∈ s, U z, isOpen_biUnion (fun z _ => hUopen z), hs, ?_⟩
  intro y hy
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp hy
  apply top_unique
  rw [← hU z y hyz]
  exact sup_le_sup_left (Finset.le_sup hz) _

/-- The common finite-dimensional cokernel construction instantiated with
the actual bordered BGK derivative near its complete finite-Mach zero set. -/
theorem exists_common_borderedBGK_cokernel (n : ℕ) {Ma₀ Ma₁ : ℝ}
    (hMa₀ : 1 < Ma₀) (horder : Ma₀ ≤ Ma₁) :
    ∃ V : Submodule ℝ (ConservativeDeviation × ℝ), FiniteDimensional ℝ V ∧
      ∃ N : Set (ℝ × ConservativeDeviation), IsOpen N ∧
        {z | z.1 ∈ Icc Ma₀ Ma₁ ∧ z ∈ ConservativeContinuationDomain n ∧ borderedBGKMap n z = 0} ⊆ N ∧
        N ⊆ ConservativeContinuationDomain n ∧
        ∀ z ∈ N, (borderedBGKDerivative n z).range ⊔ V = ⊤ := by
  obtain ⟨V, hV, N, ho, hKN, hN⟩ := exists_common_finite_cokernel (borderedBGKDerivative n)
    (isCompact_borderedBGKZeroSet n hMa₀ horder)
    (fun z hz => (continuousOn_borderedBGKDerivative n).continuousAt
      ((isOpen_conservativeContinuationDomain n).mem_nhds hz.2.1))
    (fun z hz => borderedBGKDerivative_isFredholm hz.2.1)
  exact ⟨V, hV, N ∩ ConservativeContinuationDomain n,
    ho.inter (isOpen_conservativeContinuationDomain n), fun z hz => ⟨hKN hz, hz.2.1⟩,
    inter_subset_right, fun z hz => hN z hz.1⟩

end BGK

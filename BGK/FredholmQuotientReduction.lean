module

public import BGK.CompactFredholmReduction

/-! # Surjective finite-codimensional reductions and their dimensions -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology ZeroAtInfty

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem quotient_comp_surjective_of_range_sup (T : E →L[ℝ] F) (V : Submodule ℝ F)
    (h : T.range ⊔ V = ⊤) : Function.Surjective (V.mkQL.comp T) := by
  intro q
  obtain ⟨y, rfl⟩ := V.mkQ_surjective q
  have hy : y ∈ T.range ⊔ V := h.symm ▸ Submodule.mem_top
  obtain ⟨u, ⟨x, hx⟩, v, hv, he⟩ := Submodule.mem_sup.mp hy
  refine ⟨x, ?_⟩
  change V.mkQ (T x) = V.mkQ y
  have hv0 : V.mkQ v = 0 := by
    change v ∈ V.mkQ.ker
    rw [V.ker_mkQ]
    exact hv
  rw [← he, ← hx, map_add, hv0, add_zero]
  rfl

theorem quotient_reduction_fredholm_dimension (T : E →L[ℝ] F) (hT : T.IsFredholm)
    (hindex : T.index = 0) (V : Submodule ℝ F) [FiniteDimensional ℝ V]
    (h : T.range ⊔ V = ⊤) :
    (V.mkQL.comp T).IsFredholm ∧ Function.Surjective (V.mkQL.comp T) ∧
      Module.finrank ℝ (V.mkQL.comp T).ker = Module.finrank ℝ V := by
  letI : IsClosed (V : Set F) := V.closed_of_finiteDimensional
  have hV := V.isFredholm_mkQL (Submodule.ClosedComplemented.of_finiteDimensional V)
  have hs := quotient_comp_surjective_of_range_sup T V h
  refine ⟨hV.comp hT, hs, ?_⟩
  have he := hV.index_comp hT
  rw [hindex, add_zero, Submodule.toLinearMap_mkQL, LinearMap.index_mkQ,
    LinearMap.index_of_surjective hs] at he
  exact_mod_cast he

/-- Quotienting the actual bordered target by the common finite-dimensional
space produces surjective Fredholm fibre derivatives with kernel dimension
exactly the dimension of that finite-dimensional target space. -/
theorem borderedBGK_quotient_reduction {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n)
    (V : Submodule ℝ (ConservativeDeviation × ℝ)) [FiniteDimensional ℝ V]
    (h : (borderedBGKDerivative n z).range ⊔ V = ⊤) :
    (V.mkQL.comp (borderedBGKDerivative n z)).IsFredholm ∧
      Function.Surjective (V.mkQL.comp (borderedBGKDerivative n z)) ∧
      Module.finrank ℝ (V.mkQL.comp (borderedBGKDerivative n z)).ker = Module.finrank ℝ V :=
  quotient_reduction_fredholm_dimension _ (borderedBGKDerivative_isFredholm hz)
    (borderedBGKDerivative_index_zero hz) V h

end BGK

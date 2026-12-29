module

public import BGK.FredholmQuotientReduction
public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # The parameter direction in finite-dimensional Fredholm reduction -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter
open scoped Topology ZeroAtInfty

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem isFredholm_snd_real : (ContinuousLinearMap.snd ℝ ℝ E).IsFredholm := by
  convert (isFredholm_fst_real E).comp (ContinuousLinearEquiv.prodComm ℝ ℝ E).isFredholm using 1
  rfl

theorem index_snd_real : (ContinuousLinearMap.snd ℝ ℝ E).index = 1 := by
  rw [LinearMap.index_of_surjective (show Function.Surjective
    (ContinuousLinearMap.snd ℝ ℝ E) from fun y => ⟨(0, y), rfl⟩)]
  change (Module.finrank ℝ (LinearMap.snd ℝ ℝ E).ker : ℤ) = 1
  rw [LinearMap.ker_snd, LinearMap.finrank_range_of_inj LinearMap.inl_injective]
  simp

theorem isFredholm_inr_real : (ContinuousLinearMap.inr ℝ ℝ E).IsFredholm := by
  apply (isFredholm_snd_real (E := E)).comp_iff_right.mp
  simpa using (ContinuousLinearEquiv.refl ℝ E).isFredholm

theorem index_inr_real : (ContinuousLinearMap.inr ℝ ℝ E).index = -1 := by
  have h := (isFredholm_snd_real (E := E)).index_comp (isFredholm_inr_real (E := E))
  have hzero : ((ContinuousLinearMap.snd ℝ ℝ E).comp
      (ContinuousLinearMap.inr ℝ ℝ E)).index = 0 := by
    exact LinearMap.index_of_bijective Function.bijective_id
  rw [hzero, index_snd_real] at h
  omega

theorem borderedBGKDerivative_eq_total_inr {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) :
    (fderiv ℝ (borderedBGKMap n) z).comp
      (ContinuousLinearMap.inr ℝ ℝ ConservativeDeviation) = borderedBGKDerivative n z := by
  rw [borderedBGKDerivative_eq_total hz]
  rfl

theorem borderedBGKTotalDerivative_isFredholm {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) :
    (fderiv ℝ (borderedBGKMap n) z).IsFredholm := by
  apply (isFredholm_inr_real (E := ConservativeDeviation)).comp_iff_left.mp
  rw [borderedBGKDerivative_eq_total_inr hz]
  exact borderedBGKDerivative_isFredholm hz

theorem borderedBGKTotalDerivative_index_one {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) :
    (fderiv ℝ (borderedBGKMap n) z).index = 1 := by
  have he := (borderedBGKTotalDerivative_isFredholm hz).index_comp
    (isFredholm_inr_real (E := ConservativeDeviation))
  rw [borderedBGKDerivative_eq_total_inr hz, borderedBGKDerivative_index_zero hz,
    index_inr_real] at he
  omega

theorem borderedBGKTotalDerivative_kernel_dim_one {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n)
    (hs : Function.Surjective (fderiv ℝ (borderedBGKMap n) z)) :
    Module.finrank ℝ (fderiv ℝ (borderedBGKMap n) z).ker = 1 := by
  have he := borderedBGKTotalDerivative_index_one hz
  rw [LinearMap.index_of_surjective hs] at he
  exact_mod_cast he

/-- Adding a genuine parameter to a surjective Fredholm fibre derivative
adds exactly one to the dimension of the kernel. -/
theorem parameter_reduction_fredholm_dimension (T : (ℝ × E) →L[ℝ] F)
    (hFred : (T.comp (ContinuousLinearMap.inr ℝ ℝ E)).IsFredholm)
    (hs : Function.Surjective (T.comp (ContinuousLinearMap.inr ℝ ℝ E))) :
    T.IsFredholm ∧ Function.Surjective T ∧
      Module.finrank ℝ T.ker =
        Module.finrank ℝ (T.comp (ContinuousLinearMap.inr ℝ ℝ E)).ker + 1 := by
  have hT := (isFredholm_inr_real (E := E)).comp_iff_left.mp hFred
  have hsurj : Function.Surjective T := by
    intro y
    obtain ⟨x, hx⟩ := hs y
    exact ⟨(0, x), hx⟩
  refine ⟨hT, hsurj, ?_⟩
  have he := hT.index_comp (isFredholm_inr_real (E := E))
  rw [index_inr_real, LinearMap.index_of_surjective hs,
    LinearMap.index_of_surjective hsurj] at he
  omega

/-- The total quotient derivative of the actual BGK map is onto and has
finite kernel of dimension `dim V + 1`. -/
theorem borderedBGK_total_quotient_reduction {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n)
    (V : Submodule ℝ (ConservativeDeviation × ℝ)) [FiniteDimensional ℝ V]
    (h : (borderedBGKDerivative n z).range ⊔ V = ⊤) :
    (V.mkQL.comp (fderiv ℝ (borderedBGKMap n) z)).IsFredholm ∧
      Function.Surjective (V.mkQL.comp (fderiv ℝ (borderedBGKMap n) z)) ∧
      Module.finrank ℝ (V.mkQL.comp (fderiv ℝ (borderedBGKMap n) z)).ker =
        Module.finrank ℝ V + 1 := by
  letI : IsClosed (V : Set (ConservativeDeviation × ℝ)) := V.closed_of_finiteDimensional
  obtain ⟨hF, hs, hd⟩ := borderedBGK_quotient_reduction hz V h
  have he : (V.mkQL.comp (fderiv ℝ (borderedBGKMap n) z)).comp
      (ContinuousLinearMap.inr ℝ ℝ ConservativeDeviation) =
      V.mkQL.comp (borderedBGKDerivative n z) := by
    rw [borderedBGKDerivative_eq_total hz, ContinuousLinearMap.comp_assoc]
    rfl
  obtain ⟨hF', hs', hd'⟩ := parameter_reduction_fredholm_dimension
    (E := ConservativeDeviation) (F := (ConservativeDeviation × ℝ) ⧸ V)
    (V.mkQL.comp (fderiv ℝ (borderedBGKMap n) z)) (he.symm ▸ hF) (he.symm ▸ hs)
  have hd'' : Module.finrank ℝ
      ((V.mkQL.comp (fderiv ℝ (borderedBGKMap n) z)).comp
        (ContinuousLinearMap.inr ℝ ℝ ConservativeDeviation)).ker = Module.finrank ℝ V :=
    (congrArg (fun L : ConservativeDeviation →L[ℝ] ((ConservativeDeviation × ℝ) ⧸ V) =>
      Module.finrank ℝ L.ker) he).trans hd
  exact ⟨hF', hs', hd'.trans (congrArg (fun d : ℕ => d + 1) hd'')⟩

end BGK

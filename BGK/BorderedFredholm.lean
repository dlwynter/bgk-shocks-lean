module

public import BGK.ConservativeFredholm
public import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Fredholmness and constant index of the actual phase-bordered BGK derivative -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter
open scoped Topology ZeroAtInfty

theorem isFredholm_fst_real (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] :
    (ContinuousLinearMap.fst ℝ E ℝ).IsFredholm := by
  let P := ContinuousLinearMap.fst ℝ E ℝ
  let I := ContinuousLinearMap.inl ℝ E ℝ
  apply isFredholm_of_compact_parametrix P I
  · have he : ContinuousLinearMap.id ℝ (E × ℝ) - I.comp P =
        (ContinuousLinearMap.inr ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E ℝ) := by
      apply ContinuousLinearMap.ext
      intro x
      change x - (x.1, 0) = (0, x.2)
      exact Prod.ext (sub_self x.1) (sub_zero x.2)
    rw [he]
    have h : IsCompactOperator (id : ℝ → ℝ) :=
      (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).mpr inferInstance
    exact (h.comp_clm (ContinuousLinearMap.snd ℝ E ℝ)).clm_comp (ContinuousLinearMap.inr ℝ E ℝ)
  · have he : ContinuousLinearMap.id ℝ E - P.comp I = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      change x - x = 0
      exact sub_self x
    rw [he]
    exact isCompactOperator_zero

/-- The derivative is the actual fiber Frechet derivative on the original
continuous C₀ space, including the physical phase row. No zero equation,
smallness, profile differentiability or branch invertibility is assumed. -/
theorem borderedBGKDerivative_isFredholm {n : ℕ}
    {z : ℝ × ConservativeDeviation} (hz : z ∈ ConservativeContinuationDomain n) :
    (borderedBGKDerivative n z).IsFredholm :=
  (isFredholm_fst_real ConservativeDeviation).comp_iff_right.mp
    (conservativeMomentDerivativeC0_isFredholm hz)

theorem borderedBGKDerivative_eventually_index_eq {n : ℕ}
    {z : ℝ × ConservativeDeviation} (hz : z ∈ ConservativeContinuationDomain n) :
    ∀ᶠ w in 𝓝 z, (borderedBGKDerivative n w).index = (borderedBGKDerivative n z).index := by
  have hc := (continuousOn_borderedBGKDerivative n).continuousAt
    ((isOpen_conservativeContinuationDomain n).mem_nhds hz)
  exact hc.eventually (borderedBGKDerivative_isFredholm hz).eventually_nhds_index_eq

theorem continuousOn_borderedBGKDerivative_index (n : ℕ) :
    ContinuousOn (fun z => (borderedBGKDerivative n z).index) (ConservativeContinuationDomain n) := by
  intro z hz
  exact ((borderedBGKDerivative_isFredholm hz).index_continuousAt.comp
    ((continuousOn_borderedBGKDerivative n).continuousAt
      ((isOpen_conservativeContinuationDomain n).mem_nhds hz))).continuousWithinAt

/-- The actual bordered index is the same throughout the physical domain.
Its value will be fixed by a separately proved regular weak starting point. -/
theorem borderedBGKDerivative_index_eq {n : ℕ}
    {z w : ℝ × ConservativeDeviation} (hz : z ∈ ConservativeContinuationDomain n)
    (hw : w ∈ ConservativeContinuationDomain n) :
    (borderedBGKDerivative n z).index = (borderedBGKDerivative n w).index :=
  (isConnected_conservativeContinuationDomain n).isPreconnected.constant
    (continuousOn_borderedBGKDerivative_index n) hz hw

end BGK

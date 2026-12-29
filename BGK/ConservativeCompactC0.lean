module

public import BGK.ConservativeLinearizationBCF

/-! # Compact remainder transfer to the original continuous C₀ space -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter
open scoped Topology ZeroAtInfty BoundedContinuousFunction

theorem isCompactOperator_C0_commutator_of_realization
    (A : ConservativeDeviation →L[ℝ] ConservativeDeviation)
    (T : ConservativePath →L[ℝ] ConservativePath)
    (hreal : conservativeC0Embedding.toContinuousLinearMap.comp A = T.comp conservativeC0Embedding.toContinuousLinearMap)
    (χ : ScalarPath)
    (hc : IsCompactOperator ((scalarMultiplyConservativePathL χ).comp T - T.comp (scalarMultiplyConservativePathL χ))) :
    IsCompactOperator ((scalarMultiplyC0L χ).comp A - A.comp (scalarMultiplyC0L χ)) := by
  apply isCompactOperator_of_isometric_comp conservativeC0Embedding
  have hr (v : ConservativeDeviation) : conservativeC0Embedding (A v) = T (conservativeC0Embedding v) :=
    congrArg (fun L : ConservativeDeviation →L[ℝ] ConservativePath => L v) hreal
  have hm (v : ConservativeDeviation) : conservativeC0Embedding (scalarMultiplyC0L χ v) =
      scalarMultiplyConservativePathL χ (conservativeC0Embedding v) :=
    congrArg (fun L : ConservativeDeviation →L[ℝ] ConservativePath => L v) (scalarMultiplyC0L_embedded χ)
  have he : conservativeC0Embedding.toContinuousLinearMap.comp
      ((scalarMultiplyC0L χ).comp A - A.comp (scalarMultiplyC0L χ)) =
      ((scalarMultiplyConservativePathL χ).comp T - T.comp (scalarMultiplyConservativePathL χ)).comp
        conservativeC0Embedding.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    change conservativeC0Embedding (scalarMultiplyC0L χ (A v) - A (scalarMultiplyC0L χ v)) = _
    rw [map_sub, hm, hr, hr, hm]
    rfl
  rw [he]
  exact hc.comp_clm conservativeC0Embedding.toContinuousLinearMap

theorem isCompactOperator_C0_freezing_of_realization
    (A B : ConservativeDeviation →L[ℝ] ConservativeDeviation)
    (T V : ConservativePath →L[ℝ] ConservativePath)
    (hA : conservativeC0Embedding.toContinuousLinearMap.comp A = T.comp conservativeC0Embedding.toContinuousLinearMap)
    (hB : conservativeC0Embedding.toContinuousLinearMap.comp B = V.comp conservativeC0Embedding.toContinuousLinearMap)
    (χ : ScalarPath)
    (hc : IsCompactOperator ((T - V).comp (scalarMultiplyConservativePathL χ))) :
    IsCompactOperator ((A - B).comp (scalarMultiplyC0L χ)) := by
  apply isCompactOperator_of_isometric_comp conservativeC0Embedding
  have hrA (v : ConservativeDeviation) : conservativeC0Embedding (A v) = T (conservativeC0Embedding v) :=
    congrArg (fun L : ConservativeDeviation →L[ℝ] ConservativePath => L v) hA
  have hrB (v : ConservativeDeviation) : conservativeC0Embedding (B v) = V (conservativeC0Embedding v) :=
    congrArg (fun L : ConservativeDeviation →L[ℝ] ConservativePath => L v) hB
  have he : conservativeC0Embedding.toContinuousLinearMap.comp ((A - B).comp (scalarMultiplyC0L χ)) =
      ((T - V).comp (scalarMultiplyConservativePathL χ)).comp conservativeC0Embedding.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    change conservativeC0Embedding (A (scalarMultiplyC0L χ v) - B (scalarMultiplyC0L χ v)) = _
    rw [map_sub, hrA, hrB]
    rfl
  rw [he]
  exact hc.comp_clm conservativeC0Embedding.toContinuousLinearMap

/-- The actual C₀ moment derivative has compact commutators with every
bounded continuous scalar cutoff having finite limits at the two ends. -/
theorem conservativeMomentDerivativeC0_commutator_compact {n : ℕ}
    {z : ℝ × ConservativeDeviation} (hz : z ∈ ConservativeContinuationDomain n)
    (χ : ScalarPath) {a b : ℝ} (hl : Tendsto χ atBot (𝓝 a)) (hr : Tendsto χ atTop (𝓝 b)) :
    IsCompactOperator ((scalarMultiplyC0L χ).comp (conservativeMomentDerivativeC0 n z) -
      (conservativeMomentDerivativeC0 n z).comp (scalarMultiplyC0L χ)) := by
  obtain ⟨κ, hκ, hA⟩ := exists_continuationGaussianBand hz
  rw [continuationFluxPath_eq_chart hz] at hA
  apply isCompactOperator_C0_commutator_of_realization _ _
    (conservativeMomentDerivativeC0_embedded hκ hz hA) χ
  exact isCompactOperator_conservativeMomentDerivativeBCF_commutator hκ
    (conservativeStatePath_density_floor hz) hA χ hl hr

end BGK

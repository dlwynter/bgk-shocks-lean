module

public import BGK.FluxConvolutionC0

/-! # Endpoint isomorphisms with all actual nonsonic hypotheses discharged -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter
open scoped Topology ZeroAtInfty BoundedContinuousFunction

/-- At any physical nonsonic state with nonzero mass flux, the actual
longitudinal BGK derivative is an isomorphism on the original C₀ space. -/
theorem exists_nonsonicPhysicalFluxC0_isomorphism (n : ℕ) {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hj : b.2.1 ≠ 0)
    (hY : fluxEnergyY n b ≠ 0) :
    ∃ (κ : ℝ) (hκ : 0 < κ),
      constantFluxPath b.1 b.2.1 b.2.2 ∈ FluxPathGaussianDomain n κ ∧
      ∃ E : ConservativeDeviation ≃L[ℝ] ConservativeDeviation,
        ∀ (J : CollisionIndex n → ℝ) (w : ConservativeDeviation),
          splitConservativePathL (E w).toBCF = longitudinalMomentPathL n
            (fderiv ℝ (fullFluxPathMomentOperator κ hκ J)
              (constantFluxPath b.1 b.2.1 b.2.2) (splitConservativePathL w.toBCF)) := by
  obtain ⟨κ, hκ, hA⟩ := exists_constantFluxGaussianBand n hy hp
  exact ⟨κ, hκ, hA, nonsonicPhysicalFluxC0Equiv hκ hy hp hj hY hA,
    nonsonicPhysicalFluxC0Equiv_actual hκ hy hp hj hY hA⟩

theorem upstreamPhysicalFluxC0_isomorphism (n : ℕ) {Ma : ℝ} (hMa : 1 < Ma) :
    ∃ (κ : ℝ) (hκ : 0 < κ),
      constantFluxPath 1 (upstreamSpeed n Ma) (momentumFlux (upstreamSpeed n Ma)) ∈
        FluxPathGaussianDomain n κ ∧
      ∃ E : ConservativeDeviation ≃L[ℝ] ConservativeDeviation,
        ∀ (J : CollisionIndex n → ℝ) (w : ConservativeDeviation),
          splitConservativePathL (E w).toBCF = longitudinalMomentPathL n
            (fderiv ℝ (fullFluxPathMomentOperator κ hκ J)
              (constantFluxPath 1 (upstreamSpeed n Ma) (momentumFlux (upstreamSpeed n Ma)))
              (splitConservativePathL w.toBCF)) := by
  apply exists_nonsonicPhysicalFluxC0_isomorphism n
    (b := (1, (upstreamSpeed n Ma, momentumFlux (upstreamSpeed n Ma))))
  · norm_num
  · dsimp only; unfold momentumFlux; linarith
  · exact (upstream_supersonic n hMa).1.ne'
  · exact (fluxEnergyY_upstream_neg n hMa).ne

theorem downstreamPhysicalFluxC0_isomorphism (n : ℕ) {Ma : ℝ} (hMa : 1 < Ma) :
    ∃ (κ : ℝ) (hκ : 0 < κ),
      constantFluxPath (downstreamVolume (gasDimension n) (upstreamSpeed n Ma))
        (upstreamSpeed n Ma) (momentumFlux (upstreamSpeed n Ma)) ∈ FluxPathGaussianDomain n κ ∧
      ∃ E : ConservativeDeviation ≃L[ℝ] ConservativeDeviation,
        ∀ (J : CollisionIndex n → ℝ) (w : ConservativeDeviation),
          splitConservativePathL (E w).toBCF = longitudinalMomentPathL n
            (fderiv ℝ (fullFluxPathMomentOperator κ hκ J)
              (constantFluxPath (downstreamVolume (gasDimension n) (upstreamSpeed n Ma))
                (upstreamSpeed n Ma) (momentumFlux (upstreamSpeed n Ma)))
              (splitConservativePathL w.toBCF)) := by
  apply exists_nonsonicPhysicalFluxC0_isomorphism n
    (b := (downstreamVolume (gasDimension n) (upstreamSpeed n Ma),
      (upstreamSpeed n Ma, momentumFlux (upstreamSpeed n Ma))))
  · exact (downstreamFluxState_physical n hMa).1
  · exact (downstreamFluxState_physical n hMa).2
  · exact (upstream_supersonic n hMa).1.ne'
  · exact (fluxEnergyY_downstream_pos n hMa).ne'

end BGK

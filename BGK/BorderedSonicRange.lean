module

public import BGK.ConservativeChartC0Inverse
public import BGK.TransportC0Density

/-! # The closed range of the actual bordered derivative after sonic inversion -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology BoundedContinuousFunction ZeroAtInfty
attribute [local irreducible] fluxSonicPhysicalInverseL fluxSonicPhysicalL

def sonicOutputEmbedding {n : ℕ} {m : ℝ} (hm : 0 < m) :
    (ConservativeDeviation × ℝ) →L[ℝ] (FluxPath × ℝ) :=
  ((fluxSonicPhysicalInverseL (n := n) hm).comp
    (splitConservativePathL.comp conservativeC0Embedding.toContinuousLinearMap)).prodMap
      (ContinuousLinearMap.id ℝ ℝ)

theorem sonicOutputEmbedding_isClosedEmbedding {n : ℕ} {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ) :
    Topology.IsClosedEmbedding (sonicOutputEmbedding (n := n) hm) := by
  let e : FluxPath ≃L[ℝ] FluxPath := ContinuousLinearEquiv.equivOfInverse
    (fluxSonicPhysicalInverseL (n := n) hm) (fluxSonicPhysicalL κ hκ m)
    (fluxSonicPhysical_right_inverse hκ hm hA) (fluxSonicPhysical_left_inverse hκ hm hA)
  have hh : Topology.IsClosedEmbedding (fluxSonicPhysicalInverseL (n := n) hm) := e.toHomeomorph.isClosedEmbedding
  have hc := hh.comp (conservativePathComponentsEquiv.toHomeomorph.isClosedEmbedding.comp
    conservativeC0Embedding.isometry.isClosedEmbedding)
  exact hc.prodMap Topology.IsClosedEmbedding.id

def borderedSonicLinear {n : ℕ} {m : ℝ} (hm : 0 < m) (z : ℝ × ConservativeDeviation) :
    ConservativeDeviation →L[ℝ] (FluxPath × ℝ) :=
  (sonicOutputEmbedding (n := n) hm).comp (borderedBGKDerivative n z)

theorem isClosed_borderedSonicLinear_range {n : ℕ} {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ)
    {z : ℝ × ConservativeDeviation} (hz : z ∈ ConservativeContinuationDomain n) :
    IsClosed ((borderedSonicLinear (n := n) hm z).range : Set (FluxPath × ℝ)) := by
  have he := (sonicOutputEmbedding_isClosedEmbedding hκ hm hA).isClosedMap
    (Set.range (borderedBGKDerivative n z)) (borderedBGKDerivative_isFredholm hz).isClosed_range
  change IsClosed (Set.range ((sonicOutputEmbedding (n := n) hm) ∘ (borderedBGKDerivative n z)))
  rw [Set.range_comp]
  exact he

theorem borderedSonicLinear_apply {n : ℕ} {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    {z : ℝ × ConservativeDeviation} (hz : z ∈ ConservativeContinuationDomain n)
    (hA : conservativeChartPath n z ∈ FluxPathGaussianDomain n κ)
    (w : ConservativeDeviation) :
    borderedSonicLinear (n := n) hm z w =
      (fluxSonicPhysicalInverseL (n := n) hm (longitudinalMomentPathL n
        (fderiv ℝ (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n (upstreamSpeed n z.1)))
          (conservativeChartPath n z) (continuationChartDerivative n z w))),
        (continuationChartDerivative n z w).1 0) := by
  apply Prod.ext
  · change fluxSonicPhysicalInverseL (n := n) hm (splitConservativePathL
      (conservativeC0Embedding (borderedBGKDerivative n z w).1)) = _
    rw [borderedBGKDerivative_moment_flux hκ hz hA]
    rfl
  · exact borderedBGKDerivative_phase_chart hz w

theorem mem_borderedSonicLinear_range {n : ℕ} {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    {z : ℝ × ConservativeDeviation} (hz : z ∈ ConservativeContinuationDomain n)
    (hA : conservativeChartPath n z ∈ FluxPathGaussianDomain n κ)
    (V : FluxPath) (hV : FluxZeroEnds V) :
    (fluxSonicPhysicalInverseL (n := n) hm (longitudinalMomentPathL n
      (fderiv ℝ (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n (upstreamSpeed n z.1)))
        (conservativeChartPath n z) V)), V.1 0) ∈
          (borderedSonicLinear (n := n) hm z).range := by
  obtain ⟨w, hw⟩ := continuationChartDerivative_surjective_zero_ends hz V hV
  refine ⟨w, ?_⟩
  change borderedSonicLinear (n := n) hm z w = _
  rw [borderedSonicLinear_apply hκ hm hz hA w, hw]

end BGK

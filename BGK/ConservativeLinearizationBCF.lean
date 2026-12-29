module

public import BGK.ConservativeTailFreezing

/-! # Compact errors of the actual conservative BGK linearization -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

def conservativeMomentDerivativeBCF {n : ℕ} (κ : ℝ) (hκ : 0 < κ) (U : FluxPath) :
    ConservativePath →L[ℝ] ConservativePath :=
  assembleConservativePathL.comp (((longitudinalMomentPathL n).comp
    (fderiv ℝ (fullConservativePathMomentOperator κ hκ (fun _ => 0)) U)).comp splitConservativePathL)

theorem conservativeMomentDerivativeBCF_eq_transport_sub_id {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {U : FluxPath} (hU : U.1 ∈ PositiveScalarPaths)
    (hA : conservativeFluxPath (gasDimension n) U ∈ FluxPathGaussianDomain n κ) :
    conservativeMomentDerivativeBCF (n := n) κ hκ U =
      conservativeTransportDerivativeBCF (n := n) κ hκ U - ContinuousLinearMap.id ℝ ConservativePath := by
  unfold conservativeMomentDerivativeBCF
  rw [conservativeMomentDerivative_transport_sub_id hκ (fun _ => 0) hU hA]
  apply ContinuousLinearMap.ext
  intro W
  change assembleConservativePathL (_ - _) = _
  rw [map_sub]
  rfl

def conservativeMomentDerivativeC0 (n : ℕ) (z : ℝ × ConservativeDeviation) :
    ConservativeDeviation →L[ℝ] ConservativeDeviation :=
  (ContinuousLinearMap.fst ℝ ConservativeDeviation ℝ).comp (borderedBGKDerivative n z)

theorem conservativeMomentDerivativeC0_embedded {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {z : ℝ × ConservativeDeviation} (hz : z ∈ ConservativeContinuationDomain n)
    (hA : conservativeChartPath n z ∈ FluxPathGaussianDomain n κ) :
    conservativeC0Embedding.toContinuousLinearMap.comp (conservativeMomentDerivativeC0 n z) =
      (conservativeMomentDerivativeBCF (n := n) κ hκ
        (splitConservativePathL (conservativeStatePathBCF n z))).comp conservativeC0Embedding.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro w
  exact borderedBGKDerivative_moment_embedded hκ hz hA w

theorem isCompactOperator_conservativeMomentDerivativeBCF_commutator {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {U : FluxPath} (hU : U.1 ∈ PositiveScalarPaths)
    (hA : conservativeFluxPath (gasDimension n) U ∈ FluxPathGaussianDomain n κ)
    (χ : ScalarPath) {a b : ℝ} (hl : Tendsto χ atBot (𝓝 a)) (hr : Tendsto χ atTop (𝓝 b)) :
    IsCompactOperator ((scalarMultiplyConservativePathL χ).comp (conservativeMomentDerivativeBCF (n := n) κ hκ U) -
      (conservativeMomentDerivativeBCF (n := n) κ hκ U).comp (scalarMultiplyConservativePathL χ)) := by
  rw [conservativeMomentDerivativeBCF_eq_transport_sub_id hκ hU hA,
    ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  let M := scalarMultiplyConservativePathL χ
  let K := conservativeTransportDerivativeBCF (n := n) κ hκ U
  change IsCompactOperator (M * K - M - (K * M - M))
  rw [show M * K - M - (K * M - M) = M * K - K * M by abel]
  exact isCompactOperator_conservativeTransportDerivative_commutator hκ hU hA χ hl hr

theorem conservativeMomentDerivativeBCF_frozen_error {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {U : FluxPath} (hU : U.1 ∈ PositiveScalarPaths)
    (hA : conservativeFluxPath (gasDimension n) U ∈ FluxPathGaussianDomain n κ)
    {b : ConservativeState} (hρ : 0 < b.1)
    (hB : conservativeFluxPath (gasDimension n) (constantFluxPathL b) ∈ FluxPathGaussianDomain n κ)
    (χ : ScalarPath) :
    (conservativeMomentDerivativeBCF (n := n) κ hκ U -
      conservativeMomentDerivativeBCF (n := n) κ hκ (constantFluxPathL b)).comp (scalarMultiplyConservativePathL χ) =
      assembleConservativePathL.comp (((gaussianLongitudinalTransportL (n := n) κ hκ).comp
        (frozenConservativeSourceError κ hκ U b χ)).comp splitConservativePathL) := by
  have hBρ : (constantFluxPathL b).1 ∈ PositiveScalarPaths :=
    ⟨b.1, hρ, fun _ => by simp only [constantFluxPathL_apply, constantFluxPath]; exact le_rfl⟩
  rw [conservativeMomentDerivativeBCF_eq_transport_sub_id hκ hU hA,
    conservativeMomentDerivativeBCF_eq_transport_sub_id hκ hBρ hB]
  rw [show (conservativeTransportDerivativeBCF (n := n) κ hκ U - ContinuousLinearMap.id ℝ ConservativePath) -
    (conservativeTransportDerivativeBCF (n := n) κ hκ (constantFluxPathL b) - ContinuousLinearMap.id ℝ ConservativePath) =
    conservativeTransportDerivativeBCF (n := n) κ hκ U -
      conservativeTransportDerivativeBCF (n := n) κ hκ (constantFluxPathL b) by abel]
  apply ContinuousLinearMap.ext
  intro W
  have hSu := congrArg (fun L : FluxPath →L[ℝ] GaussianSourceSpace n => L (splitConservativePathL W))
    (fderiv_conservativePathSource_spatialMultiply hκ hU hA χ)
  have hSb := congrArg (fun L : FluxPath →L[ℝ] GaussianSourceSpace n => L (splitConservativePathL W))
    (fderiv_conservativePathSource_spatialMultiply hκ hBρ hB χ)
  change assembleConservativePathL (gaussianLongitudinalTransportL κ hκ
      (fderiv ℝ (conservativePathSource κ hκ) U (scalarMultiplyFluxPathL χ (splitConservativePathL W)))) -
    assembleConservativePathL (gaussianLongitudinalTransportL κ hκ
      (fderiv ℝ (conservativePathSource κ hκ) (constantFluxPathL b) (scalarMultiplyFluxPathL χ (splitConservativePathL W)))) = _
  change fderiv ℝ (conservativePathSource κ hκ) U (scalarMultiplyFluxPathL χ (splitConservativePathL W)) = _ at hSu
  change fderiv ℝ (conservativePathSource κ hκ) (constantFluxPathL b) (scalarMultiplyFluxPathL χ (splitConservativePathL W)) = _ at hSb
  rw [hSu, hSb, ← map_sub, ← map_sub]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← map_sub]
  rfl

theorem isCompactOperator_gaussianLongitudinalTransport_comp {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (S : E →L[ℝ] GaussianSourceSpace n)
    (h : ∀ (w : Velocity n → ℝ) (hw : Continuous w)
      (hi : Integrable (fun ξ => w ξ * Real.exp (-κ * squaredSpeed ξ)) (velocityMeasure n)),
      IsCompactOperator (((gaussianMomentL κ w hw hi).comp (gaussianTransportL n)).comp S)) :
    IsCompactOperator ((gaussianLongitudinalTransportL (n := n) κ hκ).comp S) := by
  have hrow (i : MomentIndex n) : IsCompactOperator
      (((gaussianConservativeFluxL κ hκ i + gaussianConservativeMomentL κ hκ i).comp (gaussianTransportL n)).comp S) := by
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.add_comp]
    exact (h (fun ξ => ξ 0 * momentWeight i ξ) ((continuous_apply 0).mul (continuous_momentWeight i))
      (fluxWeight_gaussian_integrable i hκ)).add
        (h (momentWeight i) (continuous_momentWeight i) (momentWeight_gaussian_integrable i hκ))
  exact isCompactOperator_pair (hrow .mass) (isCompactOperator_pair (hrow (.momentum 0)) (hrow .energy))

/-- Actual left/right compact freezing remainders, with every coefficient
limit and Gaussian integrability hypothesis discharged on the physical domain. -/
theorem continuationMomentDerivativeBCF_freezing_compact {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {z : ℝ × ConservativeDeviation} (hz : z ∈ ConservativeContinuationDomain n)
    (hA : conservativeChartPath n z ∈ FluxPathGaussianDomain n κ) :
    IsCompactOperator ((conservativeMomentDerivativeBCF (n := n) κ hκ (splitConservativePathL (conservativeStatePathBCF n z)) -
      conservativeMomentDerivativeBCF (n := n) κ hκ (constantFluxPathL (conservativePhysicalState (upstreamPhysicalState n z.1)))).comp
        (scalarMultiplyConservativePathL (1 - referenceWeightBCF))) ∧
    IsCompactOperator ((conservativeMomentDerivativeBCF (n := n) κ hκ (splitConservativePathL (conservativeStatePathBCF n z)) -
      conservativeMomentDerivativeBCF (n := n) κ hκ (constantFluxPathL (conservativePhysicalState (downstreamPhysicalState n z.1)))).comp
        (scalarMultiplyConservativePathL referenceWeightBCF)) := by
  have hU := conservativeStatePath_density_floor hz
  have hl := (conservativeStatePath_limits n z).1
  have hr := (conservativeStatePath_limits n z).2
  constructor
  · rw [conservativeMomentDerivativeBCF_frozen_error hκ hU hA
      (conservativePath_limit_density_pos hU hl) (constantConservativeGaussian_of_limit hU hA hl)]
    exact ((isCompactOperator_gaussianLongitudinalTransport_comp hκ _
      (fun w hw hi => (continuationFrozenSource_transport_compact hκ hz hA w hw hi).1)).comp_clm
        splitConservativePathL).clm_comp assembleConservativePathL
  · rw [conservativeMomentDerivativeBCF_frozen_error hκ hU hA
      (conservativePath_limit_density_pos hU hr) (constantConservativeGaussian_of_limit hU hA hr)]
    exact ((isCompactOperator_gaussianLongitudinalTransport_comp hκ _
      (fun w hw hi => (continuationFrozenSource_transport_compact hκ hz hA w hw hi).2)).comp_clm
        splitConservativePathL).clm_comp assembleConservativePathL

end BGK

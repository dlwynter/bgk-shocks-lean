module

public import BGK.ConservativeSourceLocality

/-! # Scalar cutoffs on C₀ and compact actual BGK commutators -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter
open scoped Topology ZeroAtInfty BoundedContinuousFunction

theorem isCompactOperator_of_isometric_comp {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (j : F →ₗᵢ[ℝ] G) (T : E →L[ℝ] F)
    (hc : IsCompactOperator (j.toContinuousLinearMap.comp T)) : IsCompactOperator T := by
  obtain ⟨K, hK, hTK⟩ := hc
  exact ⟨j ⁻¹' K, j.isometry.isClosedEmbedding.isCompact_preimage hK, hTK⟩

def scalarMultiplyC0L (χ : ScalarPath) : ConservativeDeviation →L[ℝ] ConservativeDeviation := by
  let L : ConservativeDeviation →ₗ[ℝ] ConservativeDeviation :=
    { toFun := fun w =>
        { toFun := fun x => χ x • w x
          continuous_toFun := χ.continuous.smul w.continuous
          zero_at_infty' := by
            apply squeeze_zero_norm (a := fun x => ‖χ‖ * ‖w x‖)
            · intro x
              rw [norm_smul]
              exact mul_le_mul_of_nonneg_right (χ.norm_coe_le_norm x) (norm_nonneg _)
            · simpa only [norm_zero, mul_zero] using (zero_at_infty w).norm.const_mul ‖χ‖ }
      map_add' := fun u v => by apply ZeroAtInftyContinuousMap.ext; intro x; exact smul_add _ _ _
      map_smul' := fun c w => by
        apply ZeroAtInftyContinuousMap.ext
        intro x
        change χ x • (c • w x) = c • (χ x • w x)
        exact smul_comm _ _ _ }
  apply L.mkContinuous ‖χ‖
  intro w
  change ‖(L w).toBCF‖ ≤ _
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro x
  change ‖χ x • w x‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul (χ.norm_coe_le_norm x) (w.toBCF.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _)

@[simp] theorem scalarMultiplyC0L_apply (χ : ScalarPath) (w : ConservativeDeviation) (x : ℝ) :
    scalarMultiplyC0L χ w x = χ x • w x := rfl

theorem scalarMultiplyC0L_embedded (χ : ScalarPath) :
    conservativeC0Embedding.toContinuousLinearMap.comp (scalarMultiplyC0L χ) =
      (scalarMultiplyConservativePathL χ).comp conservativeC0Embedding.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro w
  apply BoundedContinuousFunction.ext
  intro x
  rfl

theorem isCompactOperator_gaussianBGK_transport_commutator {n : ℕ} {κ : ℝ}
    (hκ : 0 < κ) (i : MomentIndex n) (χ : ScalarPath) {a b : ℝ}
    (hl : Tendsto χ atBot (𝓝 a)) (hr : Tendsto χ atTop (𝓝 b)) :
    IsCompactOperator ((gaussianConservativeFluxL κ hκ i + gaussianConservativeMomentL κ hκ i).comp
      (gaussianTransportCommutator n χ)) := by
  rw [ContinuousLinearMap.add_comp]
  exact (isCompactOperator_gaussianMoment_commutator κ (fun ξ => ξ 0 * momentWeight i ξ)
    ((continuous_apply 0).mul (continuous_momentWeight i)) (fluxWeight_gaussian_integrable i hκ) χ hl hr).add
      (isCompactOperator_gaussianMoment_commutator κ (momentWeight i) (continuous_momentWeight i)
        (momentWeight_gaussian_integrable i hκ) χ hl hr)

theorem isCompactOperator_gaussianLongitudinalTransport_commutator {n : ℕ} {κ : ℝ}
    (hκ : 0 < κ) (χ : ScalarPath) {a b : ℝ}
    (hl : Tendsto χ atBot (𝓝 a)) (hr : Tendsto χ atTop (𝓝 b)) :
    IsCompactOperator ((scalarMultiplyFluxPathL χ).comp (gaussianLongitudinalTransportL (n := n) κ hκ) -
      (gaussianLongitudinalTransportL (n := n) κ hκ).comp (gaussianSpatialMultiplyL n χ)) := by
  let R (i : MomentIndex n) :=
    (gaussianConservativeFluxL κ hκ i + gaussianConservativeMomentL κ hκ i).comp
      (gaussianTransportCommutator n χ)
  have hc : IsCompactOperator ((R .mass).prod ((R (.momentum 0)).prod (R .energy))) :=
    isCompactOperator_pair (isCompactOperator_gaussianBGK_transport_commutator hκ .mass χ hl hr)
      (isCompactOperator_pair (isCompactOperator_gaussianBGK_transport_commutator hκ (.momentum 0) χ hl hr)
        (isCompactOperator_gaussianBGK_transport_commutator hκ .energy χ hl hr))
  have he (i : MomentIndex n) : R i =
      (ContinuousLinearMap.mul ℝ ScalarPath χ).comp
        ((gaussianConservativeFluxL κ hκ i + gaussianConservativeMomentL κ hκ i).comp (gaussianTransportL n)) -
      ((gaussianConservativeFluxL κ hκ i + gaussianConservativeMomentL κ hκ i).comp (gaussianTransportL n)).comp
        (gaussianSpatialMultiplyL n χ) := by
    have hf := gaussianMomentL_commutator κ (fun ξ => ξ 0 * momentWeight i ξ)
      ((continuous_apply 0).mul (continuous_momentWeight i)) (fluxWeight_gaussian_integrable i hκ) χ
    have hm := gaussianMomentL_commutator κ (momentWeight i) (continuous_momentWeight i)
      (momentWeight_gaussian_integrable i hκ) χ
    change _ = _
    dsimp only [R]
    simp only [gaussianConservativeFluxL, gaussianConservativeMomentL]
    rw [ContinuousLinearMap.add_comp, hf, hm]
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
    abel
  have heq : (R .mass).prod ((R (.momentum 0)).prod (R .energy)) =
      (scalarMultiplyFluxPathL χ).comp (gaussianLongitudinalTransportL (n := n) κ hκ) -
        (gaussianLongitudinalTransportL (n := n) κ hκ).comp (gaussianSpatialMultiplyL n χ) := by
    rw [he .mass, he (.momentum 0), he .energy]
    rfl
  rwa [heq] at hc

theorem isCompactOperator_conservativeTransportDerivative_commutator {n : ℕ} {κ : ℝ}
    (hκ : 0 < κ) {U : FluxPath} (hU : U.1 ∈ PositiveScalarPaths)
    (hA : conservativeFluxPath (gasDimension n) U ∈ FluxPathGaussianDomain n κ)
    (χ : ScalarPath) {a b : ℝ} (hl : Tendsto χ atBot (𝓝 a)) (hr : Tendsto χ atTop (𝓝 b)) :
    IsCompactOperator ((scalarMultiplyConservativePathL χ).comp (conservativeTransportDerivativeBCF (n := n) κ hκ U) -
      (conservativeTransportDerivativeBCF (n := n) κ hκ U).comp (scalarMultiplyConservativePathL χ)) := by
  have hc := ((isCompactOperator_gaussianLongitudinalTransport_commutator (n := n) hκ χ hl hr).comp_clm
    ((fderiv ℝ (conservativePathSource κ hκ) U).comp splitConservativePathL)).clm_comp assembleConservativePathL
  have he : (scalarMultiplyConservativePathL χ).comp (conservativeTransportDerivativeBCF (n := n) κ hκ U) -
      (conservativeTransportDerivativeBCF (n := n) κ hκ U).comp (scalarMultiplyConservativePathL χ) =
      assembleConservativePathL.comp
        (((scalarMultiplyFluxPathL χ).comp (gaussianLongitudinalTransportL (n := n) κ hκ) -
          (gaussianLongitudinalTransportL (n := n) κ hκ).comp (gaussianSpatialMultiplyL n χ)).comp
            ((fderiv ℝ (conservativePathSource κ hκ) U).comp splitConservativePathL)) := by
    apply ContinuousLinearMap.ext
    intro w
    have hS := congrArg (fun L : FluxPath →L[ℝ] GaussianSourceSpace n => L (splitConservativePathL w))
      (fderiv_conservativePathSource_spatialMultiply hκ hU hA χ)
    change assembleConservativePathL _ - assembleConservativePathL _ = _
    rw [← map_sub]
    apply congrArg assembleConservativePathL
    change scalarMultiplyFluxPathL χ (gaussianLongitudinalTransportL κ hκ (fderiv ℝ (conservativePathSource κ hκ) U (splitConservativePathL w))) -
      gaussianLongitudinalTransportL κ hκ (fderiv ℝ (conservativePathSource κ hκ) U (scalarMultiplyFluxPathL χ (splitConservativePathL w))) = _
    rw [show fderiv ℝ (conservativePathSource κ hκ) U (scalarMultiplyFluxPathL χ (splitConservativePathL w)) =
      gaussianSpatialMultiplyL n χ (fderiv ℝ (conservativePathSource κ hκ) U (splitConservativePathL w)) from hS]
    rfl
  rw [he]
  exact hc

end BGK

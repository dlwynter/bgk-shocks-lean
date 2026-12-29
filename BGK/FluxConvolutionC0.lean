module

public import BGK.NonsonicFluxReal
public import BGK.ConservativeChartSmooth
public import BGK.ConvolutionPathRegularity

/-! # Weighted physical convolution inverses on the original C₀ space -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter MeasureTheory
open scoped Topology ZeroAtInfty BoundedContinuousFunction

theorem fluxRealConvolution_zero_limit (K : PolynomialConvolution ComplexFluxState) (W : FluxPath)
    {l : Filter ℝ} [l.IsCountablyGenerated] (hshift : ∀ t : ℝ, Tendsto (fun x => x - t) l l)
    (hW : Tendsto (fun x => fluxEvaluationL x W) l (𝓝 0)) :
    Tendsto (fun x => fluxEvaluationL x (fluxRealConvolutionL K W)) l (𝓝 0) := by
  have hc : Tendsto (complexifyFluxPath W) l (𝓝 0) := by
    have hh := complexFluxStateL.continuous.continuousAt.tendsto.comp hW
    rw [map_zero] at hh
    convert hh using 1
    funext x
    rw [complexifyFluxPath_apply]
    rfl
  have hk := tendsto_unitizedKernelPathL_zero K.constant K.integrable (complexifyFluxPath W) hshift hc
  have hh := fluxRealPartStateL.continuous.continuousAt.tendsto.comp hk
  rw [map_zero] at hh
  exact hh

def fluxRealConvolutionBCF (K : PolynomialConvolution ComplexFluxState) :
    ConservativePath →L[ℝ] ConservativePath :=
  assembleConservativePathL.comp ((fluxRealConvolutionL K).comp splitConservativePathL)

theorem fluxRealConvolutionBCF_zero_at_infty (K : PolynomialConvolution ComplexFluxState)
    (w : ConservativeDeviation) :
    Tendsto (fluxRealConvolutionBCF K w.toBCF) (cocompact ℝ) (𝓝 0) := by
  have hw := zero_at_infty w
  rw [cocompact_eq_atBot_atTop, tendsto_sup] at hw ⊢
  constructor
  · exact fluxRealConvolution_zero_limit K (splitConservativePathL w.toBCF)
      (fun t => by simpa only [sub_eq_add_neg, id_eq] using tendsto_atBot_add_const_right atBot (-t) tendsto_id) hw.1
  · exact fluxRealConvolution_zero_limit K (splitConservativePathL w.toBCF)
      (fun t => by simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-t) tendsto_id) hw.2

def fluxRealConvolutionC0 (K : PolynomialConvolution ComplexFluxState) :
    ConservativeDeviation →L[ℝ] ConservativeDeviation := by
  let L : ConservativeDeviation →ₗ[ℝ] ConservativeDeviation :=
    { toFun := fun w =>
        { toFun := fluxRealConvolutionBCF K w.toBCF
          continuous_toFun := (fluxRealConvolutionBCF K w.toBCF).continuous
          zero_at_infty' := fluxRealConvolutionBCF_zero_at_infty K w }
      map_add' := fun u v => by apply ZeroAtInftyContinuousMap.ext; intro x; exact congrArg (fun f : ConservativePath => f x) ((fluxRealConvolutionBCF K).map_add u.toBCF v.toBCF)
      map_smul' := fun c w => by apply ZeroAtInftyContinuousMap.ext; intro x; exact congrArg (fun f : ConservativePath => f x) ((fluxRealConvolutionBCF K).map_smul c w.toBCF) }
  refine L.mkContinuous ‖fluxRealConvolutionBCF K‖ fun w => ?_
  change ‖(fluxRealConvolutionBCF K w.toBCF : ConservativePath)‖ ≤ _
  exact (fluxRealConvolutionBCF K).le_opNorm w.toBCF

@[simp] theorem fluxRealConvolutionC0_toBCF (K : PolynomialConvolution ComplexFluxState)
    (w : ConservativeDeviation) :
    (fluxRealConvolutionC0 K w).toBCF = fluxRealConvolutionBCF K w.toBCF := by
  apply BoundedContinuousFunction.ext
  intro x
  rfl

@[simp] theorem split_fluxRealConvolutionC0 (K : PolynomialConvolution ComplexFluxState)
    (w : ConservativeDeviation) :
    splitConservativePathL (fluxRealConvolutionC0 K w).toBCF =
      fluxRealConvolutionL K (splitConservativePathL w.toBCF) := by
  ext x <;> rfl

theorem fluxRealConvolutionC0_inverse (K J : PolynomialConvolution ComplexFluxState)
    (h : ∀ W, fluxRealConvolutionL K (fluxRealConvolutionL J W) = W)
    (w : ConservativeDeviation) : fluxRealConvolutionC0 K (fluxRealConvolutionC0 J w) = w := by
  apply conservativeC0Embedding.injective
  change (fluxRealConvolutionC0 K (fluxRealConvolutionC0 J w)).toBCF = w.toBCF
  apply conservativePathComponentsEquiv.injective
  change splitConservativePathL _ = splitConservativePathL _
  rw [split_fluxRealConvolutionC0, split_fluxRealConvolutionC0, h]

/-- The original C₀ realization of the actual nonsonic endpoint operator. -/
def nonsonicPhysicalFluxC0Equiv {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {b : FluxState} (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hj : b.2.1 ≠ 0)
    (hY : fluxEnergyY n b ≠ 0)
    (hA : constantFluxPath b.1 b.2.1 b.2.2 ∈ FluxPathGaussianDomain n κ) :
    ConservativeDeviation ≃L[ℝ] ConservativeDeviation :=
  ContinuousLinearEquiv.equivOfInverse
    (fluxRealConvolutionC0 (nonsonicFluxConvolution (n := n) hy hp))
    (fluxRealConvolutionC0 (nonsonicFluxInverseConvolution hy hp hY))
    (fluxRealConvolutionC0_inverse _ _ (fun W => by
      rw [← constantPhysicalFluxDerivative_eq_convolution hκ hy hp hj hY hA]
      exact nonsonicPhysicalFlux_left_inverse hκ hy hp hj hY hA W))
    (fluxRealConvolutionC0_inverse _ _ (fun W => by
      rw [← constantPhysicalFluxDerivative_eq_convolution hκ hy hp hj hY hA]
      exact nonsonicPhysicalFlux_right_inverse hκ hy hp hj hY hA W))

theorem nonsonicPhysicalFluxC0Equiv_actual {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {b : FluxState} (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hj : b.2.1 ≠ 0)
    (hY : fluxEnergyY n b ≠ 0)
    (hA : constantFluxPath b.1 b.2.1 b.2.2 ∈ FluxPathGaussianDomain n κ)
    (J : CollisionIndex n → ℝ) (w : ConservativeDeviation) :
    splitConservativePathL (nonsonicPhysicalFluxC0Equiv hκ hy hp hj hY hA w).toBCF =
      longitudinalMomentPathL n (fderiv ℝ (fullFluxPathMomentOperator κ hκ J)
        (constantFluxPath b.1 b.2.1 b.2.2) (splitConservativePathL w.toBCF)) := by
  change splitConservativePathL (fluxRealConvolutionC0 (nonsonicFluxConvolution (n := n) hy hp) w).toBCF = _
  rw [split_fluxRealConvolutionC0,
    ← constantPhysicalFluxDerivative_eq_convolution hκ hy hp hj hY hA,
    fderiv_fullFluxPathMomentOperator hκ J hA]
  rfl

theorem exists_constantFluxGaussianBand (n : ℕ) {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) :
    ∃ κ > 0, constantFluxPath b.1 b.2.1 b.2.2 ∈ FluxPathGaussianDomain n κ := by
  have hA := constantFluxPath_mem hy hp
  obtain ⟨κ, hκ, hN⟩ := physicalNaturalPath_exists_interior (fluxPhysicalComponents_mem (n := n) hA)
  exact ⟨κ, hκ, hA, hN⟩

end BGK

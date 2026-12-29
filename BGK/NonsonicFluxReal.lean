module

public import BGK.NonsonicFluxPhysical
public import BGK.FluxSonicRealKernel

/-! # The actual nonsonic BGK derivative has a real weighted spatial inverse -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace BGK
open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction

def constantPhysicalFluxDerivative {n : ℕ} (κ : ℝ) (hκ : 0 < κ) (b : FluxState) :
    FluxPath →L[ℝ] FluxPath :=
  (longitudinalMomentPathL n).comp (fluxMomentDerivative κ hκ (constantFluxPath b.1 b.2.1 b.2.2))

theorem nonsonicFluxConvolution_complexify {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {b : FluxState} (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hj : b.2.1 ≠ 0)
    (hY : fluxEnergyY n b ≠ 0)
    (hA : constantFluxPath b.1 b.2.1 b.2.2 ∈ FluxPathGaussianDomain n κ) (W : FluxPath) :
    (nonsonicFluxConvolution (n := n) hy hp).pathL (complexifyFluxPath W) =
      complexifyFluxPath (constantPhysicalFluxDerivative (n := n) κ hκ b W) := by
  apply BoundedContinuousFunction.ext
  intro x
  rw [complexifyFluxPath_apply]
  apply Prod.ext
  · exact nonsonicFluxConvolution_physical hκ hy hp hj hY hA W none x
  · apply Prod.ext
    · change _ = (fluxMomentDerivative κ hκ (constantFluxPath b.1 b.2.1 b.2.2) W (some (some 0)) x : ℂ)
      simpa only [longitudinalEmbedL, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte] using
        nonsonicFluxConvolution_physical hκ hy hp hj hY hA W (some (some 0)) x
    · exact nonsonicFluxConvolution_physical hκ hy hp hj hY hA W (some none) x

theorem nonsonicFluxConvolution_realPart {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {b : FluxState} (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hj : b.2.1 ≠ 0)
    (hY : fluxEnergyY n b ≠ 0)
    (hA : constantFluxPath b.1 b.2.1 b.2.2 ∈ FluxPathGaussianDomain n κ) (f : ComplexFluxPath) :
    fluxRealPartPathL ((nonsonicFluxConvolution (n := n) hy hp).pathL f) =
      constantPhysicalFluxDerivative (n := n) κ hκ b (fluxRealPartPathL f) := by
  conv_lhs => rw [complexifyFluxPath_split f]
  rw [map_add, map_smul, nonsonicFluxConvolution_complexify hκ hy hp hj hY hA,
    nonsonicFluxConvolution_complexify hκ hy hp hj hY hA, map_add,
    fluxRealPartPathL_complexify, fluxRealPartPathL_I_complexify, add_zero]

theorem constantPhysicalFluxDerivative_eq_convolution {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {b : FluxState} (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hj : b.2.1 ≠ 0)
    (hY : fluxEnergyY n b ≠ 0)
    (hA : constantFluxPath b.1 b.2.1 b.2.2 ∈ FluxPathGaussianDomain n κ) :
    constantPhysicalFluxDerivative (n := n) κ hκ b =
      fluxRealConvolutionL (nonsonicFluxConvolution (n := n) hy hp) := by
  apply ContinuousLinearMap.ext
  intro W
  simp only [fluxRealConvolutionL, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', complexifyFluxPathL_apply]
  rw [nonsonicFluxConvolution_complexify hκ hy hp hj hY hA, fluxRealPartPathL_complexify]

def nonsonicPhysicalFluxInverse {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hY : fluxEnergyY n b ≠ 0) :
    FluxPath →L[ℝ] FluxPath := fluxRealConvolutionL (nonsonicFluxInverseConvolution hy hp hY)

theorem nonsonicPhysicalFlux_right_inverse {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {b : FluxState} (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hj : b.2.1 ≠ 0)
    (hY : fluxEnergyY n b ≠ 0)
    (hA : constantFluxPath b.1 b.2.1 b.2.2 ∈ FluxPathGaussianDomain n κ) (W : FluxPath) :
    constantPhysicalFluxDerivative (n := n) κ hκ b (nonsonicPhysicalFluxInverse hy hp hY W) = W := by
  change constantPhysicalFluxDerivative (n := n) κ hκ b
    (fluxRealPartPathL ((nonsonicFluxInverseConvolution hy hp hY).pathL (complexifyFluxPath W))) = W
  rw [← nonsonicFluxConvolution_realPart hκ hy hp hj hY hA,
    nonsonicFluxConvolutionPath_right_inverse hy hp hj hY, fluxRealPartPathL_complexify]

theorem nonsonicPhysicalFlux_left_inverse {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {b : FluxState} (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hj : b.2.1 ≠ 0)
    (hY : fluxEnergyY n b ≠ 0)
    (hA : constantFluxPath b.1 b.2.1 b.2.2 ∈ FluxPathGaussianDomain n κ) (W : FluxPath) :
    nonsonicPhysicalFluxInverse hy hp hY (constantPhysicalFluxDerivative (n := n) κ hκ b W) = W := by
  change fluxRealPartPathL ((nonsonicFluxInverseConvolution hy hp hY).pathL
    (complexifyFluxPath (constantPhysicalFluxDerivative (n := n) κ hκ b W))) = W
  rw [← nonsonicFluxConvolution_complexify hκ hy hp hj hY hA,
    nonsonicFluxConvolutionPath_left_inverse hy hp hj hY, fluxRealPartPathL_complexify]

/-- Actual inverse for every real bounded continuous forcing, without
requiring a spatial derivative of either forcing or solution. -/
def nonsonicPhysicalFluxEquiv {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {b : FluxState} (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hj : b.2.1 ≠ 0)
    (hY : fluxEnergyY n b ≠ 0)
    (hA : constantFluxPath b.1 b.2.1 b.2.2 ∈ FluxPathGaussianDomain n κ) : FluxPath ≃L[ℝ] FluxPath :=
  ContinuousLinearEquiv.equivOfInverse (constantPhysicalFluxDerivative (n := n) κ hκ b)
    (nonsonicPhysicalFluxInverse hy hp hY)
    (nonsonicPhysicalFlux_left_inverse hκ hy hp hj hY hA)
    (nonsonicPhysicalFlux_right_inverse hκ hy hp hj hY hA)

theorem nonsonicPhysicalFluxInverse_convolution {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hY : fluxEnergyY n b ≠ 0)
    (W : FluxPath) (x : ℝ) :
    fluxEvaluationL x (nonsonicPhysicalFluxInverse hy hp hY W) =
      fluxRealOperatorL (nonsonicFluxInverseConvolution hy hp hY).constant (fluxEvaluationL x W) +
      ∫ t, fluxRealOperatorL ((nonsonicFluxInverseConvolution hy hp hY).density t)
        (fluxEvaluationL (x - t) W) := fluxRealConvolutionL_apply _ W x

theorem nonsonicPhysicalFluxInverse_weighted_integrable {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hY : fluxEnergyY n b ≠ 0) (q : ℕ) :
    Integrable (fun t => ‖fluxRealOperatorL ((nonsonicFluxInverseConvolution hy hp hY).density t)‖ *
      (1 + |t|) ^ q) := fluxRealConvolutionL_weighted_integrable _ q

end BGK

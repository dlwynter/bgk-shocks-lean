module

public import BGK.NonsonicLongitudinal
public import BGK.FluxSonicConvolution

/-! # Actual weighted spatial inverse in nonsonic physical flux coordinates -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter FourierTransform
open scoped Topology Convolution BoundedContinuousFunction

def nonsonicFluxForwardTransport (n : ℕ) (b : FluxState) : CollisionOperator n →L[ℂ] FluxOperator :=
  fluxOperatorSandwich (longitudinalExtractL n).toContinuousLinearMap
    (physicalFluxChartL n b).toContinuousLinearMap

def nonsonicFluxInverseTransport {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hY : fluxEnergyY n b ≠ 0) :
    CollisionOperator n →L[ℂ] FluxOperator :=
  fluxOperatorSandwich (physicalFluxChartDecode hy hp hY) (longitudinalEmbedL n).toContinuousLinearMap

def nonsonicFluxConvolution {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) : PolynomialConvolution ComplexFluxState where
  constant := nonsonicFluxForwardTransport n b
    (sonicInfinityEquiv (fluxNaturalState n b) (fluxNaturalState_c_pos hy hp) : CollisionOperator n)
  density := fun t => nonsonicFluxForwardTransport n b
    (sonicConvolutionOperator (fluxNaturalState n b) (fluxNaturalState_c_pos hy hp) t)
  integrable := (nonsonicFluxForwardTransport n b).integrable_comp (sonicConvolutionOperator_integrable _ _)
  moments := fun q => weighted_clm_norm_integrable _ (sonicConvolutionOperator_integrable _ _) q
    (sonicConvolutionOperator_weighted_norm_integrable _ _ q)

def nonsonicFluxInverseConvolution {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hY : fluxEnergyY n b ≠ 0) :
    PolynomialConvolution ComplexFluxState where
  constant := nonsonicFluxInverseTransport hy hp hY
    ((sonicInfinityEquiv (fluxNaturalState n b) (fluxNaturalState_c_pos hy hp)).symm : CollisionOperator n)
  density := fun t => nonsonicFluxInverseTransport hy hp hY
    (sonicInverseConvolutionOperator (fluxNaturalState n b) (fluxNaturalState_c_pos hy hp) t)
  integrable := (nonsonicFluxInverseTransport hy hp hY).integrable_comp
    (sonicInverseConvolutionOperator_integrable _ _)
  moments := fun q => weighted_clm_norm_integrable _ (sonicInverseConvolutionOperator_integrable _ _) q
    (sonicInverseConvolutionOperator_weighted_norm_integrable _ _ q)

theorem nonsonicFluxConvolution_symbol {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (k : ℝ) :
    (nonsonicFluxConvolution (n := n) hy hp).symbol k = nonsonicFluxForwardTransport n b
      (sonicSymbolCLM (fluxNaturalState n b) (fluxNaturalState_c_pos hy hp) (2 * Real.pi * k)) := by
  change _ + 𝓕 (fun t => nonsonicFluxForwardTransport n b (sonicConvolutionOperator _ _ t)) k = _
  dsimp only [nonsonicFluxConvolution]
  rw [fourier_continuousLinearMap _ (sonicConvolutionOperator_integrable _ _), ← map_add,
    sonicConvolutionOperator_fourier]

theorem nonsonicFluxInverseConvolution_symbol {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hY : fluxEnergyY n b ≠ 0) (k : ℝ) :
    (nonsonicFluxInverseConvolution hy hp hY).symbol k = nonsonicFluxInverseTransport hy hp hY
      (sonicSymbolInverseCLM (fluxNaturalState n b) (fluxNaturalState_c_pos hy hp) (2 * Real.pi * k)) := by
  change _ + 𝓕 (fun t => nonsonicFluxInverseTransport hy hp hY (sonicInverseConvolutionOperator _ _ t)) k = _
  dsimp only [nonsonicFluxInverseConvolution]
  rw [fourier_continuousLinearMap _ (sonicInverseConvolutionOperator_integrable _ _), ← map_add,
    sonicInverseConvolutionOperator_fourier]

theorem nonsonicFlux_symbol_right_inverse {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hj : b.2.1 ≠ 0)
    (hY : fluxEnergyY n b ≠ 0) (k : ℝ) :
    (nonsonicFluxConvolution (n := n) hy hp).symbol k * (nonsonicFluxInverseConvolution hy hp hY).symbol k = 1 := by
  rw [nonsonicFluxConvolution_symbol, nonsonicFluxInverseConvolution_symbol]
  apply ContinuousLinearMap.ext
  intro w
  change longitudinalExtractL n (sonicSymbolCLM _ _ _ (physicalFluxChartL n b
    (physicalFluxChartDecode hy hp hY (sonicSymbolInverseCLM _ _ _ (longitudinalEmbedL n w))))) = w
  rw [physicalFluxChart_chartDecode hy hp hY
    (nonsonicSymbolInverse_longitudinal hy hp hj hY _ _ (longitudinalEmbedL_mem n w)),
    sonicSymbolInverse_right, longitudinalExtractL_embed]

theorem nonsonicFlux_symbol_left_inverse {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hj : b.2.1 ≠ 0)
    (hY : fluxEnergyY n b ≠ 0) (k : ℝ) :
    (nonsonicFluxInverseConvolution hy hp hY).symbol k * (nonsonicFluxConvolution (n := n) hy hp).symbol k = 1 := by
  rw [nonsonicFluxConvolution_symbol, nonsonicFluxInverseConvolution_symbol]
  apply ContinuousLinearMap.ext
  intro w
  change physicalFluxChartDecode hy hp hY (sonicSymbolInverseCLM _ _ _
    (longitudinalEmbedL n (longitudinalExtractL n (sonicSymbolCLM _ _ _ (physicalFluxChartL n b w))))) = w
  have hm : sonicSymbolCLM (fluxNaturalState n b) (fluxNaturalState_c_pos hy hp)
      (2 * Real.pi * k) (physicalFluxChartL n b w) ∈ longitudinalCoefficients n :=
    nonsonicSymbol_longitudinal hy hp hj hY (fluxNaturalState_c_pos hy hp)
      (2 * Real.pi * k) (physicalFluxChartL_longitudinal hy hp w)
  rw [longitudinalEmbedL_extract hm, sonicSymbolInverse_left, physicalFluxChartDecode_chart]

/-- Two-sided inverse on every bounded continuous spatial path. The
underlying weighted spatial density identities follow from Fourier uniqueness. -/
def nonsonicFluxConvolutionPathEquiv {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hj : b.2.1 ≠ 0)
    (hY : fluxEnergyY n b ≠ 0) : (ℝ →ᵇ ComplexFluxState) ≃L[ℂ] (ℝ →ᵇ ComplexFluxState) :=
  PolynomialConvolution.equiv (nonsonicFluxConvolution (n := n) hy hp) (nonsonicFluxInverseConvolution hy hp hY)
    (nonsonicFlux_symbol_right_inverse hy hp hj hY) (nonsonicFlux_symbol_left_inverse hy hp hj hY)

theorem nonsonicFluxConvolutionPath_right_inverse {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hj : b.2.1 ≠ 0)
    (hY : fluxEnergyY n b ≠ 0) (f : ℝ →ᵇ ComplexFluxState) :
    (nonsonicFluxConvolution (n := n) hy hp).pathL ((nonsonicFluxInverseConvolution hy hp hY).pathL f) = f :=
  (nonsonicFluxConvolutionPathEquiv hy hp hj hY).apply_symm_apply f

theorem nonsonicFluxConvolutionPath_left_inverse {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hj : b.2.1 ≠ 0)
    (hY : fluxEnergyY n b ≠ 0) (f : ℝ →ᵇ ComplexFluxState) :
    (nonsonicFluxInverseConvolution hy hp hY).pathL ((nonsonicFluxConvolution (n := n) hy hp).pathL f) = f :=
  (nonsonicFluxConvolutionPathEquiv hy hp hj hY).symm_apply_apply f

end BGK

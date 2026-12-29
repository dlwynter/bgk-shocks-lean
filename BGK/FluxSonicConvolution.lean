module

public import BGK.FluxSonicSymbol
public import BGK.PolynomialConvolution

/-! # Weighted spatial kernels for the physical sonic chart factor

The chart inverse is built from the existing Gaussian inverse and an
explicit exponential triangular correction.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter FourierTransform
open scoped Topology Convolution BoundedContinuousFunction

abbrev FluxOperator := ComplexFluxState →L[ℂ] ComplexFluxState

def fluxOperatorSandwich {n : ℕ} (L : CollisionCoefficients n →L[ℂ] ComplexFluxState)
    (R : ComplexFluxState →L[ℂ] CollisionCoefficients n) : CollisionOperator n →L[ℂ] FluxOperator :=
  (ContinuousLinearMap.compL ℂ ComplexFluxState (CollisionCoefficients n) ComplexFluxState L).comp
    ((ContinuousLinearMap.compL ℂ ComplexFluxState (CollisionCoefficients n) (CollisionCoefficients n)).flip R)

@[simp] theorem fluxOperatorSandwich_apply {n : ℕ}
    (L : CollisionCoefficients n →L[ℂ] ComplexFluxState)
    (R : ComplexFluxState →L[ℂ] CollisionCoefficients n) (M : CollisionOperator n) (w : ComplexFluxState) :
    fluxOperatorSandwich L R M w = L (M (R w)) := rfl

def fluxSonicForwardTransport {n : ℕ} {m : ℝ} (_hm : 0 < m) : CollisionOperator n →L[ℂ] FluxOperator :=
  fluxOperatorSandwich (longitudinalExtractL n).toContinuousLinearMap
    (sonicFluxChartL n m).toContinuousLinearMap

def fluxSonicInverseTransport {n : ℕ} {m : ℝ} (hm : 0 < m) : CollisionOperator n →L[ℂ] FluxOperator :=
  fluxOperatorSandwich (sonicFluxChartDecode hm) (longitudinalEmbedL n).toContinuousLinearMap

def fluxSonicForwardBase {n : ℕ} {m : ℝ} (hm : 0 < m) : PolynomialConvolution ComplexFluxState where
  constant := fluxSonicForwardTransport (n := n) hm (sonicInfinityEquiv (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm) : CollisionOperator n)
  density := fun t => fluxSonicForwardTransport (n := n) hm (sonicConvolutionOperator (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm) t)
  integrable := (fluxSonicForwardTransport (n := n) hm).integrable_comp (sonicConvolutionOperator_integrable _ _)
  moments := fun q => weighted_clm_norm_integrable _ (sonicConvolutionOperator_integrable _ _) q
    (sonicConvolutionOperator_weighted_norm_integrable _ _ q)

def fluxSonicInverseBase {n : ℕ} {m : ℝ} (hm : 0 < m) : PolynomialConvolution ComplexFluxState where
  constant := fluxSonicInverseTransport (n := n) hm ((sonicInfinityEquiv (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm)).symm : CollisionOperator n)
  density := fun t => fluxSonicInverseTransport (n := n) hm (sonicInverseConvolutionOperator (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm) t)
  integrable := (fluxSonicInverseTransport (n := n) hm).integrable_comp (sonicInverseConvolutionOperator_integrable _ _)
  moments := fun q => weighted_clm_norm_integrable _ (sonicInverseConvolutionOperator_integrable _ _) q
    (sonicInverseConvolutionOperator_weighted_norm_integrable _ _ q)

theorem fluxSonicForwardBase_symbol {n : ℕ} {m : ℝ} (hm : 0 < m) (k : ℝ) :
    (fluxSonicForwardBase (n := n) hm).symbol k = fluxSonicForwardTransport (n := n) hm
      (sonicSymbolCLM (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm) (2 * Real.pi * k)) := by
  change _ + 𝓕 (fun t => fluxSonicForwardTransport (n := n) hm (sonicConvolutionOperator _ _ t)) k = _
  dsimp only [fluxSonicForwardBase]
  rw [fourier_continuousLinearMap _ (sonicConvolutionOperator_integrable _ _), ← map_add,
    sonicConvolutionOperator_fourier]

theorem fluxSonicInverseBase_symbol {n : ℕ} {m : ℝ} (hm : 0 < m) (k : ℝ) :
    (fluxSonicInverseBase (n := n) hm).symbol k = fluxSonicInverseTransport (n := n) hm
      (sonicSymbolInverseCLM (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm) (2 * Real.pi * k)) := by
  change _ + 𝓕 (fun t => fluxSonicInverseTransport (n := n) hm (sonicInverseConvolutionOperator _ _ t)) k = _
  dsimp only [fluxSonicInverseBase]
  rw [fourier_continuousLinearMap _ (sonicInverseConvolutionOperator_integrable _ _), ← map_add,
    sonicInverseConvolutionOperator_fourier]

def sonicChartLeakOperator {n : ℕ} {m : ℝ} (hm : 0 < m) : FluxOperator :=
  ((sonicChartCenterLeak (n := n) hm).prod (0 : ComplexFluxState →ₗ[ℂ] ℂ × ℂ)).toContinuousLinearMap

theorem sonicChartShear_operator {n : ℕ} {m : ℝ} (hm : 0 < m) (z : ℂ) :
    (sonicChartShear (n := n) hm z : FluxOperator) = 1 + z • sonicChartLeakOperator (n := n) hm := by
  apply ContinuousLinearMap.ext
  intro w
  change (w.1 + z * sonicChartCenterLeak (n := n) hm w, w.2) =
    w + z • (sonicChartCenterLeak (n := n) hm w, (0, 0))
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> simp

theorem characteristicKernel_polynomial_integrable (q : ℕ) :
    Integrable (fun t => (characteristicKernel (-1) t : ℂ) * ((1 + |t|) ^ q : ℝ)) := by
  apply integrable_polynomial_weight_of_moments
  intro p
  have hh : Integrable (fun t => ((characteristicKernel (-1) t * |t| ^ p : ℝ) : ℂ)) :=
    (characteristicKernel_moment_integrable (by norm_num : (-1 : ℝ) ≠ 0) p).ofReal
  simpa only [Complex.ofReal_mul] using hh

def fluxExponentialShear {n : ℕ} {m : ℝ} (hm : 0 < m) (s : ℂ) : PolynomialConvolution ComplexFluxState where
  constant := (sonicChartShear (n := n) hm (-2 * s) : FluxOperator)
  density := fun t => (characteristicKernel (-1) t : ℂ) • (s • sonicChartLeakOperator (n := n) hm)
  integrable := ((ContinuousLinearMap.id ℂ ℂ).smulRight (s • sonicChartLeakOperator (n := n) hm)).integrable_comp
    (characteristicKernel_integrable (by norm_num : (-1 : ℝ) ≠ 0)).ofReal
  moments := fun q => by
    have hh := (characteristicKernel_polynomial_integrable q).norm.mul_const ‖s • sonicChartLeakOperator (n := n) hm‖
    convert hh using 1
    funext t
    simp only [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (show 0 ≤ (1 + |t|) ^ q by positivity)]
    ring

theorem characteristicKernel_fourier_standard (v : ℝ) (hv : v ≠ 0) (k : ℝ) :
    𝓕 (fun t => (characteristicKernel v t : ℂ)) k = characteristicResolvent ((2 * Real.pi * k) * v) := by
  rw [fourier_eq_angularFrequency]
  simpa only [Complex.real_smul] using characteristicKernel_fourier hv (2 * Real.pi * k)

theorem centerResolventMultiplier_eq (k : ℝ) :
    characteristicResolvent (-k) = 1 + centerResolventMultiplier k := by
  unfold characteristicResolvent centerResolventMultiplier
  simp only [Complex.ofReal_neg, mul_neg]
  have hn := kineticSymbolPrefactor_ne k
  simp only [← sub_eq_add_neg]
  field_simp [hn]
  ring

theorem fluxExponentialShear_symbol {n : ℕ} {m : ℝ} (hm : 0 < m) (s : ℂ) (k : ℝ) :
    (fluxExponentialShear (n := n) hm s).symbol k =
      (sonicChartShear (n := n) hm (s * (centerResolventMultiplier (2 * Real.pi * k) - 1)) : FluxOperator) := by
  let L := (ContinuousLinearMap.id ℂ ℂ).smulRight (s • sonicChartLeakOperator (n := n) hm)
  have hh := fourier_continuousLinearMap L
    (characteristicKernel_integrable (by norm_num : (-1 : ℝ) ≠ 0)).ofReal k
  change 𝓕 (fun t => (characteristicKernel (-1) t : ℂ) • (s • sonicChartLeakOperator (n := n) hm)) k =
    (𝓕 (fun t => (characteristicKernel (-1) t : ℂ)) k) • (s • sonicChartLeakOperator (n := n) hm) at hh
  change (sonicChartShear (n := n) hm (-2 * s) : FluxOperator) +
    𝓕 (fun t => (characteristicKernel (-1) t : ℂ) • (s • sonicChartLeakOperator (n := n) hm)) k = _
  rw [hh, characteristicKernel_fourier_standard _ (by norm_num), mul_neg_one, centerResolventMultiplier_eq,
    sonicChartShear_operator, sonicChartShear_operator]
  rw [smul_smul, add_assoc]
  have hsum : (-2 * s) + (1 + centerResolventMultiplier (2 * Real.pi * k)) * s =
      s * (centerResolventMultiplier (2 * Real.pi * k) - 1) := by ring
  rw [← hsum]
  congr 1
  exact (add_smul (-2 * s) ((1 + centerResolventMultiplier (2 * Real.pi * k)) * s)
    (sonicChartLeakOperator (n := n) hm)).symm

def fluxSonicConvolution {n : ℕ} {m : ℝ} (hm : 0 < m) : PolynomialConvolution ComplexFluxState :=
  (fluxSonicForwardBase (n := n) hm).prod (fluxExponentialShear (n := n) hm 1)

def fluxSonicInverseConvolution {n : ℕ} {m : ℝ} (hm : 0 < m) : PolynomialConvolution ComplexFluxState :=
  (fluxExponentialShear (n := n) hm (-1)).prod (fluxSonicInverseBase (n := n) hm)

theorem fluxSonicConvolution_symbol {n : ℕ} {m : ℝ} (hm : 0 < m) (k : ℝ) :
    (fluxSonicConvolution (n := n) hm).symbol k =
      (fluxSonicMatrixEquiv (n := n) hm (2 * Real.pi * k) : FluxOperator) := by
  rw [fluxSonicConvolution, PolynomialConvolution.symbol_prod, fluxSonicForwardBase_symbol,
    fluxExponentialShear_symbol, one_mul]
  apply ContinuousLinearMap.ext
  intro w
  change longitudinalExtractL n
      (sonicSymbolL (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm) (2 * Real.pi * k)
        (sonicFluxChartL n m (sonicChartShear (n := n) hm (centerResolventMultiplier (2 * Real.pi * k) - 1) w))) =
    longitudinalExtractL n (fluxSonicSymbolL hm (2 * Real.pi * k) w)
  rw [fluxSonicSymbol_correction hm]

theorem fluxSonicInverseConvolution_symbol {n : ℕ} {m : ℝ} (hm : 0 < m) (k : ℝ) :
    (fluxSonicInverseConvolution (n := n) hm).symbol k =
      ((fluxSonicMatrixEquiv (n := n) hm (2 * Real.pi * k)).symm : FluxOperator) := by
  rw [fluxSonicInverseConvolution, PolynomialConvolution.symbol_prod, fluxSonicInverseBase_symbol,
    fluxExponentialShear_symbol]
  apply ContinuousLinearMap.ext
  intro w
  change sonicChartShear (n := n) hm (-1 * (centerResolventMultiplier (2 * Real.pi * k) - 1))
    (sonicFluxChartDecode hm (sonicSymbolInverseCLM (sonicNaturalState n m)
      (sonicNaturalState_temperature_pos hm) (2 * Real.pi * k) (longitudinalEmbedL n w))) =
    (fluxSonicMatrixEquiv (n := n) hm (2 * Real.pi * k)).symm w
  rw [fluxSonicMatrixEquiv_inverse hm]
  apply Prod.ext
  · change _ + (-1 * (centerResolventMultiplier (2 * Real.pi * k) - 1)) * _ =
      _ - (centerResolventMultiplier (2 * Real.pi * k) - 1) * _
    ring
  · rfl

/-- Two-sided spatial certification of the actual weighted chart kernels. -/
theorem fluxSonicConvolution_two_sided {n : ℕ} {m : ℝ} (hm : 0 < m) :
    (∀ᵐ t, convolutionProductDensity (fluxSonicConvolution (n := n) hm).constant
      (fluxSonicInverseConvolution (n := n) hm).constant (fluxSonicConvolution (n := n) hm).density
      (fluxSonicInverseConvolution (n := n) hm).density t = 0) ∧
    (∀ᵐ t, convolutionProductDensity (fluxSonicInverseConvolution (n := n) hm).constant
      (fluxSonicConvolution (n := n) hm).constant (fluxSonicInverseConvolution (n := n) hm).density
      (fluxSonicConvolution (n := n) hm).density t = 0) := by
  constructor
  · apply PolynomialConvolution.inverse_spatial
    intro k
    rw [fluxSonicConvolution_symbol, fluxSonicInverseConvolution_symbol]
    apply ContinuousLinearMap.ext
    intro w
    exact (fluxSonicMatrixEquiv hm _).apply_symm_apply w
  · apply PolynomialConvolution.inverse_spatial
    intro k
    rw [fluxSonicConvolution_symbol, fluxSonicInverseConvolution_symbol]
    apply ContinuousLinearMap.ext
    intro w
    exact (fluxSonicMatrixEquiv hm _).symm_apply_apply w

/-- The corrected chart convolution is an actual BCF isomorphism. -/
def fluxSonicConvolutionPathEquiv {n : ℕ} {m : ℝ} (hm : 0 < m) :
    (ℝ →ᵇ ComplexFluxState) ≃L[ℂ] (ℝ →ᵇ ComplexFluxState) :=
  PolynomialConvolution.equiv (fluxSonicConvolution (n := n) hm) (fluxSonicInverseConvolution (n := n) hm)
    (fun k => by
      rw [fluxSonicConvolution_symbol, fluxSonicInverseConvolution_symbol]
      apply ContinuousLinearMap.ext
      intro w
      exact (fluxSonicMatrixEquiv hm _).apply_symm_apply w)
    (fun k => by
      rw [fluxSonicConvolution_symbol, fluxSonicInverseConvolution_symbol]
      apply ContinuousLinearMap.ext
      intro w
      exact (fluxSonicMatrixEquiv hm _).symm_apply_apply w)

theorem fluxSonicConvolutionPath_right_inverse {n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : ℝ →ᵇ ComplexFluxState) :
    (fluxSonicConvolution (n := n) hm).pathL ((fluxSonicInverseConvolution (n := n) hm).pathL f) = f :=
  (fluxSonicConvolutionPathEquiv (n := n) hm).apply_symm_apply f

theorem fluxSonicConvolutionPath_left_inverse {n : ℕ} {m : ℝ} (hm : 0 < m)
    (f : ℝ →ᵇ ComplexFluxState) :
    (fluxSonicInverseConvolution (n := n) hm).pathL ((fluxSonicConvolution (n := n) hm).pathL f) = f :=
  (fluxSonicConvolutionPathEquiv (n := n) hm).symm_apply_apply f

theorem fluxSonicInverseConvolution_mass {n : ℕ} {m : ℝ} (hm : 0 < m) :
    (fluxSonicInverseConvolution (n := n) hm).constant +
      (∫ t, (fluxSonicInverseConvolution (n := n) hm).density t) =
        ((fluxSonicMatrixEquiv (n := n) hm 0).symm : FluxOperator) := by
  have hh := fluxSonicInverseConvolution_symbol (n := n) hm 0
  simpa [PolynomialConvolution.symbol, Real.fourier_eq] using hh

/-- The actual spatial inverse's center-energy mass is exactly `1/D`. -/
theorem fluxSonicInverseConvolution_mass_energy {n : ℕ} {m : ℝ} (hm : 0 < m) :
    (((fluxSonicInverseConvolution (n := n) hm).constant +
      (∫ t, (fluxSonicInverseConvolution (n := n) hm).density t)) (0, (0, 1))).1 =
        (weakDiffusion (gasDimension n) m : ℂ)⁻¹ := by
  rw [fluxSonicInverseConvolution_mass]
  exact fluxSonicMatrixEquiv_inverse_energy hm

end BGK

module

public import BGK.FluxSonicRealPath

/-! # Actual weighted spatial kernels in real physical flux coordinates -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace BGK
open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction

abbrev RealFluxOperator := FluxState →L[ℝ] FluxState

def complexFluxStateL : FluxState →L[ℝ] ComplexFluxState :=
  Complex.ofRealCLM.prodMap (Complex.ofRealCLM.prodMap Complex.ofRealCLM)

def fluxRealPartStateL : ComplexFluxState →L[ℝ] FluxState :=
  Complex.reCLM.prodMap (Complex.reCLM.prodMap Complex.reCLM)

@[simp] theorem fluxRealPartStateL_apply (w : ComplexFluxState) :
    fluxRealPartStateL w = (w.1.re, (w.2.1.re, w.2.2.re)) := rfl

def fluxRealOperatorL : FluxOperator →L[ℝ] RealFluxOperator :=
  ((ContinuousLinearMap.compL ℝ FluxState ComplexFluxState FluxState fluxRealPartStateL).comp
    ((ContinuousLinearMap.compL ℝ FluxState ComplexFluxState ComplexFluxState).flip complexFluxStateL)).comp
      (ContinuousLinearMap.restrictScalarsIsometry ℂ ComplexFluxState ComplexFluxState ℝ ℝ).toContinuousLinearMap

@[simp] theorem fluxRealOperatorL_apply (M : FluxOperator) (w : FluxState) :
    fluxRealOperatorL M w = fluxRealPartStateL (M (complexFluxState w)) := rfl

def fluxRealConvolutionL (K : PolynomialConvolution ComplexFluxState) : FluxPath →L[ℝ] FluxPath :=
  fluxRealPartPathL.comp ((K.pathL.restrictScalars ℝ).comp complexifyFluxPathL)

theorem fluxRealConvolutionL_apply (K : PolynomialConvolution ComplexFluxState) (W : FluxPath) (x : ℝ) :
    fluxEvaluationL x (fluxRealConvolutionL K W) =
      fluxRealOperatorL K.constant (fluxEvaluationL x W) +
        ∫ t, fluxRealOperatorL (K.density t) (fluxEvaluationL (x - t) W) := by
  change fluxRealPartStateL (K.pathL (complexifyFluxPath W) x) = _
  change fluxRealPartStateL (K.constant (complexifyFluxPath W x) +
    ∫ t, K.density t (complexifyFluxPath W (x - t))) = _
  rw [map_add, ← fluxRealPartStateL.integral_comp_comm
    (operatorKernel_path_integrable K.integrable (complexifyFluxPath W) x)]
  simp_rw [complexifyFluxPath_apply]
  rfl

theorem fluxRealConvolutionL_integrable (K : PolynomialConvolution ComplexFluxState) :
    Integrable (fun t => fluxRealOperatorL (K.density t)) := fluxRealOperatorL.integrable_comp K.integrable

theorem fluxRealConvolutionL_weighted_integrable (K : PolynomialConvolution ComplexFluxState) (q : ℕ) :
    Integrable (fun t => ‖fluxRealOperatorL (K.density t)‖ * (1 + |t|) ^ q) :=
  weighted_clm_norm_integrable fluxRealOperatorL K.integrable q (K.moments q)

theorem fluxSonicPhysicalL_eq_realConvolution {n : ℕ} {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ) :
    fluxSonicPhysicalL (n := n) κ hκ m = fluxRealConvolutionL (fluxSonicConvolution (n := n) hm) := by
  apply ContinuousLinearMap.ext
  intro W
  simp only [fluxRealConvolutionL, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', complexifyFluxPathL_apply]
  rw [fluxSonicConvolution_complexify hκ hm hA, fluxRealPartPathL_complexify]

/-- The actual longitudinal Frechet derivative, with its invertible
physical weighted factor, equals the center-resolvent composition as an
identity of bounded real path operators. -/
theorem fderiv_longitudinalFlux_sonic_factorization {n : ℕ} {κ m : ℝ}
    (hκ : 0 < κ) (hm : 0 < m) (J : CollisionIndex n → ℝ)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ) :
    (longitudinalMomentPathL n).comp
        (fderiv ℝ (fullFluxPathMomentOperator κ hκ J) (sonicFluxPath n m)) =
      (fluxRealConvolutionL (fluxSonicConvolution (n := n) hm)).comp fluxCenterResolventL := by
  rw [fderiv_fullFluxPathMomentOperator_sonic_factorization hκ hm J hA,
    ← ContinuousLinearMap.comp_assoc, ← fluxSonicPhysicalL_eq_realConvolution hκ hm hA]
  rfl

/-- The real inverse has an actual constant-plus-integrable-kernel formula.
Both constant and density are obtained by explicit bounded coordinate maps. -/
theorem fluxSonicPhysicalInverseL_convolution {n : ℕ} {m : ℝ} (hm : 0 < m)
    (W : FluxPath) (x : ℝ) :
    fluxEvaluationL x (fluxSonicPhysicalInverseL (n := n) hm W) =
      fluxRealOperatorL (fluxSonicInverseConvolution (n := n) hm).constant (fluxEvaluationL x W) +
      ∫ t, fluxRealOperatorL ((fluxSonicInverseConvolution (n := n) hm).density t) (fluxEvaluationL (x - t) W) :=
  fluxRealConvolutionL_apply _ W x

theorem fluxSonicPhysicalInverse_weighted_integrable {n : ℕ} {m : ℝ} (hm : 0 < m) (q : ℕ) :
    Integrable (fun t => ‖fluxRealOperatorL ((fluxSonicInverseConvolution (n := n) hm).density t)‖ * (1 + |t|) ^ q) :=
  fluxRealConvolutionL_weighted_integrable _ q

/-- The center-energy mass of the same real spatial inverse is `1/D`. -/
theorem fluxSonicPhysicalInverse_mass_energy {n : ℕ} {m : ℝ} (hm : 0 < m) :
    ((fluxRealOperatorL (fluxSonicInverseConvolution (n := n) hm).constant +
      ∫ t, fluxRealOperatorL ((fluxSonicInverseConvolution (n := n) hm).density t)) (0, (0, 1))).1 =
        (weakDiffusion (gasDimension n) m)⁻¹ := by
  rw [fluxRealOperatorL.integral_comp_comm (fluxSonicInverseConvolution (n := n) hm).integrable,
    ← map_add]
  have hh := congrArg Complex.re (fluxSonicInverseConvolution_mass_energy (n := n) hm)
  simp only [fluxRealOperatorL_apply, fluxRealPartStateL_apply, complexFluxState,
    Complex.ofReal_zero, Complex.ofReal_one]
  simpa only [← Complex.ofReal_inv, Complex.ofReal_re] using hh

end BGK

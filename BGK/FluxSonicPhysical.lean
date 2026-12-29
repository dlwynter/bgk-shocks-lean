module

public import BGK.FluxSonicConvolution
public import BGK.GaussianColumnConvolution

/-! # The weighted chart convolution is the actual physical path factor -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter FourierTransform
open scoped Topology BoundedContinuousFunction

abbrev complexFluxState (w : FluxState) : ComplexFluxState :=
  ((w.1 : ℂ), ((w.2.1 : ℂ), (w.2.2 : ℂ)))

def fluxRankPath (w : FluxState) (q : ScalarPath) : FluxPath :=
  (w.1 • q, (w.2.1 • q, w.2.2 • q))

theorem fluxEvaluationL_rank (w : FluxState) (q : ScalarPath) (x : ℝ) :
    fluxEvaluationL x (fluxRankPath w q) = q x • w := by
  apply Prod.ext
  · change w.1 * q x = q x * w.1; ring
  · apply Prod.ext <;> change _ * q x = q x * _ <;> ring

theorem sonicChartSourceL_rank_profile {n : ℕ} {κ m : ℝ} (hκ : 0 < κ)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ)
    (w : FluxState) (q : ScalarPath) (x : ℝ) (ξ : Velocity n) :
    gaussianProfile κ (sonicChartSourceL κ hκ m (fluxRankPath w q)) x ξ = q x *
      (naturalMaxwellian (sonicNaturalState n m) ξ *
        naturalPhase (fderiv ℝ (fluxNaturalState n) (sonicFluxState n m) w) ξ) := by
  unfold gaussianProfile
  rw [sonicChartSourceL_apply hκ hA, fluxEvaluationL_rank, map_smul]
  rw [show naturalPhase ((q x) • (fderiv ℝ (fluxNaturalState n) (sonicFluxState n m) w)) ξ =
      q x * naturalPhase (fderiv ℝ (fluxNaturalState n) (sonicFluxState n m) w) ξ from
    (naturalPhaseL ξ).map_smul _ _]
  have he : Real.exp (-κ * squaredSpeed ξ) * Real.exp (κ * squaredSpeed ξ) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  linear_combination (q x * (naturalMaxwellian (sonicNaturalState n m) ξ *
    naturalPhase (fderiv ℝ (fluxNaturalState n) (sonicFluxState n m) w) ξ)) * he

def fluxFullRowL (n : ℕ) (i : CollisionIndex n) : ComplexFluxState →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp (longitudinalEmbedL n).toContinuousLinearMap

@[simp] theorem fluxFullRowL_apply (n : ℕ) (i : CollisionIndex n) (w : ComplexFluxState) :
    fluxFullRowL n i w = longitudinalEmbedL n w i := rfl

theorem fluxFullRowL_symbol {n : ℕ} {m : ℝ} (hm : 0 < m) (i : CollisionIndex n)
    (w : ComplexFluxState) (k : ℝ) :
    fluxFullRowL n i ((fluxSonicConvolution (n := n) hm).symbol k w) =
      fluxSonicSymbolL hm (2 * Real.pi * k) w i := by
  rw [fluxSonicConvolution_symbol]
  change longitudinalEmbedL n (longitudinalExtractL n (fluxSonicSymbolL hm _ w)) i = _
  rw [longitudinalEmbedL_extract (fluxSonicSymbol_longitudinal hm _ w)]

theorem bgkConvolutionKernel_integrable {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (p : ℕ) (a : CollisionCoefficients n) (i : CollisionIndex n) :
    Integrable (velocityConvolutionKernel (bgkConvolutionWeight η p a i)) := by
  simpa only [pow_zero, Complex.ofReal_one, mul_one] using bgkConvolutionKernel_all_moments hc p 0 a i

theorem fluxSonicConvolution_center_column {n : ℕ} {m : ℝ} (hm : 0 < m)
    (q : ScalarPath) (i : CollisionIndex n) (x : ℝ) :
    fluxFullRowL n i ((fluxSonicConvolution (n := n) hm).pathL
      (PolynomialConvolution.columnPath (1, (0, 0)) (complexifyScalarPath q)) x) =
      (velocityMomentSymbol (sonicNaturalState n m) 0 (sonicCenterCoefficients n m) i +
        velocityMomentSymbol (sonicNaturalState n m) 1 (sonicCenterCoefficients n m) i) * (q x : ℂ) -
      ∫ t, velocityConvolutionKernel (bgkConvolutionWeight (sonicNaturalState n m) 2
        (sonicCenterCoefficients n m) i) t * (q (x - t) : ℂ) := by
  let J := velocityConvolutionKernel (bgkConvolutionWeight (sonicNaturalState n m) 2 (sonicCenterCoefficients n m) i)
  have hJ := bgkConvolutionKernel_integrable (sonicNaturalState_temperature_pos hm) 2 (sonicCenterCoefficients n m) i
  have hs (k : ℝ) : fluxFullRowL n i ((fluxSonicConvolution (n := n) hm).symbol k (1, (0, 0))) =
      (velocityMomentSymbol (sonicNaturalState n m) 0 (sonicCenterCoefficients n m) i +
        velocityMomentSymbol (sonicNaturalState n m) 1 (sonicCenterCoefficients n m) i) + 𝓕 (fun t => -J t) k := by
    rw [fluxFullRowL_symbol]
    have hz : fluxSonicSymbolL hm (2 * Real.pi * k) (1, (0, 0)) =
        centerSymbol (sonicNaturalState n m) (2 * Real.pi * k) (sonicCenterCoefficients n m) := by
      simp [fluxSonicSymbolL, sonicFluxChartL]
    rw [hz, centerSymbol_convolution_representation (sonicNaturalState_temperature_pos hm), fourier_eq_angularFrequency]
    simp only [neg_mul, integral_neg, sub_eq_add_neg, J]
  have hh := PolynomialConvolution.pathL_column (fluxSonicConvolution (n := n) hm) (fluxFullRowL n i)
    (1, (0, 0)) _ hJ.neg hs (complexifyScalarPath q) x
  simpa only [complexifyScalarPath_apply, Pi.neg_apply, neg_mul, integral_neg, sub_eq_add_neg, J] using hh

theorem fluxSonicConvolution_noncenter_column {n : ℕ} {m : ℝ} (hm : 0 < m)
    (w : FluxState) (hw : w.1 = 0) (q : ScalarPath) (i : CollisionIndex n) (x : ℝ) :
    fluxFullRowL n i ((fluxSonicConvolution (n := n) hm).pathL
      (PolynomialConvolution.columnPath (complexFluxState w) (complexifyScalarPath q)) x) =
      -velocityMomentSymbol (sonicNaturalState n m) 0 (naturalDirectionCoefficients
        (fderiv ℝ (fluxNaturalState n) (sonicFluxState n m) w)) i * (q x : ℂ) +
      ∫ t, velocityConvolutionKernel (bgkConvolutionWeight (sonicNaturalState n m) 1
        (naturalDirectionCoefficients (fderiv ℝ (fluxNaturalState n) (sonicFluxState n m) w)) i) t * (q (x - t) : ℂ) := by
  let a := naturalDirectionCoefficients (fderiv ℝ (fluxNaturalState n) (sonicFluxState n m) w)
  have hJ := bgkConvolutionKernel_integrable (sonicNaturalState_temperature_pos hm) 1 a i
  apply PolynomialConvolution.pathL_column _ _ _ _ hJ
  intro k
  rw [fluxFullRowL_symbol]
  have hz : fluxSonicSymbolL hm (2 * Real.pi * k) (complexFluxState w) =
      kineticSymbol (sonicNaturalState n m) (2 * Real.pi * k) a := by
    change kineticSymbol (sonicNaturalState n m) _ (sonicFluxChartL n m (0, ((w.2.1 : ℂ), (w.2.2 : ℂ)))) +
      (w.1 : ℂ) • centerSymbol _ _ _ = _
    have he : (0, ((w.2.1 : ℂ), (w.2.2 : ℂ))) = complexFluxState w := by simp [complexFluxState, hw]
    rw [he, hw, Complex.ofReal_zero, zero_smul, add_zero, sonicFluxChartL_real]
  rw [hz, kineticSymbol_convolution_representation (sonicNaturalState_temperature_pos hm), fourier_eq_angularFrequency]

theorem fluxSonicConvolution_center_physical {n : ℕ} {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ)
    (q : ScalarPath) (i : CollisionIndex n) (x : ℝ) :
    fluxFullRowL n i ((fluxSonicConvolution (n := n) hm).pathL
      (PolynomialConvolution.columnPath (1, (0, 0)) (complexifyScalarPath q)) x) =
      (fluxSonicFactorL κ hκ m (fluxRankPath (1, (0, 0)) q) i x : ℂ) := by
  rw [fluxSonicConvolution_center_column hm]
  have hP : fluxCenterPathL (fluxRankPath (1, (0, 0)) q) = fluxRankPath (1, (0, 0)) q := by
    simp [fluxRankPath]
  change _ = ((gaussianBGKMomentL κ hκ (collisionMomentIndex i)
      (sonicChartSourceL κ hκ m (fluxRankPath (1, (0, 0)) q - fluxCenterPathL (fluxRankPath (1, (0, 0)) q))) x +
    gaussianCenterMomentL κ hκ (collisionMomentIndex i)
      (sonicChartSourceL κ hκ m (fluxCenterPathL (fluxRankPath (1, (0, 0)) q))) x : ℝ) : ℂ)
  rw [hP, sub_self, map_zero, map_zero]
  simp only [zero_apply, zero_add]
  exact (gaussianCenter_column_convolution hκ (sonicNaturalState_temperature_pos hm) q
    (sonicChartSourceL_rank_profile hκ hA (1, (0, 0)) q) i x).symm

theorem fluxSonicConvolution_noncenter_physical {n : ℕ} {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ)
    (w : FluxState) (hw : w.1 = 0) (q : ScalarPath) (i : CollisionIndex n) (x : ℝ) :
    fluxFullRowL n i ((fluxSonicConvolution (n := n) hm).pathL
      (PolynomialConvolution.columnPath (complexFluxState w) (complexifyScalarPath q)) x) =
      (fluxSonicFactorL κ hκ m (fluxRankPath w q) i x : ℂ) := by
  rw [fluxSonicConvolution_noncenter_column hm w hw]
  have hP : fluxCenterPathL (fluxRankPath w q) = 0 := by
    simp [fluxRankPath, hw]
  change _ = ((gaussianBGKMomentL κ hκ (collisionMomentIndex i)
      (sonicChartSourceL κ hκ m (fluxRankPath w q - fluxCenterPathL (fluxRankPath w q))) x +
    gaussianCenterMomentL κ hκ (collisionMomentIndex i)
      (sonicChartSourceL κ hκ m (fluxCenterPathL (fluxRankPath w q))) x : ℝ) : ℂ)
  rw [hP, sub_zero, map_zero, map_zero]
  simp only [zero_apply, add_zero]
  exact (gaussianKinetic_column_convolution hκ (sonicNaturalState_temperature_pos hm) q
    (sonicChartSourceL_rank_profile hκ hA w q) i x).symm

def complexifyFluxPath (W : FluxPath) : ℝ →ᵇ ComplexFluxState :=
  PolynomialConvolution.columnPath (1, (0, 0)) (complexifyScalarPath W.1) +
  PolynomialConvolution.columnPath (0, (1, 0)) (complexifyScalarPath W.2.1) +
  PolynomialConvolution.columnPath (0, (0, 1)) (complexifyScalarPath W.2.2)

@[simp] theorem complexifyFluxPath_apply (W : FluxPath) (x : ℝ) :
    complexifyFluxPath W x = complexFluxState (fluxEvaluationL x W) := by
  simp [complexifyFluxPath, fluxEvaluationL, complexFluxState, Prod.mk_add_mk]

/-- Identification on every bounded continuous input path, with every
collision output (including all transverse momenta). -/
theorem fluxSonicConvolution_physical {n : ℕ} {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ)
    (W : FluxPath) (i : CollisionIndex n) (x : ℝ) :
    longitudinalEmbedL n ((fluxSonicConvolution (n := n) hm).pathL (complexifyFluxPath W) x) i =
      (fluxSonicFactorL κ hκ m W i x : ℂ) := by
  have hW : W = fluxRankPath (1, (0, 0)) W.1 + fluxRankPath (0, (1, 0)) W.2.1 +
      fluxRankPath (0, (0, 1)) W.2.2 := by
    simp [fluxRankPath]
  change fluxFullRowL n i ((fluxSonicConvolution (n := n) hm).pathL (complexifyFluxPath W) x) = _
  conv_rhs => rw [hW]
  simp only [complexifyFluxPath, map_add, add_apply, Pi.add_apply, Complex.ofReal_add]
  have hj := fluxSonicConvolution_noncenter_physical hκ hm hA (0, (1, 0)) rfl W.2.1 i x
  have hp := fluxSonicConvolution_noncenter_physical hκ hm hA (0, (0, 1)) rfl W.2.2 i x
  simp only [complexFluxState, Complex.ofReal_zero, Complex.ofReal_one] at hj hp
  rw [fluxSonicConvolution_center_physical hκ hm hA, hj, hp]

end BGK

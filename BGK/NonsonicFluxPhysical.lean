module

public import BGK.NonsonicFluxConvolution
public import BGK.FluxSonicPhysical

/-! # Identification of the nonsonic inverse's forward operator with BGK -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter FourierTransform
open scoped Topology BoundedContinuousFunction

def constantChartSourceL {n : ℕ} (κ : ℝ) (hκ : 0 < κ) (b : FluxState) :
    FluxPath →L[ℝ] GaussianSourceSpace n :=
  (continuousMultilinearCurryFin1 ℝ (NaturalPath n) (GaussianSourceSpace n)
    (naturalSourceJet κ hκ 1 (fluxNaturalPath n (constantFluxPath b.1 b.2.1 b.2.2)))).comp
      (fderiv ℝ (fluxNaturalPath n) (constantFluxPath b.1 b.2.1 b.2.2))

theorem constantChartSourceL_rank_profile {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {b : FluxState} (hA : constantFluxPath b.1 b.2.1 b.2.2 ∈ FluxPathGaussianDomain n κ)
    (w : FluxState) (q : ScalarPath) (x : ℝ) (ξ : Velocity n) :
    gaussianProfile κ (constantChartSourceL κ hκ b (fluxRankPath w q)) x ξ = q x *
      (naturalMaxwellian (fluxNaturalState n b) ξ * naturalPhase (fderiv ℝ (fluxNaturalState n) b w) ξ) := by
  change gaussianProfile κ (naturalSourceJet κ hκ 1
    (fluxNaturalPath n (constantFluxPath b.1 b.2.1 b.2.2))
    (Fin.snoc 0 (fderiv ℝ (fluxNaturalPath n) (constantFluxPath b.1 b.2.1 b.2.2)
      (fluxRankPath w q)))) x ξ = _
  rw [gaussianProfile_naturalSourceJet_one hκ (naturalPathInterior_valid hA.2)]
  unfold naturalFirstVariation
  rw [fluxNaturalPath_eq_state hA.1, fderiv_fluxNaturalPath_apply hA.1,
    fluxEvaluationL_constant, fluxEvaluationL_rank, map_smul]
  rw [show naturalPhase ((q x) • (fderiv ℝ (fluxNaturalState n) b w)) ξ =
    q x * naturalPhase (fderiv ℝ (fluxNaturalState n) b w) ξ from (naturalPhaseL ξ).map_smul _ _]
  ring

theorem nonsonicFluxFullRowL_symbol {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hj : b.2.1 ≠ 0)
    (hY : fluxEnergyY n b ≠ 0) (i : CollisionIndex n) (w : ComplexFluxState) (k : ℝ) :
    fluxFullRowL n i ((nonsonicFluxConvolution (n := n) hy hp).symbol k w) =
      kineticSymbol (fluxNaturalState n b) (2 * Real.pi * k) (physicalFluxChartL n b w) i := by
  rw [nonsonicFluxConvolution_symbol]
  change longitudinalEmbedL n (longitudinalExtractL n
    (sonicSymbolCLM _ _ _ (physicalFluxChartL n b w))) i = _
  rw [nonsonicSymbol_apply hy hp hj hY, longitudinalEmbedL_extract
    (physicalKineticSymbol_longitudinal b _ (physicalFluxChartL_longitudinal hy hp w))]

theorem nonsonicFluxConvolution_column {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hj : b.2.1 ≠ 0)
    (hY : fluxEnergyY n b ≠ 0) (w : FluxState) (q : ScalarPath) (i : CollisionIndex n) (x : ℝ) :
    fluxFullRowL n i ((nonsonicFluxConvolution (n := n) hy hp).pathL
      (PolynomialConvolution.columnPath (complexFluxState w) (complexifyScalarPath q)) x) =
      -velocityMomentSymbol (fluxNaturalState n b) 0 (fluxChartDirection n b w) i * (q x : ℂ) +
      ∫ t, velocityConvolutionKernel (bgkConvolutionWeight (fluxNaturalState n b) 1
        (fluxChartDirection n b w) i) t * (q (x - t) : ℂ) := by
  have hJ := bgkConvolutionKernel_integrable (fluxNaturalState_c_pos hy hp) 1 (fluxChartDirection n b w) i
  apply PolynomialConvolution.pathL_column _ _ _ _ hJ
  intro k
  rw [nonsonicFluxFullRowL_symbol hy hp hj hY, physicalFluxChartL_real,
    kineticSymbol_convolution_representation (fluxNaturalState_c_pos hy hp), fourier_eq_angularFrequency]

theorem nonsonicFluxConvolution_column_physical {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {b : FluxState} (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hj : b.2.1 ≠ 0)
    (hY : fluxEnergyY n b ≠ 0)
    (hA : constantFluxPath b.1 b.2.1 b.2.2 ∈ FluxPathGaussianDomain n κ)
    (w : FluxState) (q : ScalarPath) (i : CollisionIndex n) (x : ℝ) :
    fluxFullRowL n i ((nonsonicFluxConvolution (n := n) hy hp).pathL
      (PolynomialConvolution.columnPath (complexFluxState w) (complexifyScalarPath q)) x) =
      (fluxMomentDerivative κ hκ (constantFluxPath b.1 b.2.1 b.2.2) (fluxRankPath w q) i x : ℂ) := by
  rw [nonsonicFluxConvolution_column hy hp hj hY]
  change _ = (gaussianBGKMomentL κ hκ (collisionMomentIndex i)
    (constantChartSourceL κ hκ b (fluxRankPath w q)) x : ℂ)
  exact (gaussianKinetic_column_convolution hκ (fluxNaturalState_c_pos hy hp) q
    (constantChartSourceL_rank_profile hκ hA w q) i x).symm

/-- Identity of actual spatial operators, on arbitrary bounded continuous
paths and for all collision equations, including transverse outputs. -/
theorem nonsonicFluxConvolution_physical {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {b : FluxState} (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hj : b.2.1 ≠ 0)
    (hY : fluxEnergyY n b ≠ 0)
    (hA : constantFluxPath b.1 b.2.1 b.2.2 ∈ FluxPathGaussianDomain n κ)
    (W : FluxPath) (i : CollisionIndex n) (x : ℝ) :
    longitudinalEmbedL n ((nonsonicFluxConvolution (n := n) hy hp).pathL (complexifyFluxPath W) x) i =
      (fluxMomentDerivative κ hκ (constantFluxPath b.1 b.2.1 b.2.2) W i x : ℂ) := by
  have hW : W = fluxRankPath (1, (0, 0)) W.1 + fluxRankPath (0, (1, 0)) W.2.1 +
      fluxRankPath (0, (0, 1)) W.2.2 := by simp [fluxRankPath]
  change fluxFullRowL n i ((nonsonicFluxConvolution (n := n) hy hp).pathL (complexifyFluxPath W) x) = _
  conv_rhs => rw [hW]
  simp only [complexifyFluxPath, map_add, add_apply, Pi.add_apply, Complex.ofReal_add]
  have hy' := nonsonicFluxConvolution_column_physical hκ hy hp hj hY hA (1, (0, 0)) W.1 i x
  have hj' := nonsonicFluxConvolution_column_physical hκ hy hp hj hY hA (0, (1, 0)) W.2.1 i x
  have hp' := nonsonicFluxConvolution_column_physical hκ hy hp hj hY hA (0, (0, 1)) W.2.2 i x
  simp only [complexFluxState, Complex.ofReal_zero, Complex.ofReal_one] at hy' hj' hp'
  rw [hy', hj', hp']

end BGK

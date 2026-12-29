module

public import BGK.FluxSonicPathFactorization
public import BGK.BGKConvolutionAction

/-! # Gaussian source columns as actual convolutions on bounded paths -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

def complexifyScalarPath (q : ScalarPath) : ℝ →ᵇ ℂ :=
  Complex.ofRealCLM.compLeftContinuousBounded ℝ q

@[simp] theorem complexifyScalarPath_apply (q : ScalarPath) (x : ℝ) :
    complexifyScalarPath q x = (q x : ℂ) := rfl

theorem complexTransportAverage_ofReal (v : ℝ) (q : ℝ → ℝ) (x : ℝ) :
    complexTransportAverage v (fun y => (q y : ℂ)) x = (transportAverage v q x : ℂ) := by
  unfold complexTransportAverage transportAverage exponentialAverage
  calc
    _ = ∫ s in Ioi (0 : ℝ), ((Real.exp (-s) * q (x - v * s) : ℝ) : ℂ) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun s => (Complex.ofReal_mul _ _).symm
    _ = _ := integral_ofReal

theorem transportAverage_mul_const (v : ℝ) (q : ℝ → ℝ) (c x : ℝ) :
    transportAverage v (fun y => q y * c) x = transportAverage v q x * c := by
  unfold transportAverage exponentialAverage
  simp_rw [← mul_assoc]
  exact integral_mul_const c _

/-- A Gaussian source column transports by the actual scalar characteristic
average, with all velocity-dependent factors retained. -/
theorem gaussianProfile_transport_column {n : ℕ} {κ : ℝ} {η h : NaturalState n}
    {F : GaussianSourceSpace n} (q : ScalarPath)
    (hF : ∀ x ξ, gaussianProfile κ F x ξ = q x *
      (naturalMaxwellian η ξ * naturalPhase h ξ)) (x : ℝ) (ξ : Velocity n) :
    gaussianProfile κ (gaussianTransportL n F) x ξ =
      transportAverage (ξ 0) q x * (naturalMaxwellian η ξ * naturalPhase h ξ) := by
  rw [gaussianProfile_transport]
  simp_rw [hF]
  exact transportAverage_mul_const _ _ _ _

/-- Every binomial velocity moment of a source column agrees with the
constructed spatial density on arbitrary bounded continuous scalar paths. -/
theorem gaussianColumn_convolution {n : ℕ} {κ : ℝ} {η h : NaturalState n}
    (hc : 0 < η.2.2) {F : GaussianSourceSpace n} (q : ScalarPath)
    (hF : ∀ x ξ, gaussianProfile κ F x ξ = q x *
      (naturalMaxwellian η ξ * naturalPhase h ξ)) (p : ℕ) (i : CollisionIndex n) (x : ℝ) :
    ((∫ ξ, collisionWeight i ξ * (1 + ξ 0) ^ p *
      gaussianProfile κ (gaussianTransportL n F) x ξ ∂velocityMeasure n : ℝ) : ℂ) =
      ∫ t, velocityConvolutionKernel (bgkConvolutionWeight η p (naturalDirectionCoefficients h) i) t *
        (q (x - t) : ℂ) := by
  change _ = ∫ t, velocityConvolutionKernel (bgkConvolutionWeight η p (naturalDirectionCoefficients h) i) t *
    complexifyScalarPath q (x - t)
  rw [bgkConvolutionKernel_action hc]
  calc
    _ = ∫ ξ, ((collisionWeight i ξ * (1 + ξ 0) ^ p *
        gaussianProfile κ (gaussianTransportL n F) x ξ : ℝ) : ℂ) ∂velocityMeasure n := integral_ofReal.symm
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun ξ => by
        dsimp only
        rw [gaussianProfile_transport_column q hF]
        change _ = bgkConvolutionWeight η p (naturalDirectionCoefficients h) i ξ *
          complexTransportAverage (ξ 0) (fun y => (q y : ℂ)) x
        rw [complexTransportAverage_ofReal]
        unfold bgkConvolutionWeight
        rw [collisionPolynomial_naturalDirection]
        simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_one]
        ring

/-- Non-transported source moments retain the actual Gaussian moment
matrix; the scalar path value factors out of the velocity integral. -/
theorem gaussianSource_column_moment {n : ℕ} {κ : ℝ} {η h : NaturalState n}
    {F : GaussianSourceSpace n} (q : ScalarPath)
    (hF : ∀ x ξ, gaussianProfile κ F x ξ = q x *
      (naturalMaxwellian η ξ * naturalPhase h ξ)) (p : ℕ) (i : CollisionIndex n) (x : ℝ) :
    ((∫ ξ, (ξ 0) ^ p * collisionWeight i ξ * gaussianProfile κ F x ξ
      ∂velocityMeasure n : ℝ) : ℂ) =
      velocityMomentSymbol η p (naturalDirectionCoefficients h) i * (q x : ℂ) := by
  rw [velocityMomentSymbol_naturalDirection]
  simp_rw [hF]
  have he (ξ : Velocity n) : (ξ 0) ^ p * collisionWeight i ξ *
      (q x * (naturalMaxwellian η ξ * naturalPhase h ξ)) =
      ((ξ 0) ^ p * collisionWeight i ξ * (naturalMaxwellian η ξ * naturalPhase h ξ)) * q x := by ring
  simp_rw [he]
  rw [integral_mul_const, Complex.ofReal_mul]
  rfl

theorem gaussianKinetic_column_convolution {n : ℕ} {κ : ℝ} {η h : NaturalState n}
    (hκ : 0 < κ) (hc : 0 < η.2.2) {F : GaussianSourceSpace n} (q : ScalarPath)
    (hF : ∀ x ξ, gaussianProfile κ F x ξ = q x *
      (naturalMaxwellian η ξ * naturalPhase h ξ)) (i : CollisionIndex n) (x : ℝ) :
    (gaussianBGKMomentL κ hκ (collisionMomentIndex i) F x : ℂ) =
      -velocityMomentSymbol η 0 (naturalDirectionCoefficients h) i * (q x : ℂ) +
        ∫ t, velocityConvolutionKernel (bgkConvolutionWeight η 1 (naturalDirectionCoefficients h) i) t *
          (q (x - t) : ℂ) := by
  have ht : Integrable (fun ξ => collisionWeight i ξ * (1 + ξ 0) ^ 1 *
      gaussianProfile κ (gaussianTransportL n F) x ξ) (velocityMeasure n) := by
    convert (gaussianProfile_moment_integrable hκ (collisionMomentIndex i) (gaussianTransportL n F) x).add
      (gaussianProfile_flux_integrable hκ (collisionMomentIndex i) (gaussianTransportL n F) x) using 1
    funext ξ
    simp only [Pi.add_apply, pow_one, collisionWeight]
    ring
  have hi0 : Integrable (fun ξ => collisionWeight i ξ * gaussianProfile κ F x ξ) (velocityMeasure n) :=
    gaussianProfile_moment_integrable hκ (collisionMomentIndex i) F x
  have h0 := gaussianSource_column_moment q hF 0 i x
  simp only [pow_zero, one_mul] at h0
  rw [gaussianBGKMomentL_combined hκ]
  have he (ξ : Velocity n) : momentWeight (collisionMomentIndex i) ξ *
      ((1 + ξ 0) * gaussianProfile κ (gaussianTransportL n F) x ξ - gaussianProfile κ F x ξ) =
      collisionWeight i ξ * (1 + ξ 0) ^ 1 * gaussianProfile κ (gaussianTransportL n F) x ξ -
        collisionWeight i ξ * gaussianProfile κ F x ξ := by
    unfold collisionWeight
    ring
  simp_rw [he]
  rw [integral_sub ht hi0,
    Complex.ofReal_sub, gaussianColumn_convolution hc q hF 1 i x, h0]
  ring

theorem gaussianCenter_column_convolution {n : ℕ} {κ : ℝ} {η h : NaturalState n}
    (hκ : 0 < κ) (hc : 0 < η.2.2) {F : GaussianSourceSpace n} (q : ScalarPath)
    (hF : ∀ x ξ, gaussianProfile κ F x ξ = q x *
      (naturalMaxwellian η ξ * naturalPhase h ξ)) (i : CollisionIndex n) (x : ℝ) :
    (gaussianCenterMomentL κ hκ (collisionMomentIndex i) F x : ℂ) =
      (velocityMomentSymbol η 0 (naturalDirectionCoefficients h) i +
        velocityMomentSymbol η 1 (naturalDirectionCoefficients h) i) * (q x : ℂ) -
        ∫ t, velocityConvolutionKernel (bgkConvolutionWeight η 2 (naturalDirectionCoefficients h) i) t *
          (q (x - t) : ℂ) := by
  have ht : Integrable (fun ξ => collisionWeight i ξ * (1 + ξ 0) ^ 2 *
      gaussianProfile κ (gaussianTransportL n F) x ξ) (velocityMeasure n) := by
    convert ((gaussianProfile_moment_integrable hκ (collisionMomentIndex i) (gaussianTransportL n F) x).add
      ((gaussianProfile_flux_integrable hκ (collisionMomentIndex i) (gaussianTransportL n F) x).const_mul 2)).add
      (gaussianProfile_velocityMoment_integrable hκ 2 (collisionMomentIndex i) (gaussianTransportL n F) x) using 1
    funext ξ
    simp only [Pi.add_apply, collisionWeight]
    ring
  have hi0 : Integrable (fun ξ => collisionWeight i ξ * gaussianProfile κ F x ξ) (velocityMeasure n) :=
    gaussianProfile_moment_integrable hκ (collisionMomentIndex i) F x
  have h0 := gaussianSource_column_moment q hF 0 i x
  have hi1 : Integrable (fun ξ => ξ 0 * collisionWeight i ξ * gaussianProfile κ F x ξ) (velocityMeasure n) :=
    gaussianProfile_flux_integrable hκ (collisionMomentIndex i) F x
  have h1 := gaussianSource_column_moment q hF 1 i x
  simp only [pow_zero, one_mul] at h0
  simp only [pow_one] at h1
  rw [gaussianCenterMomentL_apply, gaussianCenterMoment]
  have he (ξ : Velocity n) : momentWeight (collisionMomentIndex i) ξ *
      (-(1 + ξ 0) * ((1 + ξ 0) * gaussianProfile κ (gaussianTransportL n F) x ξ - gaussianProfile κ F x ξ)) =
      (collisionWeight i ξ * gaussianProfile κ F x ξ + ξ 0 * collisionWeight i ξ * gaussianProfile κ F x ξ) -
        collisionWeight i ξ * (1 + ξ 0) ^ 2 * gaussianProfile κ (gaussianTransportL n F) x ξ := by
    unfold collisionWeight
    ring
  simp_rw [he]
  have hi01 : Integrable (fun ξ => collisionWeight i ξ * gaussianProfile κ F x ξ +
      ξ 0 * collisionWeight i ξ * gaussianProfile κ F x ξ) (velocityMeasure n) := hi0.add hi1
  rw [integral_sub hi01 ht, integral_add hi0 hi1,
    Complex.ofReal_sub, Complex.ofReal_add, gaussianColumn_convolution hc q hF 2 i x, h0, h1]
  ring

/-- The actual sonic center source satisfies the rank-one hypothesis above. -/
theorem sonicChartSourceL_center_profile {n : ℕ} {κ m : ℝ} (hκ : 0 < κ)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ) (W : FluxPath) (x : ℝ) (ξ : Velocity n) :
    gaussianProfile κ (sonicChartSourceL κ hκ m (fluxCenterPathL W)) x ξ =
      W.1 x * (naturalMaxwellian (sonicNaturalState n m) ξ * naturalPhase (sonicNaturalCenter n m) ξ) := by
  unfold gaussianProfile
  rw [sonicChartSourceL_center hκ hA]
  have he : Real.exp (-κ * squaredSpeed ξ) * Real.exp (κ * squaredSpeed ξ) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  linear_combination (W.1 x * (naturalMaxwellian (sonicNaturalState n m) ξ * naturalPhase (sonicNaturalCenter n m) ξ)) * he

/-- Instantiation for the actual center column, without a source-profile
hypothesis supplied by the caller. -/
theorem sonicChartCenter_column_convolution {n : ℕ} {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ) (W : FluxPath)
    (p : ℕ) (i : CollisionIndex n) (x : ℝ) :
    ((∫ ξ, collisionWeight i ξ * (1 + ξ 0) ^ p *
      gaussianProfile κ (gaussianTransportL n (sonicChartSourceL κ hκ m (fluxCenterPathL W))) x ξ
        ∂velocityMeasure n : ℝ) : ℂ) =
      ∫ t, velocityConvolutionKernel (bgkConvolutionWeight (sonicNaturalState n m) p
        (sonicCenterCoefficients n m) i) t * (W.1 (x - t) : ℂ) :=
  gaussianColumn_convolution (sonicNaturalState_temperature_pos hm) W.1
    (sonicChartSourceL_center_profile hκ hA W) p i x

end BGK

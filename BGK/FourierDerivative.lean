module

public import BGK.KineticFourierModes
public import BGK.NaturalMomentMap

/-! # The kinetic symbol is the symbol of the proved Fréchet derivative

Real and imaginary parts of plane waves are bounded continuous real paths.
The theorem below evaluates the actual Banach-space derivative on both by
allowing any real continuous linear functional on the complex numbers.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology

theorem continuous_complexMode (k : ℝ) : Continuous (complexMode k) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

def naturalFourierPath {n : ℕ} (φ : ℂ →L[ℝ] ℝ) (k : ℝ) (h : NaturalState n) : NaturalPath n :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => φ (complexMode k x) • h)
    ((φ.continuous.comp (continuous_complexMode k)).smul continuous_const) (‖φ‖ * ‖h‖) (fun x => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (by simpa only [complexMode_norm, mul_one] using φ.le_opNorm (complexMode k x)) (norm_nonneg _))

theorem naturalFourierPath_apply {n : ℕ} (φ : ℂ →L[ℝ] ℝ) (k : ℝ) (h : NaturalState n) (x : ℝ) :
    naturalFourierPath φ k h x = φ (complexMode k x) • h := rfl

theorem naturalFourierPath_variation {n : ℕ} (η h : NaturalState n)
    (φ : ℂ →L[ℝ] ℝ) (k x : ℝ) (ξ : Velocity n) :
    naturalFirstVariation (BoundedContinuousFunction.const ℝ η) (naturalFourierPath φ k h) x ξ =
      φ ((naturalMaxwellian η ξ : ℂ) * collisionPolynomial (naturalDirectionCoefficients h) ξ * complexMode k x) := by
  rw [naturalFirstVariation, naturalFourierPath_apply, collisionPolynomial_naturalDirection]
  have hs : naturalPhase (φ (complexMode k x) • h) ξ = φ (complexMode k x) * naturalPhase h ξ :=
    (naturalPhaseL ξ).map_smul _ _
  rw [hs, ← Complex.ofReal_mul, ← Complex.real_smul, map_smul, smul_eq_mul]
  change naturalMaxwellian η ξ * (φ (complexMode k x) * naturalPhase h ξ) = _
  ring

theorem complexTransportAverage_linear {q : ℝ → ℂ} (φ : ℂ →L[ℝ] ℝ) (v x : ℝ)
    (hq : IntegrableOn (fun s => (Real.exp (-s) : ℂ) * q (x - v * s)) (Ioi (0 : ℝ))) :
    φ (complexTransportAverage v q x) = transportAverage v (fun y => φ (q y)) x := by
  unfold complexTransportAverage transportAverage exponentialAverage
  rw [← φ.integral_comp_comm hq]
  apply integral_congr_ae
  exact Eventually.of_forall fun s => by
    dsimp only
    rw [← Complex.real_smul, map_smul, smul_eq_mul]

theorem gaussianProfile_moment_integrable {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (i : MomentIndex n) (F : GaussianSourceSpace n) (x : ℝ) :
    Integrable (fun ξ => momentWeight i ξ * gaussianProfile κ F x ξ) (velocityMeasure n) := by
  simpa only [gaussianProfile, mul_assoc] using gaussianMoment_integrable κ (momentWeight i)
    (continuous_momentWeight i) (momentWeight_gaussian_integrable i hκ) F x

theorem gaussianProfile_flux_integrable {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (i : MomentIndex n) (F : GaussianSourceSpace n) (x : ℝ) :
    Integrable (fun ξ => ξ 0 * momentWeight i ξ * gaussianProfile κ F x ξ) (velocityMeasure n) := by
  simpa only [gaussianProfile, mul_assoc] using gaussianMoment_integrable κ (fun ξ => ξ 0 * momentWeight i ξ)
    ((continuous_apply 0).mul (continuous_momentWeight i)) (fluxWeight_gaussian_integrable i hκ) F x

theorem gaussianBGKMomentL_combined {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (i : MomentIndex n) (F : GaussianSourceSpace n) (x : ℝ) :
    gaussianBGKMomentL κ hκ i F x =
      ∫ ξ, momentWeight i ξ * ((1 + ξ 0) * gaussianProfile κ (gaussianTransportL n F) x ξ -
        gaussianProfile κ F x ξ) ∂velocityMeasure n := by
  change gaussianConservativeFluxL κ hκ i (gaussianTransportL n F) x +
    gaussianConservativeMomentL κ hκ i (gaussianTransportL n F) x -
    gaussianConservativeMomentL κ hκ i F x = _
  rw [gaussianConservativeFluxL_apply, gaussianConservativeMomentL_apply, gaussianConservativeMomentL_apply]
  unfold kineticFlux kineticMoment
  rw [← integral_add (gaussianProfile_flux_integrable hκ i (gaussianTransportL n F) x)
      (gaussianProfile_moment_integrable hκ i (gaussianTransportL n F) x)]
  have hsum := (gaussianProfile_flux_integrable hκ i (gaussianTransportL n F) x).add
    (gaussianProfile_moment_integrable hκ i (gaussianTransportL n F) x)
  change Integrable (fun ξ => ξ 0 * momentWeight i ξ * gaussianProfile κ (gaussianTransportL n F) x ξ +
    momentWeight i ξ * gaussianProfile κ (gaussianTransportL n F) x ξ) (velocityMeasure n) at hsum
  rw [← integral_sub hsum (gaussianProfile_moment_integrable hκ i F x)]
  apply integral_congr_ae
  exact Eventually.of_forall fun ξ => by ring

theorem naturalMomentDerivative_combined {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (i : MomentIndex n) {A : NaturalPath n} (hA : NaturalPathValid κ A)
    (h : NaturalPath n) (x : ℝ) :
    naturalMomentDerivative κ hκ i A h x =
      ∫ ξ, momentWeight i ξ * ((1 + ξ 0) *
        transportAverage (ξ 0) (fun y => naturalFirstVariation A h y ξ) x -
        naturalFirstVariation A h x ξ) ∂velocityMeasure n := by
  change gaussianBGKMomentL κ hκ i (naturalSourceJet κ hκ 1 A (Fin.snoc 0 h)) x = _
  rw [gaussianBGKMomentL_combined hκ]
  apply integral_congr_ae
  exact Eventually.of_forall fun ξ => by
    dsimp only
    rw [gaussianProfile_transport]
    simp_rw [gaussianProfile_naturalSourceJet_one hκ hA]

/-- The previously proved Fréchet derivative, evaluated on an actual real
bounded Fourier path, is the corresponding real projection of the actual
complex moment symbol. Choose `Complex.reCLM` and `Complex.imCLM` for the
cosine and sine identities. -/
theorem naturalMomentDerivative_fourier {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (η h : NaturalState n) (hη : 2 * κ ≤ η.2.2)
    (φ : ℂ →L[ℝ] ℝ) (k x : ℝ) (i : CollisionIndex n) :
    naturalMomentDerivative κ hκ (collisionMomentIndex i)
      (BoundedContinuousFunction.const ℝ η) (naturalFourierPath φ k h) x =
      φ (complexMode k x * kineticSymbol η k (naturalDirectionCoefficients h) i) := by
  have hc : 0 < η.2.2 := by linarith
  have hA : NaturalPathValid κ (BoundedContinuousFunction.const ℝ η) := fun _ => hη
  rw [naturalMomentDerivative_combined hκ _ hA]
  have hmode := congrFun (kineticMomentMode_eq η k (naturalDirectionCoefficients h) x) i
  change kineticMomentMode η k (naturalDirectionCoefficients h) x i =
    complexMode k x * kineticSymbol η k (naturalDirectionCoefficients h) i at hmode
  rw [← hmode, kineticMomentMode, ← φ.integral_comp_comm (kineticMode_integrable hc k (naturalDirectionCoefficients h) x i)]
  apply integral_congr_ae
  exact Eventually.of_forall fun ξ => by
    dsimp only
    unfold kineticModeIntegrand
    rw [← Complex.real_smul, map_smul, smul_eq_mul, map_sub]
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.real_smul, map_smul, smul_eq_mul]
    rw [complexTransportAverage_linear φ _ _
      (complexMode_transport_integrable ((naturalMaxwellian η ξ : ℂ) * collisionPolynomial (naturalDirectionCoefficients h) ξ) k (ξ 0) x)]
    simp_rw [← naturalFourierPath_variation]
    rfl

end BGK

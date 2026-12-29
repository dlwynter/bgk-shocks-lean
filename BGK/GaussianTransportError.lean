module

public import BGK.GaussianFactorization
public import BGK.NaturalSpatialRegularity

/-! # Exact transport error relative to the pointwise Euler flux

For a bounded differentiable Gaussian source the kinetic moment operator
minus its instantaneous conservative flux is a bounded moment operator on
the spatial derivative. All velocity moments are the actual Gaussian ones.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

/-- The characteristic equation, including the zero-velocity fiber. -/
theorem gaussianTransportL_sub_source {n : ℕ} (F G : GaussianSourceSpace n)
    (hD : ∀ x ξ, HasDerivAt (fun y => F (y, ξ)) (G (x, ξ)) x)
    (x : ℝ) (ξ : Velocity n) :
    gaussianTransportL n F (x, ξ) - F (x, ξ) =
      -(ξ 0) * gaussianTransportL n G (x, ξ) := by
  by_cases hv : ξ 0 = 0
  · simp only [gaussianTransportL_apply, hv, transportAverage_zero, sub_self, neg_zero, zero_mul]
  · have h₁ := hasDerivAt_gaussianTransportL F G hD x ξ
    have h₂ := hasDerivAt_transportAverage hv (gaussianSource_continuous_spatial F ξ)
      (fun y => gaussianSource_abs_le F (y, ξ)) x
    have he := h₁.unique h₂
    change gaussianTransportL n G (x, ξ) =
      (F (x, ξ) - gaussianTransportL n F (x, ξ)) / ξ 0 at he
    have he' := (eq_div_iff hv).mp he
    nlinarith

/-- The error operator involves only first and second Gaussian velocity moments. -/
def gaussianEulerErrorL {n : ℕ} (κ : ℝ) (hκ : 0 < κ) (i : MomentIndex n) :
    GaussianSourceSpace n →L[ℝ] (ℝ →ᵇ ℝ) :=
  (gaussianVelocityMomentL κ hκ 2 i + gaussianConservativeFluxL κ hκ i).comp
    (gaussianTransportL n)

def gaussianEulerErrorBound {n : ℕ} (κ : ℝ) (i : MomentIndex n) : ℝ :=
  gaussianWeightIntegral κ (fun ξ => (ξ 0)^2 * momentWeight i ξ) +
    gaussianWeightIntegral κ (fun ξ => ξ 0 * momentWeight i ξ)

theorem gaussianEulerErrorBound_nonneg {n : ℕ} (κ : ℝ) (i : MomentIndex n) :
    0 ≤ gaussianEulerErrorBound κ i :=
  add_nonneg (gaussianWeightIntegral_nonneg _ _) (gaussianWeightIntegral_nonneg _ _)

theorem gaussianEulerErrorL_norm_le {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (i : MomentIndex n) :
    ‖gaussianEulerErrorL κ hκ i‖ ≤ gaussianEulerErrorBound κ i := by
  have h₂ : ‖gaussianVelocityMomentL κ hκ 2 i‖ ≤
      gaussianWeightIntegral κ (fun ξ => (ξ 0)^2 * momentWeight i ξ) :=
    gaussianMomentL_norm_le _ _ _ _
  have h₁ : ‖gaussianConservativeFluxL κ hκ i‖ ≤
      gaussianWeightIntegral κ (fun ξ => ξ 0 * momentWeight i ξ) :=
    gaussianMomentL_norm_le _ _ _ _
  calc
    _ ≤ (‖gaussianVelocityMomentL κ hκ 2 i‖ + ‖gaussianConservativeFluxL κ hκ i‖) * 1 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (norm_add_le _ _) (gaussianTransportL_norm_le n) (norm_nonneg _) (by positivity))
    _ ≤ _ := by dsimp [gaussianEulerErrorBound]; linarith

/-- Exact equality of bounded continuous paths, not a Fourier-mode identity. -/
theorem gaussianBGKMomentL_sub_flux {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (i : MomentIndex n)
    (F G : GaussianSourceSpace n)
    (hD : ∀ x ξ, HasDerivAt (fun y => F (y, ξ)) (G (x, ξ)) x) :
    gaussianBGKMomentL κ hκ i F - gaussianConservativeFluxL κ hκ i F =
      -gaussianEulerErrorL κ hκ i G := by
  apply BoundedContinuousFunction.ext
  intro x
  change gaussianBGKMomentL κ hκ i F x - gaussianConservativeFluxL κ hκ i F x =
    -(gaussianVelocityMomentL κ hκ 2 i (gaussianTransportL n G) x +
      gaussianConservativeFluxL κ hκ i (gaussianTransportL n G) x)
  rw [gaussianBGKMomentL_combined hκ, gaussianConservativeFluxL_apply,
    gaussianVelocityMomentL_apply, gaussianConservativeFluxL_apply]
  unfold kineticFlux
  rw [← integral_sub (gaussianKineticMoment_integrable hκ i F x)
    (gaussianProfile_flux_integrable hκ i F x)]
  rw [← integral_add (gaussianProfile_velocityMoment_integrable hκ 2 i (gaussianTransportL n G) x)
    (gaussianProfile_flux_integrable hκ i (gaussianTransportL n G) x), ← integral_neg]
  apply integral_congr_ae
  exact Eventually.of_forall fun ξ => by
    have he := gaussianTransportL_sub_source F G hD x ξ
    dsimp only [gaussianProfile]
    linear_combination (momentWeight i ξ * (1 + ξ 0) * Real.exp (-κ * squaredSpeed ξ)) * he

theorem norm_gaussianBGKMomentL_sub_flux_le {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (i : MomentIndex n)
    (F G : GaussianSourceSpace n)
    (hD : ∀ x ξ, HasDerivAt (fun y => F (y, ξ)) (G (x, ξ)) x) :
    ‖gaussianBGKMomentL κ hκ i F - gaussianConservativeFluxL κ hκ i F‖ ≤
      gaussianEulerErrorBound κ i * ‖G‖ := by
  rw [gaussianBGKMomentL_sub_flux hκ i F G hD, norm_neg]
  exact (gaussianEulerErrorL κ hκ i).le_of_opNorm_le (gaussianEulerErrorL_norm_le hκ i) G

end BGK

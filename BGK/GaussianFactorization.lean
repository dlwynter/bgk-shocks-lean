module

public import BGK.FourierDerivative
public import BGK.TransportResolvent
public import BGK.NaturalKernelMoments

/-! # Integrated physical-space factorization on Gaussian sources -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

def gaussianFixedTransport {n : ℕ} (v : ℝ) (F : GaussianSourceSpace n) : GaussianSourceSpace n :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => transportAverage v (fun y => F (y, z.2)) z.1)
    (by
      apply continuous_iff_continuousAt.mpr
      intro z
      apply tendsto_exponentialAverage (C := ‖F‖)
      · intro w
        exact (gaussianSource_continuous_spatial F w.2).comp
          (continuous_const.sub (continuous_const.mul continuous_id))
      · intro w s
        exact gaussianSource_abs_le F _
      · intro s
        exact (F.continuous.comp (by fun_prop : Continuous (fun w : ℝ × Velocity n => (w.1 - v * s, w.2)))).continuousAt)
    ‖F‖ (fun z => abs_transportAverage_le _ _ (gaussianSource_continuous_spatial F z.2)
      (fun y => gaussianSource_abs_le F (y, z.2)))

theorem gaussianFixedTransport_apply {n : ℕ} (v : ℝ) (F : GaussianSourceSpace n)
    (x : ℝ) (ξ : Velocity n) :
    gaussianFixedTransport v F (x, ξ) = transportAverage v (fun y => F (y, ξ)) x := rfl

theorem gaussianFixedTransport_norm_le {n : ℕ} (v : ℝ) (F : GaussianSourceSpace n) :
    ‖gaussianFixedTransport v F‖ ≤ ‖F‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro z
  exact abs_transportAverage_le _ _ (gaussianSource_continuous_spatial F z.2)
    (fun y => gaussianSource_abs_le F (y, z.2))

def gaussianFixedTransportL (n : ℕ) (v : ℝ) : GaussianSourceSpace n →L[ℝ] GaussianSourceSpace n := by
  let L : GaussianSourceSpace n →ₗ[ℝ] GaussianSourceSpace n :=
    { toFun := gaussianFixedTransport v
      map_add' := by
        intro F G
        ext z
        change transportAverage v (fun y => F (y, z.2) + G (y, z.2)) z.1 =
          transportAverage v (fun y => F (y, z.2)) z.1 + transportAverage v (fun y => G (y, z.2)) z.1
        unfold transportAverage exponentialAverage
        simp_rw [mul_add]
        exact integral_add
          (transportAverage_integrable _ _ (gaussianSource_continuous_spatial F z.2)
            (fun y => gaussianSource_abs_le F (y, z.2)))
          (transportAverage_integrable _ _ (gaussianSource_continuous_spatial G z.2)
            (fun y => gaussianSource_abs_le G (y, z.2)))
      map_smul' := by
        intro c F
        ext z
        change transportAverage v (fun y => c * F (y, z.2)) z.1 = c * transportAverage v (fun y => F (y, z.2)) z.1
        unfold transportAverage exponentialAverage
        simp_rw [mul_left_comm (Real.exp _) c]
        exact integral_const_mul _ _ }
  exact L.mkContinuous 1 (fun F => by
    change ‖gaussianFixedTransport v F‖ ≤ 1 * ‖F‖
    simpa only [one_mul] using gaussianFixedTransport_norm_le v F)

theorem velocityPower_momentWeight_gaussian_integrable {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (r : ℕ) (i : MomentIndex n) :
    Integrable (fun ξ => (ξ 0) ^ r * momentWeight i ξ * Real.exp (-κ * squaredSpeed ξ)) (velocityMeasure n) := by
  apply (polynomial_gaussian_integrable hκ (r + 1)).mono'
    (((((continuous_apply 0).pow r).mul (continuous_momentWeight i)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_squaredSpeed))).aestronglyMeasurable)
  exact Eventually.of_forall fun ξ => by
    change ‖(ξ 0) ^ r * momentWeight i ξ * Real.exp (-κ * squaredSpeed ξ)‖ ≤
      (1 + squaredSpeed ξ) ^ (r + 1) * Real.exp (-κ * squaredSpeed ξ)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    rw [pow_succ]
    exact mul_le_mul
      (pow_le_pow_left₀ (abs_nonneg _) (abs_coordinate_le_one_add_squaredSpeed ξ 0) r)
      (abs_momentWeight_le_one_add_squaredSpeed i ξ) (abs_nonneg _)
      (pow_nonneg (by linarith [squaredSpeed_nonneg ξ]) r)

theorem gaussianProfile_velocityMoment_integrable {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (r : ℕ) (i : MomentIndex n) (F : GaussianSourceSpace n) (x : ℝ) :
    Integrable (fun ξ => (ξ 0) ^ r * momentWeight i ξ * gaussianProfile κ F x ξ) (velocityMeasure n) := by
  simpa only [gaussianProfile, mul_assoc] using
    gaussianMoment_integrable κ (fun ξ => (ξ 0) ^ r * momentWeight i ξ)
      (((continuous_apply 0).pow r).mul (continuous_momentWeight i))
      (velocityPower_momentWeight_gaussian_integrable hκ r i) F x

def gaussianVelocityMomentL {n : ℕ} (κ : ℝ) (hκ : 0 < κ) (r : ℕ) (i : MomentIndex n) :
    GaussianSourceSpace n →L[ℝ] (ℝ →ᵇ ℝ) :=
  gaussianMomentL κ (fun ξ => (ξ 0) ^ r * momentWeight i ξ)
    (((continuous_apply 0).pow r).mul (continuous_momentWeight i))
    (velocityPower_momentWeight_gaussian_integrable hκ r i)

theorem gaussianVelocityMomentL_apply {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (r : ℕ)
    (i : MomentIndex n) (F : GaussianSourceSpace n) (x : ℝ) :
    gaussianVelocityMomentL κ hκ r i F x =
      ∫ ξ, (ξ 0) ^ r * momentWeight i ξ * gaussianProfile κ F x ξ ∂velocityMeasure n := by
  unfold gaussianVelocityMomentL
  rw [gaussianMomentL_apply]
  simp only [gaussianProfile, mul_assoc]

def gaussianCenterMoment {n : ℕ} (κ : ℝ) (i : MomentIndex n)
    (F : GaussianSourceSpace n) (x : ℝ) : ℝ :=
  ∫ ξ, momentWeight i ξ * (-(1 + ξ 0) * ((1 + ξ 0) *
    gaussianProfile κ (gaussianTransportL n F) x ξ - gaussianProfile κ F x ξ)) ∂velocityMeasure n

theorem gaussianCenterMoment_integrable {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (i : MomentIndex n) (F : GaussianSourceSpace n) (x : ℝ) :
    Integrable (fun ξ => momentWeight i ξ * (-(1 + ξ 0) * ((1 + ξ 0) *
      gaussianProfile κ (gaussianTransportL n F) x ξ - gaussianProfile κ F x ξ))) (velocityMeasure n) := by
  have h := (((gaussianProfile_moment_integrable hκ i (gaussianTransportL n F) x).add
    ((gaussianProfile_flux_integrable hκ i (gaussianTransportL n F) x).const_mul 2)).add
      (gaussianProfile_velocityMoment_integrable hκ 2 i (gaussianTransportL n F) x)).neg.add
        ((gaussianProfile_moment_integrable hκ i F x).add (gaussianProfile_flux_integrable hκ i F x))
  convert h using 1
  funext ξ
  simp only [Pi.add_apply, Pi.neg_apply]
  ring

theorem gaussianKineticMoment_integrable {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (i : MomentIndex n) (F : GaussianSourceSpace n) (x : ℝ) :
    Integrable (fun ξ => momentWeight i ξ * ((1 + ξ 0) *
      gaussianProfile κ (gaussianTransportL n F) x ξ - gaussianProfile κ F x ξ)) (velocityMeasure n) := by
  have h := ((gaussianProfile_flux_integrable hκ i (gaussianTransportL n F) x).add
    (gaussianProfile_moment_integrable hκ i (gaussianTransportL n F) x)).sub
      (gaussianProfile_moment_integrable hκ i F x)
  convert h using 1
  funext ξ
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- The scalar resolvent identity integrated against the actual Gaussian
velocity measure. The last term is the source flux, so it vanishes on a
zero-flux tangent. -/
theorem gaussianCenterMoment_factorization {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (i : MomentIndex n) (F : GaussianSourceSpace n) (x : ℝ) :
    gaussianCenterMoment κ i (gaussianFixedTransport (-1) F - F) x =
      gaussianBGKMomentL κ hκ i F x - gaussianConservativeFluxL κ hκ i F x := by
  rw [gaussianCenterMoment, gaussianBGKMomentL_combined hκ,
    gaussianConservativeFluxL_apply]
  unfold kineticFlux
  rw [← integral_sub (gaussianKineticMoment_integrable hκ i F x) (gaussianProfile_flux_integrable hκ i F x)]
  apply integral_congr_ae
  exact Eventually.of_forall fun ξ => by
    dsimp only
    let q : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun y => F (y, ξ)) (gaussianSource_continuous_spatial F ξ) ‖F‖
      (fun y => gaussianSource_abs_le F (y, ξ))
    have hh := congrArg (fun L : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) => L q x)
      (centerTransportL_factorization (ξ 0))
    change -(1 + ξ 0) * ((1 + ξ 0) * transportAverage (ξ 0)
      (fun y => transportAverage (-1) (fun z => F (z, ξ)) y - F (y, ξ)) x -
      (transportAverage (-1) (fun y => F (y, ξ)) x - F (x, ξ))) =
        (1 + ξ 0) * transportAverage (ξ 0) (fun y => F (y, ξ)) x - F (x, ξ) - ξ 0 * F (x, ξ) at hh
    simp only [gaussianProfile, gaussianTransportL_apply, sub_apply,
      gaussianFixedTransport_apply]
    linear_combination (momentWeight i ξ * Real.exp (-κ * squaredSpeed ξ)) * hh

/-- On an actual zero-flux Gaussian source the factorization has no error. -/
theorem gaussianCenterMoment_factorization_zero_flux {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (i : MomentIndex n) (F : GaussianSourceSpace n)
    (hflux : gaussianConservativeFluxL κ hκ i F = 0) (x : ℝ) :
    gaussianCenterMoment κ i (gaussianFixedTransport (-1) F - F) x = gaussianBGKMomentL κ hκ i F x := by
  rw [gaussianCenterMoment_factorization hκ, hflux]
  simp

def gaussianCenterMomentL {n : ℕ} (κ : ℝ) (hκ : 0 < κ) (i : MomentIndex n) :
    GaussianSourceSpace n →L[ℝ] (ℝ →ᵇ ℝ) :=
  (gaussianConservativeMomentL κ hκ i + gaussianConservativeFluxL κ hκ i) -
    (gaussianConservativeMomentL κ hκ i + (2 : ℝ) • gaussianConservativeFluxL κ hκ i +
      gaussianVelocityMomentL κ hκ 2 i).comp (gaussianTransportL n)

theorem gaussianCenterMomentL_apply {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (i : MomentIndex n) (F : GaussianSourceSpace n) (x : ℝ) :
    gaussianCenterMomentL κ hκ i F x = gaussianCenterMoment κ i F x := by
  change (gaussianConservativeMomentL κ hκ i F x + gaussianConservativeFluxL κ hκ i F x) -
    (gaussianConservativeMomentL κ hκ i (gaussianTransportL n F) x +
      2 * gaussianConservativeFluxL κ hκ i (gaussianTransportL n F) x +
        gaussianVelocityMomentL κ hκ 2 i (gaussianTransportL n F) x) = _
  rw [gaussianConservativeMomentL_apply, gaussianConservativeFluxL_apply,
    gaussianConservativeMomentL_apply, gaussianConservativeFluxL_apply, gaussianVelocityMomentL_apply]
  unfold kineticMoment kineticFlux gaussianCenterMoment
  rw [← integral_const_mul, ← integral_add (gaussianProfile_moment_integrable hκ i F x)
    (gaussianProfile_flux_integrable hκ i F x)]
  rw [← integral_add (gaussianProfile_moment_integrable hκ i (gaussianTransportL n F) x)
    ((gaussianProfile_flux_integrable hκ i (gaussianTransportL n F) x).const_mul 2)]
  have hsum := (gaussianProfile_moment_integrable hκ i (gaussianTransportL n F) x).add
    ((gaussianProfile_flux_integrable hκ i (gaussianTransportL n F) x).const_mul 2)
  change Integrable (fun ξ => momentWeight i ξ * gaussianProfile κ (gaussianTransportL n F) x ξ +
    2 * (ξ 0 * momentWeight i ξ * gaussianProfile κ (gaussianTransportL n F) x ξ)) _ at hsum
  rw [← integral_add hsum (gaussianProfile_velocityMoment_integrable hκ 2 i (gaussianTransportL n F) x)]
  have hleft := (gaussianProfile_moment_integrable hκ i F x).add (gaussianProfile_flux_integrable hκ i F x)
  have hright := hsum.add (gaussianProfile_velocityMoment_integrable hκ 2 i (gaussianTransportL n F) x)
  change Integrable (fun ξ => momentWeight i ξ * gaussianProfile κ F x ξ + ξ 0 * momentWeight i ξ * gaussianProfile κ F x ξ) _ at hleft
  change Integrable (fun ξ => (momentWeight i ξ * gaussianProfile κ (gaussianTransportL n F) x ξ +
    2 * (ξ 0 * momentWeight i ξ * gaussianProfile κ (gaussianTransportL n F) x ξ)) +
      (ξ 0)^2 * momentWeight i ξ * gaussianProfile κ (gaussianTransportL n F) x ξ) _ at hright
  rw [← integral_sub hleft hright]
  apply integral_congr_ae
  exact Eventually.of_forall fun ξ => by dsimp only; ring

/-- Exact identity of bounded operators on the Gaussian source Banach
space, proved by velocity integration of the characteristic resolvents. -/
theorem gaussianCenterMomentL_factorization {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (i : MomentIndex n) :
    (gaussianCenterMomentL κ hκ i).comp
      (gaussianFixedTransportL n (-1) - ContinuousLinearMap.id ℝ (GaussianSourceSpace n)) =
        gaussianBGKMomentL κ hκ i - gaussianConservativeFluxL κ hκ i := by
  ext F x
  change gaussianCenterMomentL κ hκ i (gaussianFixedTransport (-1) F - F) x = _
  rw [gaussianCenterMomentL_apply]
  exact gaussianCenterMoment_factorization hκ i F x

theorem naturalMomentDerivative_source_factorization {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (i : MomentIndex n) (A h : NaturalPath n) :
    gaussianCenterMomentL κ hκ i
      (gaussianFixedTransport (-1) (naturalSourceJet κ hκ 1 A (Fin.snoc 0 h)) -
        naturalSourceJet κ hκ 1 A (Fin.snoc 0 h)) =
      naturalMomentDerivative κ hκ i A h -
        gaussianConservativeFluxL κ hκ i (naturalSourceJet κ hκ 1 A (Fin.snoc 0 h)) := by
  ext x
  rw [gaussianCenterMomentL_apply]
  exact gaussianCenterMoment_factorization hκ i _ x

end BGK

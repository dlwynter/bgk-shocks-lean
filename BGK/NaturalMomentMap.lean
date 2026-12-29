module

public import BGK.GaussianOperators

/-!
# Smoothness and uniform derivative bounds for the BGK moment map

The full conservative moment equation is evaluated in natural Maxwellian
coordinates. Its characteristic and velocity integrals are bounded linear
maps on the Gaussian source space. The Taylor series below therefore has
actual integral formulas and proved uniform bounds, not assumed regularity.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction ContDiff

def gaussianProfile {n : ℕ} (κ : ℝ) (F : GaussianSourceSpace n) (x : ℝ) (ξ : Velocity n) : ℝ :=
  Real.exp (-κ * squaredSpeed ξ) * F (x, ξ)

theorem gaussianProfile_naturalSource {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {A : NaturalPath n} (hA : NaturalPathValid κ A) (x : ℝ) (ξ : Velocity n) :
    gaussianProfile κ (naturalSource κ hκ A) x ξ = naturalMaxwellian (A x) ξ := by
  rw [gaussianProfile, naturalSource_apply hκ hA, mul_left_comm, ← Real.exp_add]
  simp only [neg_mul, neg_add_cancel, Real.exp_zero, mul_one]

theorem gaussianProfile_transport {n : ℕ} (κ : ℝ) (F : GaussianSourceSpace n)
    (x : ℝ) (ξ : Velocity n) :
    gaussianProfile κ (gaussianTransportL n F) x ξ =
      transportAverage (ξ 0) (fun y => gaussianProfile κ F y ξ) x := by
  unfold gaussianProfile
  rw [gaussianTransportL_apply]
  unfold transportAverage exponentialAverage
  simp_rw [mul_left_comm (Real.exp _) (Real.exp (-κ * squaredSpeed ξ))]
  exact (integral_const_mul _ _).symm

def naturalReconstruct {n : ℕ} (A : NaturalPath n) (x : ℝ) (ξ : Velocity n) : ℝ :=
  transportAverage (ξ 0) (fun y => naturalMaxwellian (A y) ξ) x

theorem gaussianProfile_transport_naturalSource {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {A : NaturalPath n} (hA : NaturalPathValid κ A) (x : ℝ) (ξ : Velocity n) :
    gaussianProfile κ (gaussianTransportL n (naturalSource κ hκ A)) x ξ =
      naturalReconstruct A x ξ := by
  rw [gaussianProfile_transport]
  simp_rw [gaussianProfile_naturalSource hκ hA]
  rfl

def gaussianConservativeMomentL {n : ℕ} (κ : ℝ) (hκ : 0 < κ) (i : MomentIndex n) :
    GaussianSourceSpace n →L[ℝ] (ℝ →ᵇ ℝ) :=
  gaussianMomentL κ (momentWeight i) (continuous_momentWeight i) (momentWeight_gaussian_integrable i hκ)

def gaussianConservativeFluxL {n : ℕ} (κ : ℝ) (hκ : 0 < κ) (i : MomentIndex n) :
    GaussianSourceSpace n →L[ℝ] (ℝ →ᵇ ℝ) :=
  gaussianMomentL κ (fun ξ => ξ 0 * momentWeight i ξ)
    ((continuous_apply 0).mul (continuous_momentWeight i)) (fluxWeight_gaussian_integrable i hκ)

theorem gaussianConservativeMomentL_apply {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (i : MomentIndex n) (F : GaussianSourceSpace n) (x : ℝ) :
    gaussianConservativeMomentL κ hκ i F x = kineticMoment i (gaussianProfile κ F x) := by
  unfold gaussianConservativeMomentL
  rw [gaussianMomentL_apply]
  unfold kineticMoment gaussianProfile
  simp only [mul_assoc]

theorem gaussianConservativeFluxL_apply {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (i : MomentIndex n) (F : GaussianSourceSpace n) (x : ℝ) :
    gaussianConservativeFluxL κ hκ i F x = kineticFlux i (gaussianProfile κ F x) := by
  unfold gaussianConservativeFluxL
  rw [gaussianMomentL_apply]
  unfold kineticFlux gaussianProfile
  simp only [mul_assoc]

def gaussianBGKMomentL {n : ℕ} (κ : ℝ) (hκ : 0 < κ) (i : MomentIndex n) :
    GaussianSourceSpace n →L[ℝ] (ℝ →ᵇ ℝ) :=
  ((gaussianConservativeFluxL κ hκ i) + (gaussianConservativeMomentL κ hκ i)).comp
      (gaussianTransportL n) - gaussianConservativeMomentL κ hκ i

def gaussianBGKMomentBound {n : ℕ} (κ : ℝ) (i : MomentIndex n) : ℝ :=
  gaussianWeightIntegral κ (fun ξ => ξ 0 * momentWeight i ξ) +
    2 * gaussianWeightIntegral κ (momentWeight i)

theorem gaussianBGKMomentBound_nonneg {n : ℕ} (κ : ℝ) (i : MomentIndex n) :
    0 ≤ gaussianBGKMomentBound κ i := by
  unfold gaussianBGKMomentBound
  positivity [gaussianWeightIntegral_nonneg κ (fun ξ => ξ 0 * momentWeight i ξ),
    gaussianWeightIntegral_nonneg κ (momentWeight i)]

theorem gaussianBGKMomentL_norm_le {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (i : MomentIndex n) :
    ‖gaussianBGKMomentL κ hκ i‖ ≤ gaussianBGKMomentBound κ i := by
  have hM : ‖gaussianConservativeMomentL κ hκ i‖ ≤ gaussianWeightIntegral κ (momentWeight i) :=
    gaussianMomentL_norm_le _ _ _ _
  have hJ : ‖gaussianConservativeFluxL κ hκ i‖ ≤ gaussianWeightIntegral κ (fun ξ => ξ 0 * momentWeight i ξ) :=
    gaussianMomentL_norm_le _ _ _ _
  calc
    _ ≤ ‖((gaussianConservativeFluxL κ hκ i) + (gaussianConservativeMomentL κ hκ i)).comp
      (gaussianTransportL n)‖ + ‖gaussianConservativeMomentL κ hκ i‖ := by
      change ‖((gaussianConservativeFluxL κ hκ i + gaussianConservativeMomentL κ hκ i).comp
        (gaussianTransportL n)) - gaussianConservativeMomentL κ hκ i‖ ≤ _
      exact norm_sub_le ((gaussianConservativeFluxL κ hκ i + gaussianConservativeMomentL κ hκ i).comp
        (gaussianTransportL n)) (gaussianConservativeMomentL κ hκ i)
    _ ≤ (‖gaussianConservativeFluxL κ hκ i‖ + ‖gaussianConservativeMomentL κ hκ i‖) * 1 +
      ‖gaussianConservativeMomentL κ hκ i‖ := by
      apply add_le_add _ le_rfl
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (norm_add_le _ _) (gaussianTransportL_norm_le n) (norm_nonneg _) (by positivity))
    _ ≤ _ := by unfold gaussianBGKMomentBound; linarith

def naturalMomentMap {n : ℕ} (κ : ℝ) (hκ : 0 < κ) (i : MomentIndex n)
    (A : NaturalPath n) : ℝ →ᵇ ℝ := gaussianBGKMomentL κ hκ i (naturalSource κ hκ A)

def naturalMomentJet {n : ℕ} (κ : ℝ) (hκ : 0 < κ) (i : MomentIndex n) (q : ℕ)
    (A : NaturalPath n) : ContinuousMultilinearMap ℝ (fun _ : Fin q => NaturalPath n) (ℝ →ᵇ ℝ) :=
  (gaussianBGKMomentL κ hκ i).compContinuousMultilinearMap (naturalSourceJet κ hκ q A)

theorem naturalMomentMap_apply {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (i : MomentIndex n)
    {A : NaturalPath n} (hA : NaturalPathValid κ A) (x : ℝ) :
    naturalMomentMap κ hκ i A x = kineticFlux i (naturalReconstruct A x) +
      kineticMoment i (naturalReconstruct A x) - kineticMoment i (fun ξ => naturalMaxwellian (A x) ξ) := by
  change gaussianConservativeFluxL κ hκ i (gaussianTransportL n (naturalSource κ hκ A)) x +
    gaussianConservativeMomentL κ hκ i (gaussianTransportL n (naturalSource κ hκ A)) x -
    gaussianConservativeMomentL κ hκ i (naturalSource κ hκ A) x = _
  rw [gaussianConservativeFluxL_apply, gaussianConservativeMomentL_apply,
    gaussianConservativeMomentL_apply]
  rw [funext (gaussianProfile_transport_naturalSource hκ hA x),
    funext (gaussianProfile_naturalSource hκ hA x)]

theorem hasFTaylorSeriesUpToOn_naturalMomentMap {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (i : MomentIndex n) :
    HasFTaylorSeriesUpToOn ∞ (naturalMomentMap κ hκ i)
      (fun A q => naturalMomentJet κ hκ i q A) (NaturalPathInterior κ) :=
  (hasFTaylorSeriesUpToOn_naturalSource hκ).continuousLinearMap_comp (gaussianBGKMomentL κ hκ i)

theorem contDiffOn_naturalMomentMap {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (i : MomentIndex n) :
    ContDiffOn ℝ ∞ (naturalMomentMap κ hκ i) (NaturalPathInterior κ) :=
  (hasFTaylorSeriesUpToOn_naturalMomentMap hκ i).contDiffOn

theorem naturalMomentJet_norm_le {n : ℕ} {κ H : ℝ} (hκ : 0 < κ) (i : MomentIndex n)
    (q : ℕ) {A : NaturalPath n} (hA : NaturalPathValid κ A) (hAH : ‖A‖ ≤ H) :
    ‖naturalMomentJet κ hκ i q A‖ ≤ gaussianBGKMomentBound κ i * naturalDerivativeBound n κ H q := by
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    (mul_le_mul (gaussianBGKMomentL_norm_le hκ i) (naturalSourceJet_norm_le hκ q hA hAH)
      (norm_nonneg _) (gaussianBGKMomentBound_nonneg κ i))

def naturalMomentDerivative {n : ℕ} (κ : ℝ) (hκ : 0 < κ) (i : MomentIndex n)
    (A : NaturalPath n) : NaturalPath n →L[ℝ] (ℝ →ᵇ ℝ) :=
  continuousMultilinearCurryFin1 ℝ (NaturalPath n) (ℝ →ᵇ ℝ) (naturalMomentJet κ hκ i 1 A)

theorem hasFDerivAt_naturalMomentMap {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (i : MomentIndex n)
    {A : NaturalPath n} (hA : A ∈ NaturalPathInterior κ) :
    HasFDerivAt (naturalMomentMap κ hκ i) (naturalMomentDerivative κ hκ i A) A :=
  (hasFTaylorSeriesUpToOn_naturalMomentMap hκ i).hasFDerivAt (by simp)
    ((isOpen_naturalPathInterior κ).mem_nhds hA)

theorem naturalMomentDerivative_norm_le {n : ℕ} {κ H : ℝ} (hκ : 0 < κ) (i : MomentIndex n)
    {A : NaturalPath n} (hA : NaturalPathValid κ A) (hAH : ‖A‖ ≤ H) :
    ‖naturalMomentDerivative κ hκ i A‖ ≤ gaussianBGKMomentBound κ i * naturalDerivativeBound n κ H 1 := by
  rw [naturalMomentDerivative, LinearIsometryEquiv.norm_map]
  exact naturalMomentJet_norm_le hκ i 1 hA hAH

theorem naturalMomentJet_lipschitz {n : ℕ} {κ H : ℝ} (hκ : 0 < κ) (i : MomentIndex n)
    (q : ℕ) {A B : NaturalPath n} (hA : NaturalPathValid κ A) (hB : NaturalPathValid κ B)
    (hAH : ‖A‖ ≤ H) (hBH : ‖B‖ ≤ H) :
    ‖naturalMomentJet κ hκ i q B - naturalMomentJet κ hκ i q A‖ ≤
      gaussianBGKMomentBound κ i * (naturalDerivativeBound n κ H (q + 1) * ‖B - A‖) := by
  have he : naturalMomentJet κ hκ i q B - naturalMomentJet κ hκ i q A =
      (gaussianBGKMomentL κ hκ i).compContinuousMultilinearMap
        (naturalSourceJet κ hκ q B - naturalSourceJet κ hκ q A) := by
    ext h x
    exact congrArg (fun F : ℝ →ᵇ ℝ => F x) ((gaussianBGKMomentL κ hκ i).map_sub _ _).symm
  rw [he]
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    (mul_le_mul (gaussianBGKMomentL_norm_le hκ i) (naturalSourceJet_lipschitz hκ q hA hB hAH hBH)
      (norm_nonneg _) (gaussianBGKMomentBound_nonneg κ i))

theorem naturalMomentJet_taylor {n : ℕ} {κ H : ℝ} (hκ : 0 < κ) (i : MomentIndex n)
    (q : ℕ) {A B : NaturalPath n} (hA : NaturalPathValid κ A) (hB : NaturalPathValid κ B)
    (hAH : ‖A‖ ≤ H) (hBH : ‖B‖ ≤ H) :
    ‖naturalMomentJet κ hκ i q B - naturalMomentJet κ hκ i q A -
      (naturalMomentJet κ hκ i (q + 1) A).curryLeft (B - A)‖ ≤
      gaussianBGKMomentBound κ i * (naturalDerivativeBound n κ H (q + 2) * ‖B - A‖ ^ 2) := by
  have he : naturalMomentJet κ hκ i q B - naturalMomentJet κ hκ i q A -
      (naturalMomentJet κ hκ i (q + 1) A).curryLeft (B - A) =
      (gaussianBGKMomentL κ hκ i).compContinuousMultilinearMap
        (naturalSourceJet κ hκ q B - naturalSourceJet κ hκ q A -
          (naturalSourceJet κ hκ (q + 1) A).curryLeft (B - A)) := by
    ext h x
    change (gaussianBGKMomentL κ hκ i (naturalSourceJet κ hκ q B h)) x -
      (gaussianBGKMomentL κ hκ i (naturalSourceJet κ hκ q A h)) x -
      (gaussianBGKMomentL κ hκ i (naturalSourceJet κ hκ (q + 1) A (Fin.cons (B - A) h))) x =
      (gaussianBGKMomentL κ hκ i (naturalSourceJet κ hκ q B h - naturalSourceJet κ hκ q A h -
        naturalSourceJet κ hκ (q + 1) A (Fin.cons (B - A) h))) x
    rw [map_sub, map_sub]
    rfl
  rw [he]
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    (mul_le_mul (gaussianBGKMomentL_norm_le hκ i) (naturalSourceJet_taylor hκ q hA hB hAH hBH)
      (norm_nonneg _) (gaussianBGKMomentBound_nonneg κ i))

theorem naturalMomentDerivative_lipschitz {n : ℕ} {κ H : ℝ} (hκ : 0 < κ) (i : MomentIndex n)
    {A B : NaturalPath n} (hA : NaturalPathValid κ A) (hB : NaturalPathValid κ B)
    (hAH : ‖A‖ ≤ H) (hBH : ‖B‖ ≤ H) :
    ‖naturalMomentDerivative κ hκ i B - naturalMomentDerivative κ hκ i A‖ ≤
      gaussianBGKMomentBound κ i * (naturalDerivativeBound n κ H 2 * ‖B - A‖) := by
  unfold naturalMomentDerivative
  rw [← (continuousMultilinearCurryFin1 ℝ (NaturalPath n) (ℝ →ᵇ ℝ)).map_sub, LinearIsometryEquiv.norm_map]
  exact naturalMomentJet_lipschitz hκ i 1 hA hB hAH hBH

/-- A quadratic nonlinear remainder estimate for the actual BGK moment
map; no remainder estimate is assumed as a hypothesis. -/
theorem naturalMomentMap_taylor {n : ℕ} {κ H : ℝ} (hκ : 0 < κ) (i : MomentIndex n)
    {A B : NaturalPath n} (hA : NaturalPathValid κ A) (hB : NaturalPathValid κ B)
    (hAH : ‖A‖ ≤ H) (hBH : ‖B‖ ≤ H) :
    ‖naturalMomentMap κ hκ i B - naturalMomentMap κ hκ i A -
      naturalMomentDerivative κ hκ i A (B - A)‖ ≤
      gaussianBGKMomentBound κ i * (naturalDerivativeBound n κ H 2 * ‖B - A‖ ^ 2) := by
  have ht := naturalMomentJet_taylor hκ i 0 hA hB hAH hBH
  rw [← ContinuousMultilinearMap.fin0_apply_norm (x := 0)] at ht
  have he : Fin.cons (B - A) (0 : Fin 0 → NaturalPath n) = (Fin.snoc 0 (B - A) : Fin 1 → NaturalPath n) := by
    funext j
    fin_cases j
    rfl
  change ‖naturalMomentMap κ hκ i B - naturalMomentMap κ hκ i A -
    naturalMomentJet κ hκ i 1 A (Fin.cons (B - A) 0)‖ ≤ _ at ht
  rw [he] at ht
  exact ht

def naturalFirstVariation {n : ℕ} (A h : NaturalPath n) (x : ℝ) (ξ : Velocity n) : ℝ :=
  naturalMaxwellian (A x) ξ * naturalPhase (h x) ξ

theorem gaussianProfile_naturalSourceJet_one {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {A : NaturalPath n} (hA : NaturalPathValid κ A) (h : NaturalPath n) (x : ℝ) (ξ : Velocity n) :
    gaussianProfile κ (naturalSourceJet κ hκ 1 A (Fin.snoc 0 h)) x ξ = naturalFirstVariation A h x ξ := by
  rw [gaussianProfile, naturalSourceJet_apply hκ hA]
  simp only [weightedNaturalDifferential, naturalDifferential, Fin.prod_univ_one,
    Fin.isValue, naturalFirstVariation]
  change Real.exp (-κ * squaredSpeed ξ) *
    ((naturalMaxwellian (A x) ξ * naturalPhase (h x) ξ) * Real.exp (κ * squaredSpeed ξ)) = _
  rw [mul_left_comm, ← Real.exp_add]
  simp only [neg_mul, neg_add_cancel, Real.exp_zero, mul_one]

/-- Explicit characteristic-integral formula for the Fréchet derivative. -/
theorem naturalMomentDerivative_apply {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (i : MomentIndex n)
    {A : NaturalPath n} (hA : NaturalPathValid κ A) (h : NaturalPath n) (x : ℝ) :
    naturalMomentDerivative κ hκ i A h x =
      kineticFlux i (fun ξ => transportAverage (ξ 0) (fun y => naturalFirstVariation A h y ξ) x) +
      kineticMoment i (fun ξ => transportAverage (ξ 0) (fun y => naturalFirstVariation A h y ξ) x) -
      kineticMoment i (naturalFirstVariation A h x) := by
  let F := naturalSourceJet κ hκ 1 A (Fin.snoc 0 h)
  have hs (y : ℝ) : gaussianProfile κ F y = naturalFirstVariation A h y :=
    funext (gaussianProfile_naturalSourceJet_one hκ hA h y)
  have hr : gaussianProfile κ (gaussianTransportL n F) x =
      fun ξ => transportAverage (ξ 0) (fun y => naturalFirstVariation A h y ξ) x := by
    funext ξ
    rw [gaussianProfile_transport]
    simp_rw [hs]
  change gaussianConservativeFluxL κ hκ i (gaussianTransportL n F) x +
    gaussianConservativeMomentL κ hκ i (gaussianTransportL n F) x -
    gaussianConservativeMomentL κ hκ i F x = _
  rw [gaussianConservativeFluxL_apply, gaussianConservativeMomentL_apply,
    gaussianConservativeMomentL_apply, hr, hs]

def naturalMomentOperator {n : ℕ} (κ : ℝ) (hκ : 0 < κ) (i : MomentIndex n) (J : ℝ)
    (A : NaturalPath n) : ℝ →ᵇ ℝ := naturalMomentMap κ hκ i A - BoundedContinuousFunction.const ℝ J

theorem contDiffOn_naturalMomentOperator {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (i : MomentIndex n) (J : ℝ) :
    ContDiffOn ℝ ∞ (naturalMomentOperator κ hκ i J) (NaturalPathInterior κ) :=
  (contDiffOn_naturalMomentMap hκ i).sub contDiffOn_const

/-- Identification with the original physical moment equation, in every
momentum coordinate as well as mass and energy. -/
theorem naturalMomentOperator_eq_physical {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (p : CompactMaxwellianPath n) {A : NaturalPath n} (hA : NaturalPathValid κ A)
    (hcoord : ∀ x, A x = physicalToNatural (p.rho x) (p.mean x) (p.temp x))
    (J₀ : MomentIndex n → ℝ) (i : MomentIndex n) (x : ℝ) :
    naturalMomentOperator κ hκ i (J₀ i) A x = p.momentOperator J₀ x i := by
  have hs (y : ℝ) (ξ : Velocity n) : naturalMaxwellian (A y) ξ = p.source y ξ := by
    rw [hcoord y]
    exact naturalMaxwellian_physicalToNatural (p.positive_rho y) (p.temp_pos y) (p.mean y) ξ
  have hr (y : ℝ) : naturalReconstruct A y = p.reconstruct y := by
    funext ξ
    unfold naturalReconstruct CompactMaxwellianPath.reconstruct
    simp_rw [hs]
  change naturalMomentMap κ hκ i A x - J₀ i = _
  rw [naturalMomentMap_apply hκ i hA, hr]
  simp_rw [hs]
  rfl

end BGK

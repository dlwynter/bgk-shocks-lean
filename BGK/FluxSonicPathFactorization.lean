module

public import BGK.SonicFluxCoordinates
public import BGK.GaussianFactorization

/-! # Physical-space sonic factorization of the actual flux-chart derivative

The factor is defined from the Gaussian first variation and the integrated
characteristic resolvent. Equality holds on every bounded continuous flux
path, including inputs without a spatial derivative.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

def fluxCenterPathL : FluxPath →L[ℝ] FluxPath :=
  (ContinuousLinearMap.fst ℝ ScalarPath (ScalarPath × ScalarPath)).prod 0

@[simp] theorem fluxCenterPathL_apply (W : FluxPath) : fluxCenterPathL W = (W.1, (0, 0)) := rfl

/-- `Q_c + P_c ∂/(1-∂)` on bounded continuous paths. The center component
is the forward exponential resolvent minus identity, so no derivative of
the input is required. -/
def fluxCenterResolventL : FluxPath →L[ℝ] FluxPath :=
  (((transportPathL (-1) - ContinuousLinearMap.id ℝ ScalarPath).comp
    (ContinuousLinearMap.fst ℝ ScalarPath (ScalarPath × ScalarPath))).prod
    (ContinuousLinearMap.snd ℝ ScalarPath (ScalarPath × ScalarPath)))

@[simp] theorem fluxCenterResolventL_apply (W : FluxPath) :
    fluxCenterResolventL W = (transportPathL (-1) W.1 - W.1, W.2) := rfl

def sonicChartSourceL {n : ℕ} (κ : ℝ) (hκ : 0 < κ) (m : ℝ) :
    FluxPath →L[ℝ] GaussianSourceSpace n :=
  (continuousMultilinearCurryFin1 ℝ (NaturalPath n) (GaussianSourceSpace n)
    (naturalSourceJet κ hκ 1 (fluxNaturalPath n (sonicFluxPath n m)))).comp
      (fderiv ℝ (fluxNaturalPath n) (sonicFluxPath n m))

theorem sonicChartSourceL_apply {n : ℕ} {κ m : ℝ} (hκ : 0 < κ)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ)
    (W : FluxPath) (x : ℝ) (ξ : Velocity n) :
    sonicChartSourceL (n := n) κ hκ m W (x, ξ) =
      (naturalMaxwellian (sonicNaturalState n m) ξ *
        naturalPhase (fderiv ℝ (fluxNaturalState n) (sonicFluxState n m) (fluxEvaluationL x W)) ξ) *
          Real.exp (κ * squaredSpeed ξ) := by
  change naturalSourceJet κ hκ 1 (fluxNaturalPath n (sonicFluxPath n m))
    (Fin.snoc 0 (fderiv ℝ (fluxNaturalPath n) (sonicFluxPath n m) W)) (x, ξ) = _
  rw [naturalSourceJet_apply hκ (naturalPathInterior_valid hA.2)]
  simp only [weightedNaturalDifferential, naturalDifferential, Fin.prod_univ_one]
  change _ * naturalPhase (fderiv ℝ (fluxNaturalPath n) (sonicFluxPath n m) W x) ξ * _ = _
  rw [fderiv_fluxNaturalPath_apply hA.1, fluxNaturalPath_eq_state hA.1]
  rfl

theorem sonicChartSourceL_center {n : ℕ} {κ m : ℝ} (hκ : 0 < κ)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ)
    (W : FluxPath) (x : ℝ) (ξ : Velocity n) :
    sonicChartSourceL (n := n) κ hκ m (fluxCenterPathL W) (x, ξ) = W.1 x *
      (naturalMaxwellian (sonicNaturalState n m) ξ * naturalPhase (sonicNaturalCenter n m) ξ *
        Real.exp (κ * squaredSpeed ξ)) := by
  rw [sonicChartSourceL_apply hκ hA]
  have he : fluxEvaluationL x (fluxCenterPathL W) = (W.1 x) • (1, (0, 0)) := by
    ext <;> simp [fluxEvaluationL, fluxCenterPathL]
  rw [he, map_smul]
  change (_ * naturalPhase ((W.1 x) • sonicNaturalCenter n m) ξ) * _ = _
  rw [show naturalPhase ((W.1 x) • sonicNaturalCenter n m) ξ =
    (W.1 x) * naturalPhase (sonicNaturalCenter n m) ξ from (naturalPhaseL ξ).map_smul _ _]
  ring

theorem sonicChartSourceL_center_resolvent {n : ℕ} {κ m : ℝ} (hκ : 0 < κ)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ) (W : FluxPath) :
    sonicChartSourceL (n := n) κ hκ m (fluxCenterPathL (fluxCenterResolventL W)) =
      gaussianFixedTransport (-1) (sonicChartSourceL (n := n) κ hκ m (fluxCenterPathL W)) -
        sonicChartSourceL (n := n) κ hκ m (fluxCenterPathL W) := by
  ext ⟨x, ξ⟩
  simp only [sub_apply, gaussianFixedTransport_apply]
  simp_rw [sonicChartSourceL_center hκ hA]
  change (transportAverage (-1) W.1 x - W.1 x) * _ = _
  have hmul (c : ℝ) : transportAverage (-1) (fun y => W.1 y * c) x =
      transportAverage (-1) W.1 x * c := by
    unfold transportAverage exponentialAverage
    simp_rw [← mul_assoc]
    exact integral_mul_const c _
  rw [hmul]
  ring

theorem sonicChartSourceL_center_zero_flux {n : ℕ} {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ) (W : FluxPath) (i : CollisionIndex n) :
    gaussianConservativeFluxL κ hκ (collisionMomentIndex i)
      (sonicChartSourceL (n := n) κ hκ m (fluxCenterPathL W)) = 0 := by
  have hz := congrFun (sonicCenterCoefficients_zero_flux (n := n) hm) i
  rw [sonicCenterCoefficients, velocityMomentSymbol_naturalDirection_flux] at hz
  have hreal : kineticFlux (collisionMomentIndex i) (fun ξ =>
      naturalMaxwellian (sonicNaturalState n m) ξ * naturalPhase (sonicNaturalCenter n m) ξ) = 0 := by
    simpa only [Pi.zero_apply, Complex.ofReal_eq_zero] using hz
  ext x
  rw [gaussianConservativeFluxL_apply]
  unfold kineticFlux gaussianProfile
  simp_rw [sonicChartSourceL_center hκ hA]
  have he (ξ : Velocity n) : ξ 0 * momentWeight (collisionMomentIndex i) ξ *
      (Real.exp (-κ * squaredSpeed ξ) *
        (W.1 x * (naturalMaxwellian (sonicNaturalState n m) ξ *
          naturalPhase (sonicNaturalCenter n m) ξ * Real.exp (κ * squaredSpeed ξ)))) =
      W.1 x * (ξ 0 * momentWeight (collisionMomentIndex i) ξ *
        (naturalMaxwellian (sonicNaturalState n m) ξ * naturalPhase (sonicNaturalCenter n m) ξ)) := by
    have hexp : Real.exp (-κ * squaredSpeed ξ) * Real.exp (κ * squaredSpeed ξ) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    linear_combination (W.1 x * (ξ 0 * momentWeight (collisionMomentIndex i) ξ) *
      (naturalMaxwellian (sonicNaturalState n m) ξ * naturalPhase (sonicNaturalCenter n m) ξ)) * hexp
  simp_rw [he]
  rw [integral_const_mul]
  change W.1 x * kineticFlux (collisionMomentIndex i) _ = 0
  rw [hreal, mul_zero]

/-- The physical chart factor with its center column replaced by the
Gaussian resolvent primitive. -/
def fluxSonicFactorL {n : ℕ} (κ : ℝ) (hκ : 0 < κ) (m : ℝ) :
    FluxPath →L[ℝ] CollisionMomentPaths n :=
  ContinuousLinearMap.pi fun i =>
    ((gaussianBGKMomentL κ hκ (collisionMomentIndex i)).comp (sonicChartSourceL (n := n) κ hκ m)).comp
      (ContinuousLinearMap.id ℝ FluxPath - fluxCenterPathL) +
    ((gaussianCenterMomentL κ hκ (collisionMomentIndex i)).comp (sonicChartSourceL (n := n) κ hκ m)).comp
      fluxCenterPathL

/-- Exact factorization of the actual Fréchet derivative on all bounded
continuous paths. This is a physical-space identity, not a Fourier test. -/
theorem fderiv_fullFluxPathMomentOperator_sonic_factorization {n : ℕ} {κ m : ℝ}
    (hκ : 0 < κ) (hm : 0 < m) (J : CollisionIndex n → ℝ)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ) :
    fderiv ℝ (fullFluxPathMomentOperator κ hκ J) (sonicFluxPath n m) =
      (fluxSonicFactorL κ hκ m).comp fluxCenterResolventL := by
  rw [fderiv_fullFluxPathMomentOperator hκ J hA]
  apply ContinuousLinearMap.ext
  intro W
  funext i
  apply BoundedContinuousFunction.ext
  intro x
  change gaussianBGKMomentL κ hκ (collisionMomentIndex i) (sonicChartSourceL (n := n) κ hκ m W) x =
    gaussianBGKMomentL κ hκ (collisionMomentIndex i)
      (sonicChartSourceL (n := n) κ hκ m (fluxCenterResolventL W - fluxCenterPathL (fluxCenterResolventL W))) x +
    gaussianCenterMomentL κ hκ (collisionMomentIndex i)
      (sonicChartSourceL (n := n) κ hκ m (fluxCenterPathL (fluxCenterResolventL W))) x
  have hQ : fluxCenterResolventL W - fluxCenterPathL (fluxCenterResolventL W) = W - fluxCenterPathL W := by
    ext <;> simp [fluxCenterResolventL_apply]
  rw [hQ, sonicChartSourceL_center_resolvent hκ hA, gaussianCenterMomentL_apply,
    gaussianCenterMoment_factorization_zero_flux hκ _ _ (sonicChartSourceL_center_zero_flux hκ hm hA W i)]
  rw [map_sub, map_sub]
  simp

/-- The Gaussian domain required above exists at every actual sonic state. -/
theorem exists_fluxSonicFactorL {n : ℕ} {m : ℝ} (hm : 0 < m) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ,
      sonicFluxPath n m ∈ FluxPathGaussianDomain n κ ∧
      ∀ J : CollisionIndex n → ℝ,
        fderiv ℝ (fullFluxPathMomentOperator κ hκ J) (sonicFluxPath n m) =
          (fluxSonicFactorL κ hκ m).comp fluxCenterResolventL := by
  have hphysical := sonicFluxPath_mem (n := n) hm
  obtain ⟨κ, hκ, hN⟩ := physicalNaturalPath_exists_interior
    (fluxPhysicalComponents_mem (n := n) hphysical)
  exact ⟨κ, hκ, ⟨hphysical, hN⟩, fun J =>
    fderiv_fullFluxPathMomentOperator_sonic_factorization hκ hm J ⟨hphysical, hN⟩⟩

end BGK

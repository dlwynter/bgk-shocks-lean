module

public import BGK.FluxStateDifferential
public import BGK.FluxCenterIdentity
public import BGK.KineticFourierModes
public import BGK.VelocityMomentSymbol
public import BGK.SonicSymbol
public import BGK.FourierDerivative

/-! # Identifying the actual flux-chart derivative with collision coordinates

Evaluation of the Banach-space chart derivative equals the derivative of the
finite-dimensional physical chart. The actual moment-map derivative is then
identified by the chain rule and by its characteristic integral. In
particular a constant sonic center direction gives a genuine kernel vector
of the Gaussian flux matrix.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK
open MeasureTheory Set Filter
open scoped Topology ContDiff BoundedContinuousFunction

def fluxEvaluationL (x : ℝ) : FluxPath →L[ℝ] FluxState :=
  let e := BoundedContinuousFunction.evalCLM ℝ x (β := ℝ)
  (e.comp (ContinuousLinearMap.fst ℝ ScalarPath (ScalarPath × ScalarPath))).prod
    ((e.comp ((ContinuousLinearMap.fst ℝ ScalarPath ScalarPath).comp
      (ContinuousLinearMap.snd ℝ ScalarPath (ScalarPath × ScalarPath)))).prod
      (e.comp ((ContinuousLinearMap.snd ℝ ScalarPath ScalarPath).comp
        (ContinuousLinearMap.snd ℝ ScalarPath (ScalarPath × ScalarPath)))))

@[simp] theorem fluxEvaluationL_apply (x : ℝ) (A : FluxPath) :
    fluxEvaluationL x A = (A.1 x, (A.2.1 x, A.2.2 x)) := rfl

@[simp] theorem fluxEvaluationL_constant (x : ℝ) (b : FluxState) :
    fluxEvaluationL x (constantFluxPath b.1 b.2.1 b.2.2) = b := rfl

theorem fluxNaturalPath_eq_state {n : ℕ} {A : FluxPath} (hA : A ∈ FluxPathDomain) (x : ℝ) :
    fluxNaturalPath n A x = fluxNaturalState n (fluxEvaluationL x A) :=
  fluxNaturalPath_apply hA x

theorem fluxNaturalPath_constant {n : ℕ} {b : FluxState}
    (hA : constantFluxPath b.1 b.2.1 b.2.2 ∈ FluxPathDomain) :
    fluxNaturalPath n (constantFluxPath b.1 b.2.1 b.2.2) =
      BoundedContinuousFunction.const ℝ (fluxNaturalState n b) := by
  apply BoundedContinuousFunction.ext
  intro x
  exact fluxNaturalPath_eq_state hA x

theorem fderiv_fluxNaturalPath_apply {n : ℕ} {A : FluxPath}
    (hA : A ∈ FluxPathDomain) (W : FluxPath) (x : ℝ) :
    fderiv ℝ (fluxNaturalPath n) A W x =
      fderiv ℝ (fluxNaturalState n) (fluxEvaluationL x A) (fluxEvaluationL x W) := by
  have hpath := ((BoundedContinuousFunction.evalCLM ℝ x (β := NaturalState n)).hasFDerivAt).comp A
    ((contDiffAt_fluxNaturalPath n hA).differentiableAt (by simp)).hasFDerivAt
  have hT : 0 < fluxChartTemperature (A.1 x) (A.2.1 x) (A.2.2 x) :=
    positiveScalarPath_pos hA.2 x
  have hstate := ((contDiffAt_fluxNaturalState
    n (b := fluxEvaluationL x A) (positiveScalarPath_pos hA.1 x) hT).differentiableAt
      (by simp)).hasFDerivAt.comp A (fluxEvaluationL x).hasFDerivAt
  have he : (fun B : FluxPath => fluxNaturalState n (fluxEvaluationL x B)) =ᶠ[𝓝 A]
      (fun B => fluxNaturalPath n B x) := by
    filter_upwards [isOpen_fluxPathDomain.mem_nhds hA] with B hB
    exact (fluxNaturalPath_eq_state hB x).symm
  have hu := (hpath.congr_of_eventuallyEq he).unique hstate
  exact congrArg (fun L : FluxPath →L[ℝ] NaturalState n => L W) hu

/-- The concrete chain-rule derivative of all actual BGK collision moments. -/
def fluxMomentDerivative {n : ℕ} (κ : ℝ) (hκ : 0 < κ) (A : FluxPath) :
    FluxPath →L[ℝ] CollisionMomentPaths n :=
  ContinuousLinearMap.pi fun i =>
    (naturalMomentDerivative κ hκ (collisionMomentIndex i) (fluxNaturalPath n A)).comp
      (fderiv ℝ (fluxNaturalPath n) A)

theorem hasFDerivAt_fullFluxPathMomentOperator {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) {A : FluxPath} (hA : A ∈ FluxPathGaussianDomain n κ) :
    HasFDerivAt (fullFluxPathMomentOperator κ hκ J) (fluxMomentDerivative κ hκ A) A := by
  apply hasFDerivAt_pi.mpr
  intro i
  exact ((hasFDerivAt_naturalMomentMap hκ (collisionMomentIndex i) hA.2).comp A
    ((contDiffAt_fluxNaturalPath n hA.1).differentiableAt (by simp)).hasFDerivAt).sub_const _

theorem fderiv_fullFluxPathMomentOperator {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) {A : FluxPath} (hA : A ∈ FluxPathGaussianDomain n κ) :
    fderiv ℝ (fullFluxPathMomentOperator κ hκ J) A = fluxMomentDerivative κ hκ A :=
  (hasFDerivAt_fullFluxPathMomentOperator hκ J hA).fderiv

theorem fluxMomentDerivative_apply {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {A : FluxPath} (hA : A ∈ FluxPathGaussianDomain n κ)
    (W : FluxPath) (i : CollisionIndex n) (x : ℝ) :
    fluxMomentDerivative κ hκ A W i x =
      kineticFlux (collisionMomentIndex i)
        (fun ξ => transportAverage (ξ 0) (fun y => naturalMaxwellian (fluxNaturalPath n A y) ξ *
          naturalPhase (fderiv ℝ (fluxNaturalState n) (fluxEvaluationL y A) (fluxEvaluationL y W)) ξ) x) +
      kineticMoment (collisionMomentIndex i)
        (fun ξ => transportAverage (ξ 0) (fun y => naturalMaxwellian (fluxNaturalPath n A y) ξ *
          naturalPhase (fderiv ℝ (fluxNaturalState n) (fluxEvaluationL y A) (fluxEvaluationL y W)) ξ) x) -
      kineticMoment (collisionMomentIndex i)
        (fun ξ => naturalMaxwellian (fluxNaturalPath n A x) ξ *
          naturalPhase (fderiv ℝ (fluxNaturalState n) (fluxEvaluationL x A) (fluxEvaluationL x W)) ξ) := by
  change naturalMomentDerivative κ hκ (collisionMomentIndex i) (fluxNaturalPath n A)
    (fderiv ℝ (fluxNaturalPath n) A W) x = _
  rw [naturalMomentDerivative_apply hκ _ (naturalPathInterior_valid hA.2)]
  have hv (y : ℝ) : naturalFirstVariation (fluxNaturalPath n A)
      (fderiv ℝ (fluxNaturalPath n) A W) y =
      fun ξ => naturalMaxwellian (fluxNaturalPath n A y) ξ *
        naturalPhase (fderiv ℝ (fluxNaturalState n) (fluxEvaluationL y A) (fluxEvaluationL y W)) ξ := by
    funext ξ
    rw [naturalFirstVariation, fderiv_fluxNaturalPath_apply hA.1]
  simp_rw [hv]

theorem fluxMomentDerivative_constant {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {b : FluxState} (hA : constantFluxPath b.1 b.2.1 b.2.2 ∈ FluxPathGaussianDomain n κ)
    (w : FluxState) (i : CollisionIndex n) (x : ℝ) :
    fluxMomentDerivative κ hκ (constantFluxPath b.1 b.2.1 b.2.2)
      (constantFluxPath w.1 w.2.1 w.2.2) i x =
      kineticFlux (collisionMomentIndex i) (fun ξ => naturalMaxwellian (fluxNaturalState n b) ξ *
        naturalPhase (fderiv ℝ (fluxNaturalState n) b w) ξ) := by
  rw [fluxMomentDerivative_apply hκ hA]
  have he (y : ℝ) : fluxNaturalPath n (constantFluxPath b.1 b.2.1 b.2.2) y =
      fluxNaturalState n b := fluxNaturalPath_eq_state hA.1 y
  simp_rw [he]
  simp only [fluxEvaluationL_apply, constantFluxPath,
    BoundedContinuousFunction.const_apply, transportAverage_const, add_sub_cancel_right]

def scalarFourierPath (φ : ℂ →L[ℝ] ℝ) (k : ℝ) : ScalarPath :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => φ (complexMode k x))
    (φ.continuous.comp (continuous_complexMode k)) ‖φ‖ (fun x => by
      simpa only [complexMode_norm, mul_one] using φ.le_opNorm (complexMode k x))

def fluxFourierPath (φ : ℂ →L[ℝ] ℝ) (k : ℝ) (w : FluxState) : FluxPath :=
  (w.1 • scalarFourierPath φ k, (w.2.1 • scalarFourierPath φ k, w.2.2 • scalarFourierPath φ k))

@[simp] theorem fluxEvaluationL_fourier (φ : ℂ →L[ℝ] ℝ) (k : ℝ) (w : FluxState) (x : ℝ) :
    fluxEvaluationL x (fluxFourierPath φ k w) = φ (complexMode k x) • w := by
  apply Prod.ext
  · exact mul_comm _ _
  · apply Prod.ext <;> exact mul_comm _ _

theorem fderiv_fluxNaturalPath_fourier {n : ℕ} {b : FluxState}
    (hA : constantFluxPath b.1 b.2.1 b.2.2 ∈ FluxPathDomain)
    (φ : ℂ →L[ℝ] ℝ) (k : ℝ) (w : FluxState) :
    fderiv ℝ (fluxNaturalPath n) (constantFluxPath b.1 b.2.1 b.2.2)
      (fluxFourierPath φ k w) =
      naturalFourierPath φ k (fderiv ℝ (fluxNaturalState n) b w) := by
  apply BoundedContinuousFunction.ext
  intro x
  rw [fderiv_fluxNaturalPath_apply hA, fluxEvaluationL_constant, fluxEvaluationL_fourier,
    map_smul, naturalFourierPath_apply]

/-- The actual Banach derivative of the physical flux-chart BGK equation
on a cosine or sine direction is the actual kinetic Fourier multiplier,
with the exact chart differential converting its amplitude. -/
theorem fderiv_fullFluxPathMomentOperator_fourier {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) {b : FluxState}
    (hA : constantFluxPath b.1 b.2.1 b.2.2 ∈ FluxPathGaussianDomain n κ)
    (φ : ℂ →L[ℝ] ℝ) (k : ℝ) (w : FluxState) (i : CollisionIndex n) (x : ℝ) :
    fderiv ℝ (fullFluxPathMomentOperator κ hκ J) (constantFluxPath b.1 b.2.1 b.2.2)
      (fluxFourierPath φ k w) i x =
      φ (complexMode k x * kineticSymbol (fluxNaturalState n b) k
        (naturalDirectionCoefficients (fderiv ℝ (fluxNaturalState n) b w)) i) := by
  rw [fderiv_fullFluxPathMomentOperator hκ J hA]
  change naturalMomentDerivative κ hκ (collisionMomentIndex i)
    (fluxNaturalPath n (constantFluxPath b.1 b.2.1 b.2.2))
    (fderiv ℝ (fluxNaturalPath n) (constantFluxPath b.1 b.2.1 b.2.2) (fluxFourierPath φ k w)) x = _
  rw [fderiv_fluxNaturalPath_fourier hA.1, fluxNaturalPath_constant hA.1]
  have hη : 2 * κ ≤ (fluxNaturalState n b).2.2 := by
    have h := naturalPathInterior_valid hA.2 0
    rw [fluxNaturalPath_eq_state hA.1] at h
    exact h
  exact naturalMomentDerivative_fourier hκ _ _ hη φ k x i

theorem velocityMomentSymbol_naturalDirection_flux {n : ℕ} (η h : NaturalState n)
    (i : CollisionIndex n) :
    velocityMomentSymbol η 1 (naturalDirectionCoefficients h) i =
      (kineticFlux (collisionMomentIndex i) (fun ξ => naturalMaxwellian η ξ * naturalPhase h ξ) : ℂ) := by
  unfold velocityMomentSymbol kineticFlux
  dsimp only
  calc
    _ = ∫ ξ, ((ξ 0 * momentWeight (collisionMomentIndex i) ξ *
        (naturalMaxwellian η ξ * naturalPhase h ξ) : ℝ) : ℂ) ∂velocityMeasure n := by
      apply integral_congr_ae
      exact Eventually.of_forall fun ξ => by
        simp only [velocityMomentIntegrand, collisionPolynomial_naturalDirection, pow_one,
          collisionWeight, Complex.ofReal_mul]
        ring
    _ = _ := integral_ofReal

def sonicFluxState (n : ℕ) (m : ℝ) : FluxState :=
  (sonicVolume (gasDimension n) m, (m, momentumFlux m))

def sonicNaturalState (n : ℕ) (m : ℝ) : NaturalState n :=
  fluxNaturalState n (sonicFluxState n m)

def sonicNaturalCenter (n : ℕ) (m : ℝ) : NaturalState n :=
  fderiv ℝ (fluxNaturalState n) (sonicFluxState n m) (1, (0, 0))

/-- Collision coordinates of the actual volume tangent in the sonic flux chart. -/
def sonicCenterCoefficients (n : ℕ) (m : ℝ) : CollisionCoefficients n :=
  naturalDirectionCoefficients (sonicNaturalCenter n m)

theorem sonicNaturalState_temperature_pos {n : ℕ} {m : ℝ} (hm : 0 < m) :
    0 < (sonicNaturalState n m).2.2 := by
  obtain ⟨hy, hp⟩ := sonicVolume_physical (gasDimension_ge_one n) hm
  change 0 < 1 / (2 * fluxChartTemperature (sonicVolume (gasDimension n) m) m (momentumFlux m))
  exact one_div_pos.mpr (mul_pos (by norm_num) (fluxChartTemperature_pos hy hp))

theorem sonicNaturalCenter_temperature_pos {n : ℕ} {m : ℝ} (hm : 0 < m) :
    0 < (sonicNaturalCenter n m).2.2 := by
  obtain ⟨hy, hp⟩ := sonicVolume_physical (gasDimension_ge_one n) hm
  have hT := fluxChartTemperature_pos hy hp
  have hd : 0 < gasDimension n + 1 := by have := gasDimension_ge_one n; linarith
  have hP : 0 < momentumFlux m := by unfold momentumFlux; positivity
  have hTd : momentumFlux m - 2 * m ^ 2 * sonicVolume (gasDimension n) m =
      -(momentumFlux m / (gasDimension n + 1)) := by
    rw [sonicVolume_formula hd.ne' hm.ne']
    field_simp
    ring
  change 0 < (fderiv ℝ (fluxNaturalState n) (sonicFluxState n m) (1, (0, 0))).2.2
  rw [fderiv_fluxNaturalState_temperature n hy hT, fluxPhysicalStateDerivative_apply]
  simp only [sonicFluxState, mul_one, mul_zero, sub_zero, add_zero]
  rw [hTd, neg_neg]
  exact div_pos (div_pos hP hd) (mul_pos (by norm_num) (sq_pos_of_pos hT))

theorem sonicCenterCoefficients_ne_zero {n : ℕ} {m : ℝ} (hm : 0 < m) :
    sonicCenterCoefficients n m ≠ 0 := by
  intro h
  have he := congrFun h (some none)
  change -2 * ((sonicNaturalCenter n m).2.2 : ℂ) = 0 at he
  have hnonzero : ((sonicNaturalCenter n m).2.2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sonicNaturalCenter_temperature_pos hm).ne'
  exact (mul_ne_zero (by norm_num) hnonzero) he

/-- The center tangent from the actual physical chart belongs to the kernel
used in the constructed sonic convolution inverse. -/
theorem sonicCenterCoefficients_zero_flux {n : ℕ} {m : ℝ} (hm : 0 < m) :
    velocityMomentSymbol (sonicNaturalState n m) 1 (sonicCenterCoefficients n m) = 0 := by
  have hphysical := sonicFluxPath_mem (n := n) hm
  obtain ⟨κ, hκ, hN⟩ := physicalNaturalPath_exists_interior
    (fluxPhysicalComponents_mem (n := n) hphysical)
  have hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ := ⟨hphysical, hN⟩
  have hzero := fderiv_fullFluxPathMomentOperator_center hκ hm.ne'
    (fun _ : CollisionIndex n => 0) hA
  rw [fderiv_fullFluxPathMomentOperator hκ _ hA] at hzero
  funext i
  have hz := congrArg (fun f : CollisionMomentPaths n => f i 0) hzero
  have hf := fluxMomentDerivative_constant hκ (b := sonicFluxState n m) hA
    (1, (0, 0)) i 0
  have hflux : kineticFlux (collisionMomentIndex i)
      (fun ξ => naturalMaxwellian (sonicNaturalState n m) ξ *
        naturalPhase (sonicNaturalCenter n m) ξ) = 0 := hf.symm.trans hz
  change velocityMomentSymbol (sonicNaturalState n m) 1
    (naturalDirectionCoefficients (sonicNaturalCenter n m)) i = 0
  rw [velocityMomentSymbol_naturalDirection_flux, hflux, Complex.ofReal_zero]

theorem fluxKernelProjection_sonicCenter {n : ℕ} {m : ℝ} (hm : 0 < m) :
    fluxKernelProjection (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm)
      (sonicCenterCoefficients n m) = sonicCenterCoefficients n m :=
  fluxKernelProjection_on_kernel _ _ (sonicCenterCoefficients_zero_flux hm)

theorem sonicSymbol_centerDirection {n : ℕ} {m : ℝ} (hm : 0 < m) (k : ℝ) :
    sonicSymbolL (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm) k
      (sonicCenterCoefficients n m) =
      centerSymbol (sonicNaturalState n m) k (sonicCenterCoefficients n m) := by
  rw [sonicSymbolL_apply, fluxKernelProjection_sonicCenter hm, sub_self]
  have hzero : kineticSymbol (sonicNaturalState n m) k 0 = 0 :=
    (kineticSymbolL (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm) k).map_zero
  rw [hzero, zero_add]

end BGK

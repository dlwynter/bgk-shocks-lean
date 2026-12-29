module

public import BGK.SonicFamilyCoordinates
public import BGK.VelocityConvolutionContinuity

/-! # Discharged Gaussian domination for parameter-dependent BGK kernels -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

theorem continuous_collisionCoefficientBound (n : ℕ) :
    Continuous (collisionCoefficientBound (n := n)) := by
  unfold collisionCoefficientBound
  exact continuous_finsetSum _ (fun i _ => (continuous_apply i).norm)

theorem continuous_collisionPolynomial_coefficients {n : ℕ} (ξ : Velocity n) :
    Continuous (fun a : CollisionCoefficients n => collisionPolynomial a ξ) := by
  unfold collisionPolynomial
  exact continuous_finsetSum _ (fun i _ => (continuous_apply i).mul continuous_const)

theorem continuousAt_bgkConvolutionWeight_parameter {X : Type*} [TopologicalSpace X]
    {n : ℕ} {η : X → NaturalState n} {a : X → CollisionCoefficients n} {x : X}
    (hη : ContinuousAt η x) (ha : ContinuousAt a x) (p : ℕ) (i : CollisionIndex n) (ξ : Velocity n) :
    ContinuousAt (fun y => bgkConvolutionWeight (η y) p (a y) i ξ) x := by
  unfold bgkConvolutionWeight
  exact (Complex.continuous_ofReal.continuousAt.comp
    ((contDiff_naturalMaxwellian ξ).continuous.continuousAt.comp hη)).mul
      (continuousAt_const.mul ((continuous_collisionPolynomial_coefficients ξ).continuousAt.comp ha))

/-- A uniform Gaussian majorant for an actual binomial BGK source weight
and any prescribed absolute velocity moment. -/
theorem bgkConvolutionWeight_band_bound {n : ℕ} {κ H A : ℝ} (hκ : 0 < κ)
    {η : NaturalState n} (hη : η ∈ naturalBand n κ H)
    {a : CollisionCoefficients n} (ha : collisionCoefficientBound a ≤ A)
    (p r : ℕ) (i : CollisionIndex n) (ξ : Velocity n) :
    ‖bgkConvolutionWeight η p a i ξ‖ * |ξ 0| ^ r ≤
      (naturalDerivativeBound n κ H 0 * (2 ^ p * A)) *
        ((1 + squaredSpeed ξ) ^ (r + p + 2) * Real.exp (-κ * squaredSpeed ξ)) := by
  have hM := naturalDifferential_le_envelope hκ hη 0 (fun j => Fin.elim0 j) ξ
  simp only [naturalDifferential, Fin.prod_univ_zero, mul_one, naturalDerivativeEnvelope] at hM
  have hS : 0 ≤ 1 + squaredSpeed ξ := by linarith [squaredSpeed_nonneg ξ]
  have hv : ‖1 + (ξ 0 : ℂ)‖ ≤ 2 * (1 + squaredSpeed ξ) := by
    calc
      _ ≤ 1 + |ξ 0| := by simpa only [norm_one, Complex.norm_real, Real.norm_eq_abs] using norm_add_le (1 : ℂ) (ξ 0 : ℂ)
      _ ≤ _ := by linarith [abs_coordinate_le_one_add_squaredSpeed ξ 0, squaredSpeed_nonneg ξ]
  have hpoly : ‖(collisionWeight i ξ : ℂ) * (1 + (ξ 0 : ℂ)) ^ p * collisionPolynomial a ξ‖ * |ξ 0| ^ r ≤
      (2 ^ p * A) * (1 + squaredSpeed ξ) ^ (r + p + 2) := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ ((1 + squaredSpeed ξ) * (2 * (1 + squaredSpeed ξ)) ^ p *
          (A * (1 + squaredSpeed ξ))) * (1 + squaredSpeed ξ) ^ r :=
        mul_le_mul
          (mul_le_mul (mul_le_mul (abs_momentWeight_le_one_add_squaredSpeed (collisionMomentIndex i) ξ)
            (pow_le_pow_left₀ (norm_nonneg _) hv p) (by positivity) hS)
            ((norm_collisionPolynomial_le a ξ).trans (mul_le_mul_of_nonneg_right ha hS))
            (norm_nonneg _) (by positivity))
          (pow_le_pow_left₀ (abs_nonneg _) (abs_coordinate_le_one_add_squaredSpeed ξ 0) r)
          (by positivity) (by have := (collisionCoefficientBound_nonneg a).trans ha; positivity)
      _ = _ := by simp only [pow_add, mul_pow]; ring
  unfold bgkConvolutionWeight
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  calc
    _ ≤ (naturalDerivativeBound n κ H 0 * Real.exp (-κ * squaredSpeed ξ)) *
        ((2 ^ p * A) * (1 + squaredSpeed ξ) ^ (r + p + 2)) :=
      mul_le_mul hM hpoly (by positivity) (by positivity [naturalDerivativeBound_pos n hκ H 0])
    _ = _ := by ring

/-- Every continuous positive-temperature parameter family has a common,
explicitly integrable local Gaussian envelope. No domination assumption
is supplied by the caller. -/
theorem bgkConvolutionWeight_local_domination {X : Type*} [TopologicalSpace X]
    {n : ℕ} {η : X → NaturalState n} {a : X → CollisionCoefficients n} {x : X}
    (hη : ContinuousAt η x) (ha : ContinuousAt a x) (hc : 0 < (η x).2.2)
    (p r : ℕ) (i : CollisionIndex n) :
    ∃ B : Velocity n → ℝ, Integrable B (velocityMeasure n) ∧
      (∀ ξ, ‖bgkConvolutionWeight (η x) p (a x) i ξ‖ * |ξ 0| ^ r ≤ B ξ) ∧
      ∀ᶠ y in 𝓝 x, ∀ ξ, ‖bgkConvolutionWeight (η y) p (a y) i ξ‖ * |ξ 0| ^ r ≤ B ξ := by
  let κ := (η x).2.2 / 4
  let H := ‖η x‖ + 1
  let A := collisionCoefficientBound (a x) + 1
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hH : ∀ᶠ y in 𝓝 x, ‖η y‖ < H := hη.norm.eventually_lt continuous_const.continuousAt (by dsimp [H]; linarith)
  have hA : ∀ᶠ y in 𝓝 x, collisionCoefficientBound (a y) < A :=
    ((continuous_collisionCoefficientBound n).continuousAt.comp ha).eventually_lt
      continuous_const.continuousAt (by dsimp [A]; linarith)
  have hT : ∀ᶠ y in 𝓝 x, 2 * κ < (η y).2.2 :=
    continuous_const.continuousAt.eventually_lt hη.snd.snd (by dsimp [κ]; linarith)
  refine ⟨fun ξ => (naturalDerivativeBound n κ H 0 * (2 ^ p * A)) *
    ((1 + squaredSpeed ξ) ^ (r + p + 2) * Real.exp (-κ * squaredSpeed ξ)),
    (polynomial_gaussian_integrable hκ (r + p + 2)).const_mul _, ?_, ?_⟩
  · intro ξ
    exact bgkConvolutionWeight_band_bound hκ ⟨by dsimp [H]; linarith, by dsimp [κ]; linarith⟩
      (by dsimp [A]; linarith) p r i ξ
  · filter_upwards [hH, hA, hT] with y hy hAy hTy
    intro ξ
    exact bgkConvolutionWeight_band_bound hκ ⟨hy.le, hTy.le⟩ hAy.le p r i ξ

/-- The velocity-side weighted L1 difference tends to zero for the actual
Gaussian source weights, with local domination discharged above. -/
theorem bgkConvolutionWeight_tendsto_moment {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {n : ℕ} {η : X → NaturalState n} {a : X → CollisionCoefficients n} {x : X}
    (hη : ContinuousAt η x) (ha : ContinuousAt a x) (hc : 0 < (η x).2.2)
    (p r : ℕ) (i : CollisionIndex n) :
    Tendsto (fun y => ∫ ξ, ‖bgkConvolutionWeight (η y) p (a y) i ξ - bgkConvolutionWeight (η x) p (a x) i ξ‖ *
      |ξ 0| ^ r ∂velocityMeasure n) (𝓝 x) (𝓝 0) := by
  obtain ⟨B, hBi, hB0, hB⟩ := bgkConvolutionWeight_local_domination hη ha hc p r i
  have hm : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun ξ =>
      ‖bgkConvolutionWeight (η y) p (a y) i ξ - bgkConvolutionWeight (η x) p (a x) i ξ‖ * |ξ 0| ^ r) (velocityMeasure n) :=
    Eventually.of_forall fun y =>
      ((((continuous_bgkConvolutionWeight _ _ _ _).sub (continuous_bgkConvolutionWeight _ _ _ _)).norm).mul
        ((continuous_apply 0).abs.pow r)).aestronglyMeasurable
  have hbound : ∀ᶠ y in 𝓝 x, ∀ᵐ ξ ∂velocityMeasure n,
      ‖‖bgkConvolutionWeight (η y) p (a y) i ξ - bgkConvolutionWeight (η x) p (a x) i ξ‖ * |ξ 0| ^ r‖ ≤ 2 * B ξ := by
    filter_upwards [hB] with y hy
    exact Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc
        _ ≤ (‖bgkConvolutionWeight (η y) p (a y) i ξ‖ + ‖bgkConvolutionWeight (η x) p (a x) i ξ‖) * |ξ 0| ^ r :=
          mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)
        _ ≤ 2 * B ξ := by rw [add_mul]; linarith [hy ξ, hB0 ξ]
  have hlim : ∀ᵐ ξ ∂velocityMeasure n, Tendsto
      (fun y => ‖bgkConvolutionWeight (η y) p (a y) i ξ - bgkConvolutionWeight (η x) p (a x) i ξ‖ * |ξ 0| ^ r)
      (𝓝 x) (𝓝 (0 : ℝ)) := by
    exact Eventually.of_forall fun ξ => by
      have ht := ((continuousAt_bgkConvolutionWeight_parameter hη ha p i ξ).sub_const (bgkConvolutionWeight (η x) p (a x) i ξ)).norm.mul_const (|ξ 0| ^ r)
      simpa only [sub_self, norm_zero, zero_mul] using ht
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (fun ξ => 2 * B ξ) hm hbound (hBi.const_mul 2) hlim

theorem bgkConvolutionWeight_difference_integrable {n : ℕ} {η θ : NaturalState n}
    (hη : 0 < η.2.2) (hθ : 0 < θ.2.2) (p r : ℕ)
    (a b : CollisionCoefficients n) (i : CollisionIndex n) :
    Integrable (fun ξ => ‖bgkConvolutionWeight η p a i ξ - bgkConvolutionWeight θ p b i ξ‖ * |ξ 0| ^ r)
      (velocityMeasure n) := by
  have hs : Integrable (fun ξ => ‖bgkConvolutionWeight η p a i ξ‖ * |ξ 0| ^ r +
      ‖bgkConvolutionWeight θ p b i ξ‖ * |ξ 0| ^ r) (velocityMeasure n) :=
    (bgkConvolutionWeight_moment_integrable hη p r a i).add (bgkConvolutionWeight_moment_integrable hθ p r b i)
  apply hs.mono'
    ((((continuous_bgkConvolutionWeight _ _ _ _).sub (continuous_bgkConvolutionWeight _ _ _ _)).norm).mul
      ((continuous_apply 0).abs.pow r)).aestronglyMeasurable
  exact Eventually.of_forall fun ξ => by
    change ‖‖bgkConvolutionWeight η p a i ξ - bgkConvolutionWeight θ p b i ξ‖ * |ξ 0| ^ r‖ ≤
      ‖bgkConvolutionWeight η p a i ξ‖ * |ξ 0| ^ r + ‖bgkConvolutionWeight θ p b i ξ‖ * |ξ 0| ^ r
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)

/-- Actual Gaussian velocity-integrated kernels are continuous in every
polynomial displacement moment. All domination inputs are proved. -/
theorem bgkConvolutionKernel_tendsto_moment {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {n : ℕ} {η : X → NaturalState n} {a : X → CollisionCoefficients n} {x : X}
    (hη : ContinuousAt η x) (ha : ContinuousAt a x) (hc : ∀ y, 0 < (η y).2.2)
    (p r : ℕ) (i : CollisionIndex n) :
    Tendsto (fun y => ∫ t, ‖velocityConvolutionKernel (bgkConvolutionWeight (η y) p (a y) i) t -
      velocityConvolutionKernel (bgkConvolutionWeight (η x) p (a x) i) t‖ * |t| ^ r) (𝓝 x) (𝓝 0) :=
  velocityConvolutionKernel_tendsto_moment r
    (fun _y => continuous_bgkConvolutionWeight _ _ _ _) (continuous_bgkConvolutionWeight _ _ _ _)
    (fun y => bgkConvolutionWeight_norm_integrable (hc y) p (a y) i)
    (bgkConvolutionWeight_norm_integrable (hc x) p (a x) i)
    (Eventually.of_forall fun y => bgkConvolutionWeight_difference_integrable (hc y) (hc x) p r (a y) (a x) i)
    (bgkConvolutionWeight_tendsto_moment hη ha (hc x) p r i)

theorem continuousAt_bgkConvolutionWeight_integral {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {n : ℕ} {η : X → NaturalState n} {a : X → CollisionCoefficients n} {x : X}
    (hη : ContinuousAt η x) (ha : ContinuousAt a x) (hc : ∀ y, 0 < (η y).2.2)
    (p : ℕ) (i : CollisionIndex n) :
    ContinuousAt (fun y => ∫ ξ, bgkConvolutionWeight (η y) p (a y) i ξ ∂velocityMeasure n) x := by
  obtain ⟨B, hBi, _, hB⟩ := bgkConvolutionWeight_local_domination hη ha (hc x) p 0 i
  apply continuousAt_of_dominated
    (Eventually.of_forall fun y => (bgkConvolutionWeight_integrable (hc y) p (a y) i).aestronglyMeasurable)
    (hB.mono fun y hy => Eventually.of_forall fun ξ => by simpa only [pow_zero, mul_one] using hy ξ) hBi
  exact Eventually.of_forall fun ξ => continuousAt_bgkConvolutionWeight_parameter hη ha p i ξ

theorem velocityMomentSymbol_zero_eq_weight_integral {n : ℕ} (η : NaturalState n)
    (a : CollisionCoefficients n) (i : CollisionIndex n) :
    velocityMomentSymbol η 0 a i = ∫ ξ, bgkConvolutionWeight η 0 a i ξ ∂velocityMeasure n := by
  unfold velocityMomentSymbol velocityMomentIntegrand bgkConvolutionWeight
  simp only [pow_zero, mul_one]

end BGK


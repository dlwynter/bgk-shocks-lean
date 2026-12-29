module

public import BGK.KineticSymbol

/-! # Gaussian moment matrices in collision-polynomial coordinates

The mass Gram matrix and every even normal-velocity weighted Gram matrix
are invertible. All matrices are defined by the actual velocity integrals.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology ComplexConjugate

def collisionPair {n : ℕ} (a b : CollisionCoefficients n) : ℂ := ∑ i, conj (a i) * b i

def velocityMomentIntegrand {n : ℕ} (η : NaturalState n) (r : ℕ)
    (a : CollisionCoefficients n) (i : CollisionIndex n) (ξ : Velocity n) : ℂ :=
  (naturalMaxwellian η ξ : ℂ) *
    ((collisionWeight i ξ : ℂ) * (ξ 0 : ℂ) ^ r * collisionPolynomial a ξ)

theorem velocityMoment_polynomial_bound {n : ℕ} (r : ℕ) (a : CollisionCoefficients n)
    (i : CollisionIndex n) (ξ : Velocity n) :
    ‖(collisionWeight i ξ : ℂ) * (ξ 0 : ℂ) ^ r * collisionPolynomial a ξ‖ ≤
      collisionCoefficientBound a * (1 + squaredSpeed ξ) ^ (r + 2) := by
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hS : 0 ≤ 1 + squaredSpeed ξ := by linarith [squaredSpeed_nonneg ξ]
  calc
    _ ≤ ((1 + squaredSpeed ξ) * (1 + squaredSpeed ξ) ^ r) *
        (collisionCoefficientBound a * (1 + squaredSpeed ξ)) :=
      mul_le_mul
        (mul_le_mul (abs_momentWeight_le_one_add_squaredSpeed (collisionMomentIndex i) ξ)
          (pow_le_pow_left₀ (abs_nonneg _) (abs_coordinate_le_one_add_squaredSpeed ξ 0) r)
          (by positivity) hS)
        (norm_collisionPolynomial_le a ξ) (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; ring

theorem velocityMoment_integrable {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (r : ℕ) (a : CollisionCoefficients n) (i : CollisionIndex n) :
    Integrable (velocityMomentIntegrand η r a i) (velocityMeasure n) := by
  exact naturalMaxwellian_mul_integrable hc
    (((Complex.continuous_ofReal.comp (continuous_collisionWeight i)).mul
      ((Complex.continuous_ofReal.comp (continuous_apply 0)).pow r)).mul
        (continuous_collisionPolynomial a)) (r + 2) (velocityMoment_polynomial_bound r a i)

def velocityMomentSymbol {n : ℕ} (η : NaturalState n) (r : ℕ)
    (a : CollisionCoefficients n) : CollisionCoefficients n :=
  fun i => ∫ ξ, velocityMomentIntegrand η r a i ξ ∂velocityMeasure n

def velocityMomentSymbolL {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (r : ℕ) :
    CollisionCoefficients n →ₗ[ℂ] CollisionCoefficients n where
  toFun := velocityMomentSymbol η r
  map_add' a b := by
    funext i
    unfold velocityMomentSymbol velocityMomentIntegrand
    simp only [collisionPolynomial_add, mul_add, Pi.add_apply]
    exact integral_add (velocityMoment_integrable hc r a i) (velocityMoment_integrable hc r b i)
  map_smul' c a := by
    funext i
    unfold velocityMomentSymbol
    have he : velocityMomentIntegrand η r (c • a) i = fun ξ => c * velocityMomentIntegrand η r a i ξ := by
      funext ξ
      rw [velocityMomentIntegrand, collisionPolynomial_smul]
      unfold velocityMomentIntegrand
      ring
    rw [he, integral_const_mul]
    rfl

def velocityMomentQuadratic {n : ℕ} (η : NaturalState n) (r : ℕ)
    (a : CollisionCoefficients n) (ξ : Velocity n) : ℂ :=
  (naturalMaxwellian η ξ : ℂ) * (ξ 0 : ℂ) ^ r * (Complex.normSq (collisionPolynomial a ξ) : ℂ)

theorem velocityMoment_pairing_pointwise {n : ℕ} (η : NaturalState n) (r : ℕ)
    (a : CollisionCoefficients n) (ξ : Velocity n) :
    (∑ i, conj (a i) * velocityMomentIntegrand η r a i ξ) = velocityMomentQuadratic η r a ξ := by
  have he : ∑ i, conj (a i) * (collisionWeight i ξ : ℂ) = conj (collisionPolynomial a ξ) := by
    simp only [collisionPolynomial, map_sum, map_mul, Complex.conj_ofReal]
  unfold velocityMomentIntegrand velocityMomentQuadratic
  calc
    _ = (naturalMaxwellian η ξ : ℂ) * (ξ 0 : ℂ) ^ r *
        ((∑ i, conj (a i) * (collisionWeight i ξ : ℂ)) * collisionPolynomial a ξ) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [he, mul_comm (conj (collisionPolynomial a ξ)), Complex.mul_conj]

theorem velocityMomentQuadratic_integrable {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (r : ℕ) (a : CollisionCoefficients n) :
    Integrable (velocityMomentQuadratic η r a) (velocityMeasure n) := by
  have hh := integrable_finsetSum Finset.univ (fun i _ => (velocityMoment_integrable hc r a i).const_mul (conj (a i)))
  simpa only [velocityMoment_pairing_pointwise] using hh

theorem velocityMoment_pairing_integral {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (r : ℕ) (a : CollisionCoefficients n) :
    (∑ i, conj (a i) * velocityMomentSymbol η r a i) =
      ∫ ξ, velocityMomentQuadratic η r a ξ ∂velocityMeasure n := by
  simp only [velocityMomentSymbol, ← integral_const_mul]
  rw [← integral_finsetSum Finset.univ (fun i _ => (velocityMoment_integrable hc r a i).const_mul (conj (a i)))]
  exact integral_congr_ae (Eventually.of_forall (velocityMoment_pairing_pointwise η r a))

theorem velocityMomentQuadratic_re {n : ℕ} (η : NaturalState n) (r : ℕ)
    (a : CollisionCoefficients n) (ξ : Velocity n) :
    (velocityMomentQuadratic η r a ξ).re =
      naturalMaxwellian η ξ * (ξ 0) ^ r * Complex.normSq (collisionPolynomial a ξ) := by
  simp only [velocityMomentQuadratic, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Positivity excludes kernels even when the weight vanishes on the
normal-velocity hyperplane, which has Lebesgue measure zero. -/
theorem velocityEvenMoment_quadratic_eq_zero {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (r : ℕ) {a : CollisionCoefficients n}
    (ha : collisionPair a (velocityMomentSymbol η (2 * r) a) = 0) : a = 0 := by
  have hI : (∫ ξ, velocityMomentQuadratic η (2 * r) a ξ ∂velocityMeasure n) = 0 := by
    rw [← velocityMoment_pairing_integral hc]
    exact ha
  have hIr : (∫ ξ, (velocityMomentQuadratic η (2 * r) a ξ).re ∂velocityMeasure n) = 0 := by
    change (∫ ξ, RCLike.re (velocityMomentQuadratic η (2 * r) a ξ) ∂velocityMeasure n) = 0
    rw [integral_re (velocityMomentQuadratic_integrable hc (2 * r) a), hI]
    rfl
  have hnonneg (ξ : Velocity n) : 0 ≤ (velocityMomentQuadratic η (2 * r) a ξ).re := by
    rw [velocityMomentQuadratic_re, pow_mul]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (sq_nonneg _) r))
      (Complex.normSq_nonneg _)
  have hzero := (integral_eq_zero_iff_of_nonneg hnonneg
    ((velocityMomentQuadratic_integrable hc (2 * r) a).re)).mp hIr
  apply collisionPolynomial_injective_ae
  filter_upwards [hzero, Measure.ae_eval_ne (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0 0] with ξ hξ hv
  rw [velocityMomentQuadratic_re, pow_mul] at hξ
  have hp : 0 < naturalMaxwellian η ξ * ((ξ 0) ^ 2) ^ r :=
    mul_pos (Real.exp_pos _) (pow_pos (sq_pos_of_ne_zero hv) r)
  exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hξ).resolve_left hp.ne')

theorem velocityEvenMoment_kernel_eq_zero {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (r : ℕ) {a : CollisionCoefficients n} (ha : velocityMomentSymbol η (2 * r) a = 0) : a = 0 := by
  apply velocityEvenMoment_quadratic_eq_zero hc r
  rw [ha]
  simp [collisionPair]

theorem velocityEvenMomentL_bijective {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (r : ℕ) :
    Function.Bijective (velocityMomentSymbolL η hc (2 * r)) := by
  have hinj : Function.Injective (velocityMomentSymbolL η hc (2 * r)) :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (fun a ha => velocityEvenMoment_kernel_eq_zero hc r ha))
  exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

def velocityEvenMomentEquiv {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (r : ℕ) :
    CollisionCoefficients n ≃L[ℂ] CollisionCoefficients n :=
  (LinearEquiv.ofBijective (velocityMomentSymbolL η hc (2 * r))
    (velocityEvenMomentL_bijective η hc r)).toContinuousLinearEquiv

theorem velocityEvenMomentEquiv_apply {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (r : ℕ) (a : CollisionCoefficients n) :
    velocityEvenMomentEquiv η hc r a = velocityMomentSymbol η (2 * r) a := rfl

/-- Normalize amplitudes by their actual collision-invariant moments.
The Gram inverse is constructed above; its existence is not a hypothesis. -/
def momentCoordinateSymbol {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (k : ℝ) (a : CollisionCoefficients n) : CollisionCoefficients n :=
  kineticSymbol η k ((velocityEvenMomentEquiv η hc 0).symm a)

def momentCoordinateSymbolEquiv {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (k : ℝ) (hk : k ≠ 0) : CollisionCoefficients n ≃L[ℂ] CollisionCoefficients n :=
  (velocityEvenMomentEquiv η hc 0).symm.trans (kineticSymbolEquiv η hc k hk)

theorem momentCoordinateSymbolEquiv_apply {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (k : ℝ) (hk : k ≠ 0) (a : CollisionCoefficients n) :
    momentCoordinateSymbolEquiv η hc k hk a = momentCoordinateSymbol η hc k a := rfl

end BGK

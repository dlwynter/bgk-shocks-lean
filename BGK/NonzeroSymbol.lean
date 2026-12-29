module

public import BGK.CollisionPolynomial
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Nonzero-frequency invertibility of the actual kinetic moment symbol

The finite-dimensional symbol is defined by the Gaussian velocity integrals.
Its injectivity follows from the nonnegative real part of the relaxation
resolvent. No spectral nonsingularity is supplied as a hypothesis.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology ComplexConjugate

def characteristicResolvent (t : ℝ) : ℂ := (1 + Complex.I * (t : ℂ))⁻¹

theorem characteristicDenominator_ne (t : ℝ) : 1 + Complex.I * (t : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

theorem continuous_characteristicResolvent : Continuous characteristicResolvent :=
  (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).inv₀ characteristicDenominator_ne

theorem characteristicResolvent_norm_le (t : ℝ) : ‖characteristicResolvent t‖ ≤ 1 := by
  have h : 1 ≤ ‖1 + Complex.I * (t : ℂ)‖ := by
    simpa using Complex.abs_re_le_norm (1 + Complex.I * (t : ℂ))
  rw [characteristicResolvent, norm_inv]
  exact inv_le_one_of_one_le₀ h

theorem characteristicResolvent_relaxation (t : ℝ) :
    Complex.I * (t : ℂ) * characteristicResolvent t = 1 - characteristicResolvent t := by
  have h := mul_inv_cancel₀ (characteristicDenominator_ne t)
  unfold characteristicResolvent
  linear_combination h

theorem characteristicResolvent_loss_re (t : ℝ) :
    (1 - characteristicResolvent t).re = t ^ 2 / (1 + t ^ 2) := by
  have hd : 1 + t ^ 2 ≠ 0 := by positivity
  simp only [characteristicResolvent, Complex.sub_re, Complex.one_re, Complex.inv_re,
    Complex.add_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero, Complex.normSq_apply,
    Complex.add_im, Complex.mul_im, Complex.one_im, zero_add]
  field_simp
  ring

theorem characteristicResolvent_loss_re_nonneg (t : ℝ) : 0 ≤ (1 - characteristicResolvent t).re := by
  rw [characteristicResolvent_loss_re]
  positivity

theorem characteristicResolvent_loss_re_pos {t : ℝ} (ht : t ≠ 0) :
    0 < (1 - characteristicResolvent t).re := by
  rw [characteristicResolvent_loss_re]
  exact div_pos (sq_pos_of_ne_zero ht) (by positivity)

theorem characteristicResolvent_loss_norm_le (t : ℝ) : ‖1 - characteristicResolvent t‖ ≤ 2 := by
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖characteristicResolvent t‖ := norm_sub_le _ _
    _ ≤ 2 := by rw [norm_one]; linarith [characteristicResolvent_norm_le t]

def relaxationSymbolIntegrand {n : ℕ} (η : NaturalState n) (k : ℝ)
    (a : CollisionCoefficients n) (i : CollisionIndex n) (ξ : Velocity n) : ℂ :=
  (naturalMaxwellian η ξ : ℂ) * ((collisionWeight i ξ : ℂ) *
    (1 - characteristicResolvent (k * ξ 0)) * collisionPolynomial a ξ)

theorem relaxationSymbol_integrable {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (k : ℝ) (a : CollisionCoefficients n) (i : CollisionIndex n) :
    Integrable (relaxationSymbolIntegrand η k a i) (velocityMeasure n) := by
  apply naturalMaxwellian_mul_integrable hc
    (((Complex.continuous_ofReal.comp (continuous_collisionWeight i)).mul
      (continuous_const.sub (continuous_characteristicResolvent.comp (continuous_const.mul (continuous_apply 0))))).mul
      (continuous_collisionPolynomial a)) 2
  intro ξ
  change ‖(collisionWeight i ξ : ℂ) * (1 - characteristicResolvent (k * ξ 0)) * collisionPolynomial a ξ‖ ≤ _
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hS := squaredSpeed_nonneg ξ
  calc
    _ ≤ ((1 + squaredSpeed ξ) * 2) * (collisionCoefficientBound a * (1 + squaredSpeed ξ)) :=
      mul_le_mul (mul_le_mul (abs_momentWeight_le_one_add_squaredSpeed (collisionMomentIndex i) ξ)
        (characteristicResolvent_loss_norm_le _) (norm_nonneg _) (by positivity))
        (norm_collisionPolynomial_le a ξ) (norm_nonneg _) (by positivity)
    _ = (2 * collisionCoefficientBound a) * (1 + squaredSpeed ξ) ^ 2 := by ring

def relaxationSymbol {n : ℕ} (η : NaturalState n) (k : ℝ) (a : CollisionCoefficients n) : CollisionCoefficients n :=
  fun i => ∫ ξ, relaxationSymbolIntegrand η k a i ξ ∂velocityMeasure n

def relaxationSymbolL {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (k : ℝ) :
    CollisionCoefficients n →ₗ[ℂ] CollisionCoefficients n where
  toFun := relaxationSymbol η k
  map_add' a b := by
    funext i
    unfold relaxationSymbol
    have he : relaxationSymbolIntegrand η k (a + b) i =
        relaxationSymbolIntegrand η k a i + relaxationSymbolIntegrand η k b i := by
      funext ξ
      simp only [relaxationSymbolIntegrand, collisionPolynomial_add, mul_add, Pi.add_apply]
    rw [he]
    simp only [Pi.add_apply]
    rw [integral_add (relaxationSymbol_integrable hc k a i) (relaxationSymbol_integrable hc k b i)]
  map_smul' c a := by
    funext i
    unfold relaxationSymbol
    have he : relaxationSymbolIntegrand η k (c • a) i = fun ξ => c * relaxationSymbolIntegrand η k a i ξ := by
      funext ξ
      rw [relaxationSymbolIntegrand, collisionPolynomial_smul]
      unfold relaxationSymbolIntegrand
      ring
    rw [he, integral_const_mul]
    rfl

def relaxationQuadraticIntegrand {n : ℕ} (η : NaturalState n) (k : ℝ)
    (a : CollisionCoefficients n) (ξ : Velocity n) : ℂ :=
  (naturalMaxwellian η ξ : ℂ) * (1 - characteristicResolvent (k * ξ 0)) *
    (Complex.normSq (collisionPolynomial a ξ) : ℂ)

theorem relaxation_pairing_pointwise {n : ℕ} (η : NaturalState n) (k : ℝ)
    (a : CollisionCoefficients n) (ξ : Velocity n) :
    (∑ i, conj (a i) * relaxationSymbolIntegrand η k a i ξ) = relaxationQuadraticIntegrand η k a ξ := by
  have he : ∑ i, conj (a i) * (collisionWeight i ξ : ℂ) = conj (collisionPolynomial a ξ) := by
    simp only [collisionPolynomial, map_sum, map_mul, Complex.conj_ofReal]
  unfold relaxationSymbolIntegrand relaxationQuadraticIntegrand
  calc
    _ = (naturalMaxwellian η ξ : ℂ) * (1 - characteristicResolvent (k * ξ 0)) *
        ((∑ i, conj (a i) * (collisionWeight i ξ : ℂ)) * collisionPolynomial a ξ) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [he, mul_comm (conj (collisionPolynomial a ξ)), Complex.mul_conj]

theorem relaxationQuadratic_integrable {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (k : ℝ) (a : CollisionCoefficients n) :
    Integrable (relaxationQuadraticIntegrand η k a) (velocityMeasure n) := by
  have hh := integrable_finsetSum Finset.univ (fun i _ => (relaxationSymbol_integrable hc k a i).const_mul (conj (a i)))
  simpa only [relaxation_pairing_pointwise] using hh

theorem relaxation_pairing_integral {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (k : ℝ) (a : CollisionCoefficients n) :
    (∑ i, conj (a i) * relaxationSymbol η k a i) =
      ∫ ξ, relaxationQuadraticIntegrand η k a ξ ∂velocityMeasure n := by
  simp only [relaxationSymbol, ← integral_const_mul]
  rw [← integral_finsetSum Finset.univ (fun i _ => (relaxationSymbol_integrable hc k a i).const_mul (conj (a i)))]
  exact integral_congr_ae (Eventually.of_forall (relaxation_pairing_pointwise η k a))

theorem relaxationQuadratic_re {n : ℕ} (η : NaturalState n) (k : ℝ)
    (a : CollisionCoefficients n) (ξ : Velocity n) :
    (relaxationQuadraticIntegrand η k a ξ).re = naturalMaxwellian η ξ *
      (1 - characteristicResolvent (k * ξ 0)).re * Complex.normSq (collisionPolynomial a ξ) := by
  simp only [relaxationQuadraticIntegrand, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]

theorem relaxationSymbol_kernel_eq_zero {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    {k : ℝ} (hk : k ≠ 0) {a : CollisionCoefficients n} (ha : relaxationSymbol η k a = 0) : a = 0 := by
  have hI : (∫ ξ, relaxationQuadraticIntegrand η k a ξ ∂velocityMeasure n) = 0 := by
    rw [← relaxation_pairing_integral hc, ha]
    simp
  have hIr : (∫ ξ, (relaxationQuadraticIntegrand η k a ξ).re ∂velocityMeasure n) = 0 := by
    change (∫ ξ, RCLike.re (relaxationQuadraticIntegrand η k a ξ) ∂velocityMeasure n) = 0
    rw [integral_re (relaxationQuadratic_integrable hc k a), hI]
    rfl
  have hnonneg (ξ : Velocity n) : 0 ≤ (relaxationQuadraticIntegrand η k a ξ).re := by
    rw [relaxationQuadratic_re]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (characteristicResolvent_loss_re_nonneg _))
      (Complex.normSq_nonneg _)
  have hzero : ∀ᵐ ξ ∂velocityMeasure n, (relaxationQuadraticIntegrand η k a ξ).re = 0 :=
    (integral_eq_zero_iff_of_nonneg hnonneg ((relaxationQuadratic_integrable hc k a).re)).mp hIr
  apply collisionPolynomial_injective_ae
  filter_upwards [hzero, Measure.ae_eval_ne (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0 0] with ξ hξ hv
  rw [relaxationQuadratic_re] at hξ
  have hp : 0 < naturalMaxwellian η ξ * (1 - characteristicResolvent (k * ξ 0)).re :=
    mul_pos (Real.exp_pos _) (characteristicResolvent_loss_re_pos (mul_ne_zero hk hv))
  exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hξ).resolve_left hp.ne')

theorem relaxationSymbolL_bijective {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    {k : ℝ} (hk : k ≠ 0) : Function.Bijective (relaxationSymbolL η hc k) := by
  have hinj : Function.Injective (relaxationSymbolL η hc k) :=
    (LinearMap.ker_eq_bot).mp ((LinearMap.ker_eq_bot').mpr (fun a ha => relaxationSymbol_kernel_eq_zero hc hk ha))
  exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

/-- Actual inverse of the finite-dimensional relaxation symbol at any
nonzero real frequency. This is not yet a convolution inverse. -/
def relaxationSymbolEquiv {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (k : ℝ) (hk : k ≠ 0) : CollisionCoefficients n ≃L[ℂ] CollisionCoefficients n :=
  (LinearEquiv.ofBijective (relaxationSymbolL η hc k) (relaxationSymbolL_bijective η hc hk)).toContinuousLinearEquiv

end BGK

module

public import BGK.NonzeroSymbol

/-! # The preconditioned BGK moment symbol and its actual inverse -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology ComplexConjugate

def kineticSymbolMultiplier (k v : ℝ) : ℂ :=
  (1 + (v : ℂ)) * characteristicResolvent (k * v) - 1

theorem kineticSymbolMultiplier_bound (k : ℝ) {n : ℕ} (ξ : Velocity n) :
    ‖kineticSymbolMultiplier k (ξ 0)‖ ≤ 3 * (1 + squaredSpeed ξ) := by
  have hv := abs_coordinate_le_one_add_squaredSpeed ξ 0
  have hS := squaredSpeed_nonneg ξ
  calc
    _ ≤ ‖(1 + (ξ 0 : ℂ)) * characteristicResolvent (k * ξ 0)‖ + 1 := by
      simpa only [norm_one, kineticSymbolMultiplier] using norm_sub_le ((1 + (ξ 0 : ℂ)) * characteristicResolvent (k * ξ 0)) 1
    _ ≤ (1 + |ξ 0|) * 1 + 1 := by
      apply add_le_add _ le_rfl
      rw [norm_mul]
      apply mul_le_mul _ (characteristicResolvent_norm_le _) (norm_nonneg _) (by positivity)
      simpa only [norm_one, Complex.norm_real, Real.norm_eq_abs] using norm_add_le (1 : ℂ) (ξ 0 : ℂ)
    _ ≤ _ := by nlinarith

theorem continuous_kineticSymbolMultiplier (k : ℝ) : Continuous (kineticSymbolMultiplier k) :=
  ((continuous_const.add Complex.continuous_ofReal).mul
    (continuous_characteristicResolvent.comp (continuous_const.mul continuous_id))).sub continuous_const

theorem kineticSymbolMultiplier_identity (k v : ℝ) :
    (Complex.I * (k : ℂ)) * kineticSymbolMultiplier k v =
      (1 - Complex.I * (k : ℂ)) * (1 - characteristicResolvent (k * v)) := by
  have h := characteristicResolvent_relaxation (k * v)
  rw [Complex.ofReal_mul] at h
  unfold kineticSymbolMultiplier
  linear_combination h

theorem kineticSymbolPrefactor_ne (k : ℝ) : 1 - Complex.I * (k : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

def kineticSymbolIntegrand {n : ℕ} (η : NaturalState n) (k : ℝ)
    (a : CollisionCoefficients n) (i : CollisionIndex n) (ξ : Velocity n) : ℂ :=
  (naturalMaxwellian η ξ : ℂ) * ((collisionWeight i ξ : ℂ) *
    kineticSymbolMultiplier k (ξ 0) * collisionPolynomial a ξ)

theorem kineticSymbol_polynomial_bound {n : ℕ} (k : ℝ) (a : CollisionCoefficients n)
    (i : CollisionIndex n) (ξ : Velocity n) :
    ‖(collisionWeight i ξ : ℂ) * kineticSymbolMultiplier k (ξ 0) * collisionPolynomial a ξ‖ ≤
      (3 * collisionCoefficientBound a) * (1 + squaredSpeed ξ) ^ 3 := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hS := squaredSpeed_nonneg ξ
  calc
    _ ≤ ((1 + squaredSpeed ξ) * (3 * (1 + squaredSpeed ξ))) *
        (collisionCoefficientBound a * (1 + squaredSpeed ξ)) :=
      mul_le_mul (mul_le_mul (abs_momentWeight_le_one_add_squaredSpeed (collisionMomentIndex i) ξ)
        (kineticSymbolMultiplier_bound k ξ) (norm_nonneg _) (by positivity))
        (norm_collisionPolynomial_le a ξ) (norm_nonneg _) (by positivity)
    _ = (3 * collisionCoefficientBound a) * (1 + squaredSpeed ξ) ^ 3 := by ring

theorem kineticSymbol_integrable {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (k : ℝ) (a : CollisionCoefficients n) (i : CollisionIndex n) :
    Integrable (kineticSymbolIntegrand η k a i) (velocityMeasure n) := by
  exact naturalMaxwellian_mul_integrable hc
    (((Complex.continuous_ofReal.comp (continuous_collisionWeight i)).mul
      ((continuous_kineticSymbolMultiplier k).comp (continuous_apply 0))).mul
      (continuous_collisionPolynomial a)) 3 (kineticSymbol_polynomial_bound k a i)

def kineticSymbol {n : ℕ} (η : NaturalState n) (k : ℝ) (a : CollisionCoefficients n) : CollisionCoefficients n :=
  fun i => ∫ ξ, kineticSymbolIntegrand η k a i ξ ∂velocityMeasure n

def kineticSymbolL {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (k : ℝ) :
    CollisionCoefficients n →ₗ[ℂ] CollisionCoefficients n where
  toFun := kineticSymbol η k
  map_add' a b := by
    funext i
    unfold kineticSymbol kineticSymbolIntegrand
    simp only [collisionPolynomial_add, mul_add, Pi.add_apply]
    exact integral_add (kineticSymbol_integrable hc k a i) (kineticSymbol_integrable hc k b i)
  map_smul' c a := by
    funext i
    unfold kineticSymbol
    have he : kineticSymbolIntegrand η k (c • a) i = fun ξ => c * kineticSymbolIntegrand η k a i ξ := by
      funext ξ
      rw [kineticSymbolIntegrand, collisionPolynomial_smul]
      unfold kineticSymbolIntegrand
      ring
    rw [he, integral_const_mul]
    rfl

theorem kineticSymbol_relaxation_identity {n : ℕ} (η : NaturalState n) (k : ℝ)
    (a : CollisionCoefficients n) :
    (Complex.I * (k : ℂ)) • kineticSymbol η k a =
      (1 - Complex.I * (k : ℂ)) • relaxationSymbol η k a := by
  funext i
  change (Complex.I * (k : ℂ)) * (∫ ξ, kineticSymbolIntegrand η k a i ξ ∂velocityMeasure n) =
    (1 - Complex.I * (k : ℂ)) * (∫ ξ, relaxationSymbolIntegrand η k a i ξ ∂velocityMeasure n)
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun ξ => by
    unfold kineticSymbolIntegrand relaxationSymbolIntegrand
    linear_combination ((naturalMaxwellian η ξ : ℂ) * (collisionWeight i ξ : ℂ) * collisionPolynomial a ξ) *
      kineticSymbolMultiplier_identity k (ξ 0)

theorem kineticSymbol_kernel_eq_zero {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    {k : ℝ} (hk : k ≠ 0) {a : CollisionCoefficients n} (ha : kineticSymbol η k a = 0) : a = 0 := by
  have hh := kineticSymbol_relaxation_identity η k a
  rw [ha, smul_zero] at hh
  have hz : relaxationSymbol η k a = 0 :=
    (smul_eq_zero.mp hh.symm).resolve_left (kineticSymbolPrefactor_ne k)
  exact relaxationSymbol_kernel_eq_zero hc hk hz

theorem kineticSymbolL_bijective {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    {k : ℝ} (hk : k ≠ 0) : Function.Bijective (kineticSymbolL η hc k) := by
  have hinj : Function.Injective (kineticSymbolL η hc k) :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (fun a ha => kineticSymbol_kernel_eq_zero hc hk ha))
  exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

/-- The finite-dimensional kinetic symbol at every nonzero real frequency
is an actual continuous linear equivalence, in every velocity dimension. -/
def kineticSymbolEquiv {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (k : ℝ) (hk : k ≠ 0) : CollisionCoefficients n ≃L[ℂ] CollisionCoefficients n :=
  (LinearEquiv.ofBijective (kineticSymbolL η hc k) (kineticSymbolL_bijective η hc hk)).toContinuousLinearEquiv

theorem kineticSymbolEquiv_apply {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (k : ℝ) (hk : k ≠ 0) (a : CollisionCoefficients n) :
    kineticSymbolEquiv η hc k hk a = kineticSymbol η k a := rfl

theorem kineticSymbolEquiv_inverse {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (k : ℝ) (hk : k ≠ 0) (a : CollisionCoefficients n) :
    (kineticSymbolEquiv η hc k hk).symm (kineticSymbol η k a) = a :=
  (kineticSymbolEquiv η hc k hk).symm_apply_apply a

end BGK

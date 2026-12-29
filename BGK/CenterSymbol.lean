module

public import BGK.KineticSymbolLimits

/-! # Removing a zero-flux direction from the kinetic symbol

Multiplication of the Gaussian velocity integrand by `-(1+v)` gives a
regular symbol whose restriction to a zero-flux tangent is `(1-ik)/(ik)`
times the original symbol. This formula has no singular integral at zero.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set Bornology
open scoped Topology

def centerSymbolIntegrand {n : ℕ} (η : NaturalState n) (k : ℝ)
    (a : CollisionCoefficients n) (i : CollisionIndex n) (ξ : Velocity n) : ℂ :=
  -(1 + (ξ 0 : ℂ)) * kineticSymbolIntegrand η k a i ξ

theorem centerSymbol_integrand_bound {n : ℕ} (η : NaturalState n) (k : ℝ)
    (a : CollisionCoefficients n) (i : CollisionIndex n) (ξ : Velocity n) :
    ‖centerSymbolIntegrand η k a i ξ‖ ≤
      (6 * collisionCoefficientBound a) * (naturalMaxwellian η ξ * (1 + squaredSpeed ξ) ^ 4) := by
  have hS : 0 ≤ 1 + squaredSpeed ξ := by linarith [squaredSpeed_nonneg ξ]
  have hv : ‖1 + (ξ 0 : ℂ)‖ ≤ 2 * (1 + squaredSpeed ξ) := by
    calc
      _ ≤ 1 + |ξ 0| := by simpa only [norm_one, Complex.norm_real, Real.norm_eq_abs] using norm_add_le (1 : ℂ) (ξ 0 : ℂ)
      _ ≤ _ := by linarith [abs_coordinate_le_one_add_squaredSpeed ξ 0, squaredSpeed_nonneg ξ]
  rw [centerSymbolIntegrand, norm_mul, norm_neg]
  calc
    _ ≤ (2 * (1 + squaredSpeed ξ)) *
        ((3 * collisionCoefficientBound a) * (naturalMaxwellian η ξ * (1 + squaredSpeed ξ) ^ 3)) :=
      mul_le_mul hv (kineticSymbol_integrand_bound η k a i ξ) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem continuous_kineticSymbolIntegrand {n : ℕ} (η : NaturalState n) (k : ℝ)
    (a : CollisionCoefficients n) (i : CollisionIndex n) :
    Continuous (kineticSymbolIntegrand η k a i) :=
  (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_naturalPhase.comp (continuous_const.prodMk continuous_id)))).mul
    (((Complex.continuous_ofReal.comp (continuous_collisionWeight i)).mul
      ((continuous_kineticSymbolMultiplier k).comp (continuous_apply 0))).mul (continuous_collisionPolynomial a))

theorem centerSymbol_integrable {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (k : ℝ) (a : CollisionCoefficients n) (i : CollisionIndex n) :
    Integrable (centerSymbolIntegrand η k a i) (velocityMeasure n) := by
  apply ((naturalMaxwellian_polynomial_integrable hc 4).const_mul (6 * collisionCoefficientBound a)).mono'
    (((continuous_const.add (Complex.continuous_ofReal.comp (continuous_apply 0))).neg.mul
      (continuous_kineticSymbolIntegrand η k a i)).aestronglyMeasurable)
  exact Eventually.of_forall (centerSymbol_integrand_bound η k a i)

def centerSymbol {n : ℕ} (η : NaturalState n) (k : ℝ) (a : CollisionCoefficients n) : CollisionCoefficients n :=
  fun i => ∫ ξ, centerSymbolIntegrand η k a i ξ ∂velocityMeasure n

def centerSymbolL {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (k : ℝ) :
    CollisionCoefficients n →ₗ[ℂ] CollisionCoefficients n where
  toFun := centerSymbol η k
  map_add' a b := by
    funext i
    unfold centerSymbol centerSymbolIntegrand kineticSymbolIntegrand
    simp only [collisionPolynomial_add, mul_add, Pi.add_apply]
    exact integral_add (centerSymbol_integrable hc k a i) (centerSymbol_integrable hc k b i)
  map_smul' c a := by
    funext i
    unfold centerSymbol
    have he : centerSymbolIntegrand η k (c • a) i = fun ξ => c * centerSymbolIntegrand η k a i ξ := by
      funext ξ
      unfold centerSymbolIntegrand kineticSymbolIntegrand
      rw [collisionPolynomial_smul]
      ring
    rw [he, integral_const_mul]
    rfl

theorem kineticSymbolMultiplier_center_identity (k v : ℝ) :
    (Complex.I * (k : ℂ)) * (-(1 + (v : ℂ)) * kineticSymbolMultiplier k v) =
      (1 - Complex.I * (k : ℂ)) * (kineticSymbolMultiplier k v - (v : ℂ)) := by
  have h := characteristicResolvent_relaxation (k * v)
  rw [Complex.ofReal_mul] at h
  unfold kineticSymbolMultiplier
  linear_combination -(1 + (v : ℂ)) * h

theorem centerSymbol_identity {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (k : ℝ) (a : CollisionCoefficients n) :
    (Complex.I * (k : ℂ)) • centerSymbol η k a =
      (1 - Complex.I * (k : ℂ)) • (kineticSymbol η k a - velocityMomentSymbol η 1 a) := by
  funext i
  change (Complex.I * (k : ℂ)) * (∫ ξ, centerSymbolIntegrand η k a i ξ ∂velocityMeasure n) =
    (1 - Complex.I * (k : ℂ)) *
      ((∫ ξ, kineticSymbolIntegrand η k a i ξ ∂velocityMeasure n) -
        ∫ ξ, velocityMomentIntegrand η 1 a i ξ ∂velocityMeasure n)
  rw [mul_sub, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((kineticSymbol_integrable hc k a i).const_mul _)
      ((velocityMoment_integrable hc 1 a i).const_mul _)]
  apply integral_congr_ae
  exact Eventually.of_forall fun ξ => by
    dsimp only
    unfold centerSymbolIntegrand kineticSymbolIntegrand velocityMomentIntegrand
    simp only [pow_one]
    linear_combination ((naturalMaxwellian η ξ : ℂ) * (collisionWeight i ξ : ℂ) * collisionPolynomial a ξ) *
      kineticSymbolMultiplier_center_identity k (ξ 0)

theorem centerSymbol_zero {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) :
    centerSymbol η 0 a = -(velocityMomentSymbol η 1 a + velocityMomentSymbol η 2 a) := by
  funext i
  change (∫ ξ, centerSymbolIntegrand η 0 a i ξ ∂velocityMeasure n) =
    -((∫ ξ, velocityMomentIntegrand η 1 a i ξ ∂velocityMeasure n) +
      ∫ ξ, velocityMomentIntegrand η 2 a i ξ ∂velocityMeasure n)
  rw [← integral_add (velocityMoment_integrable hc 1 a i) (velocityMoment_integrable hc 2 a i), ← integral_neg]
  apply integral_congr_ae
  exact Eventually.of_forall fun ξ => by
    dsimp only
    simp only [centerSymbolIntegrand, kineticSymbolIntegrand, velocityMomentIntegrand,
      kineticSymbolMultiplier, characteristicResolvent, zero_mul, Complex.ofReal_zero, mul_zero,
      add_zero, inv_one, mul_one, add_sub_cancel_left, pow_one]
    ring

theorem continuous_centerSymbol {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) : Continuous (fun k => centerSymbol η k a) := by
  apply continuous_pi
  intro i
  apply continuous_of_dominated
    (fun k => (centerSymbol_integrable hc k a i).aestronglyMeasurable)
    (fun k => Eventually.of_forall (centerSymbol_integrand_bound η k a i))
    ((naturalMaxwellian_polynomial_integrable hc 4).const_mul (6 * collisionCoefficientBound a))
  exact Eventually.of_forall fun ξ => continuous_const.mul
    (continuous_const.mul ((continuous_const.mul
      (continuous_kineticSymbolMultiplier_frequency (ξ 0))).mul continuous_const))

theorem centerSymbol_tendsto_infinity {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) :
    Tendsto (fun k => centerSymbol η k a) (cobounded ℝ)
      (𝓝 (velocityMomentSymbol η 0 a + velocityMomentSymbol η 1 a)) := by
  let : (cobounded ℝ).IsCountablyGenerated := by rw [← comap_norm_atTop]; infer_instance
  apply tendsto_pi_nhds.mpr
  intro i
  have hh : Tendsto (fun k => ∫ ξ, centerSymbolIntegrand η k a i ξ ∂velocityMeasure n)
      (cobounded ℝ) (𝓝 (∫ ξ, velocityMomentIntegrand η 0 a i ξ + velocityMomentIntegrand η 1 a i ξ ∂velocityMeasure n)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun ξ => (6 * collisionCoefficientBound a) * (naturalMaxwellian η ξ * (1 + squaredSpeed ξ) ^ 4))
      (Eventually.of_forall fun k => (centerSymbol_integrable hc k a i).aestronglyMeasurable)
      (Eventually.of_forall fun k => Eventually.of_forall (centerSymbol_integrand_bound η k a i))
      ((naturalMaxwellian_polynomial_integrable hc 4).const_mul (6 * collisionCoefficientBound a))
    filter_upwards [Measure.ae_eval_ne (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0 0] with ξ hv
    have ht := ((((kineticSymbolMultiplier_tendsto hv).const_mul (collisionWeight i ξ : ℂ)).mul_const
      (collisionPolynomial a ξ)).const_mul (naturalMaxwellian η ξ : ℂ)).const_mul (-(1 + (ξ 0 : ℂ)))
    convert ht using 1
    · rfl
    · congr 1
      unfold velocityMomentIntegrand
      simp only [pow_zero, pow_one]
      ring
  simpa only [integral_add (velocityMoment_integrable hc 0 a i) (velocityMoment_integrable hc 1 a i),
    velocityMomentSymbol, centerSymbol, Pi.add_apply] using hh

end BGK

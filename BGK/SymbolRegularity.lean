module

public import BGK.SonicSymbolInverse
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! # Frequency derivatives of the actual Gaussian resolvent moments

Every derivative order has an explicit Gaussian-integrable majorant. These
estimates justify differentiation of the actual symbol integrals; no symbol
regularity is supplied as a hypothesis.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology ContDiff

def resolventJet (q : ℕ) (k v : ℝ) : ℂ :=
  (q.factorial : ℂ) * (-Complex.I * (v : ℂ)) ^ q * characteristicResolvent (k * v) ^ (q + 1)

theorem resolventJet_zero (k v : ℝ) : resolventJet 0 k v = characteristicResolvent (k * v) := by
  simp [resolventJet]

theorem hasDerivAt_characteristicResolvent (k v : ℝ) :
    HasDerivAt (fun t : ℝ => characteristicResolvent (t * v))
      ((-Complex.I * (v : ℂ)) * characteristicResolvent (k * v) ^ 2) k := by
  have hn : 1 + Complex.I * (k : ℂ) * (v : ℂ) ≠ 0 := by
    simpa only [Complex.ofReal_mul, mul_assoc] using characteristicDenominator_ne (k * v)
  have hh := ((((hasDerivAt_id (k : ℂ)).const_mul Complex.I).mul_const (v : ℂ)).const_add 1).inv hn
  convert hh.comp_ofReal using 1
  · funext t
    simp only [characteristicResolvent, Complex.ofReal_mul, mul_assoc, id_eq, Pi.inv_apply]
  · simp only [characteristicResolvent, Complex.ofReal_mul, mul_one, div_eq_mul_inv, inv_pow, id_eq]
    ring

theorem hasDerivAt_resolventJet (q : ℕ) (k v : ℝ) :
    HasDerivAt (fun t => resolventJet q t v) (resolventJet (q + 1) k v) k := by
  have hh := ((hasDerivAt_characteristicResolvent k v).pow (q + 1)).const_mul
    ((q.factorial : ℂ) * (-Complex.I * (v : ℂ)) ^ q)
  convert hh using 1
  · rfl
  · simp only [resolventJet, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel, pow_succ]
    ring

theorem resolventJet_norm_le (q : ℕ) (k v : ℝ) :
    ‖resolventJet q k v‖ ≤ (q.factorial : ℝ) * |v| ^ q := by
  have hpow : ‖characteristicResolvent (k * v)‖ ^ (q + 1) ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (characteristicResolvent_norm_le _)
  simpa only [resolventJet, norm_mul, norm_pow, norm_natCast, norm_neg, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs, mul_one] using
    mul_le_mul_of_nonneg_left hpow (show 0 ≤ (q.factorial : ℝ) * |v| ^ q by positivity)

theorem continuous_resolventJet (q : ℕ) (k : ℝ) : Continuous (resolventJet q k) :=
  (continuous_const.mul ((continuous_const.mul Complex.continuous_ofReal).pow q)).mul
    ((continuous_characteristicResolvent.comp (continuous_const.mul continuous_id)).pow (q + 1))

theorem continuous_resolventJet_frequency (q : ℕ) (v : ℝ) : Continuous (fun k => resolventJet q k v) :=
  continuous_const.mul ((continuous_characteristicResolvent.comp (continuous_id.mul continuous_const)).pow (q + 1))

theorem characteristicResolvent_weighted_norm_le (t : ℝ) : |t| * ‖characteristicResolvent t‖ ≤ 1 := by
  have hnorm : 0 < ‖1 + Complex.I * (t : ℂ)‖ := norm_pos_iff.mpr (characteristicDenominator_ne t)
  have hb : |t| ≤ ‖1 + Complex.I * (t : ℂ)‖ := by
    simpa using Complex.abs_im_le_norm (1 + Complex.I * (t : ℂ))
  rw [characteristicResolvent, norm_inv]
  exact (mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr hnorm.le)).trans_eq (mul_inv_cancel₀ hnorm.ne')

theorem resolventJet_frequency_weighted_bound (q : ℕ) (k v : ℝ) :
    |k| ^ q * ‖resolventJet q k v‖ ≤ (q.factorial : ℝ) := by
  have ht := characteristicResolvent_weighted_norm_le (k * v)
  rw [abs_mul] at ht
  have hp : (|k| * |v| * ‖characteristicResolvent (k * v)‖) ^ q ≤ 1 :=
    pow_le_one₀ (by positivity) ht
  have hR := characteristicResolvent_norm_le (k * v)
  calc
    _ = (q.factorial : ℝ) *
        ((|k| * |v| * ‖characteristicResolvent (k * v)‖) ^ q * ‖characteristicResolvent (k * v)‖) := by
      simp only [resolventJet, norm_mul, norm_pow, norm_natCast, norm_neg, Complex.norm_I,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, pow_succ]
      ring
    _ ≤ (q.factorial : ℝ) * (1 * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hp hR (norm_nonneg _) zero_le_one) (by positivity)
    _ = _ := by ring

theorem resolventJet_frequency_bound (q : ℕ) {k : ℝ} (hk : k ≠ 0) (v : ℝ) :
    ‖resolventJet q k v‖ ≤ (q.factorial : ℝ) / |k| ^ q := by
  exact (le_div_iff₀ (pow_pos (abs_pos.mpr hk) q)).mpr
    (by simpa only [mul_comm] using resolventJet_frequency_weighted_bound q k v)

def resolvedMomentIntegrand {n : ℕ} (η : NaturalState n) (r q : ℕ) (k : ℝ)
    (a : CollisionCoefficients n) (i : CollisionIndex n) (ξ : Velocity n) : ℂ :=
  velocityMomentIntegrand η r a i ξ * resolventJet q k (ξ 0)

theorem resolvedMoment_polynomial_bound {n : ℕ} (r q : ℕ) (k : ℝ)
    (a : CollisionCoefficients n) (i : CollisionIndex n) (ξ : Velocity n) :
    ‖((collisionWeight i ξ : ℂ) * (ξ 0 : ℂ) ^ r * collisionPolynomial a ξ) * resolventJet q k (ξ 0)‖ ≤
      ((q.factorial : ℝ) * collisionCoefficientBound a) * (1 + squaredSpeed ξ) ^ (r + q + 2) := by
  have hS : 0 ≤ 1 + squaredSpeed ξ := by linarith [squaredSpeed_nonneg ξ]
  rw [norm_mul]
  calc
    _ ≤ (collisionCoefficientBound a * (1 + squaredSpeed ξ) ^ (r + 2)) *
        ((q.factorial : ℝ) * |ξ 0| ^ q) :=
      mul_le_mul (velocityMoment_polynomial_bound r a i ξ) (resolventJet_norm_le q k (ξ 0))
        (norm_nonneg _) (mul_nonneg (collisionCoefficientBound_nonneg _) (pow_nonneg hS _))
    _ ≤ (collisionCoefficientBound a * (1 + squaredSpeed ξ) ^ (r + 2)) *
        ((q.factorial : ℝ) * (1 + squaredSpeed ξ) ^ q) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (collisionCoefficientBound_nonneg _) (pow_nonneg hS _))
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (abs_coordinate_le_one_add_squaredSpeed ξ 0) q) (by positivity)
    _ = _ := by rw [show r + q + 2 = (r + 2) + q by omega, pow_add]; ring

theorem resolvedMoment_integrable {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (r q : ℕ) (k : ℝ) (a : CollisionCoefficients n) (i : CollisionIndex n) :
    Integrable (resolvedMomentIntegrand η r q k a i) (velocityMeasure n) := by
  have hh := naturalMaxwellian_mul_integrable hc
    ((((Complex.continuous_ofReal.comp (continuous_collisionWeight i)).mul
      ((Complex.continuous_ofReal.comp (continuous_apply 0)).pow r)).mul
        (continuous_collisionPolynomial a)).mul ((continuous_resolventJet q k).comp (continuous_apply 0)))
    (r + q + 2) (resolvedMoment_polynomial_bound r q k a i)
  change Integrable (fun ξ => resolvedMomentIntegrand η r q k a i ξ) _
  simpa only [resolvedMomentIntegrand, velocityMomentIntegrand, Function.comp_def, Pi.mul_apply,
    Pi.pow_apply, mul_assoc] using hh

theorem resolvedMoment_integrand_bound {n : ℕ} (η : NaturalState n) (r q : ℕ) (k : ℝ)
    (a : CollisionCoefficients n) (i : CollisionIndex n) (ξ : Velocity n) :
    ‖resolvedMomentIntegrand η r q k a i ξ‖ ≤
      ((q.factorial : ℝ) * collisionCoefficientBound a) *
        (naturalMaxwellian η ξ * (1 + squaredSpeed ξ) ^ (r + q + 2)) := by
  unfold resolvedMomentIntegrand velocityMomentIntegrand
  rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (show 0 < naturalMaxwellian η ξ from Real.exp_pos _)]
  convert mul_le_mul_of_nonneg_left (resolvedMoment_polynomial_bound r q k a i ξ)
    (show 0 ≤ naturalMaxwellian η ξ from (Real.exp_pos _).le) using 1
  ring

def resolvedMomentSymbol {n : ℕ} (η : NaturalState n) (r q : ℕ) (k : ℝ)
    (a : CollisionCoefficients n) : CollisionCoefficients n :=
  fun i => ∫ ξ, resolvedMomentIntegrand η r q k a i ξ ∂velocityMeasure n

theorem hasDerivAt_resolvedMomentSymbol {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (r q : ℕ) (k : ℝ) (a : CollisionCoefficients n) (i : CollisionIndex n) :
    HasDerivAt (fun t => resolvedMomentSymbol η r q t a i)
      (resolvedMomentSymbol η r (q + 1) k a i) k := by
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := univ) (μ := velocityMeasure n)
    (F := fun t ξ => resolvedMomentIntegrand η r q t a i ξ)
    (F' := fun t ξ => resolvedMomentIntegrand η r (q + 1) t a i ξ)
    (bound := fun ξ => (((q + 1).factorial : ℝ) * collisionCoefficientBound a) *
      (naturalMaxwellian η ξ * (1 + squaredSpeed ξ) ^ (r + (q + 1) + 2))) Filter.univ_mem
    (Eventually.of_forall fun t => (resolvedMoment_integrable hc r q t a i).aestronglyMeasurable)
    (resolvedMoment_integrable hc r q k a i)
    (resolvedMoment_integrable hc r (q + 1) k a i).aestronglyMeasurable
    (Eventually.of_forall fun ξ t _ => resolvedMoment_integrand_bound η r (q + 1) t a i ξ)
    ((naturalMaxwellian_polynomial_integrable hc (r + (q + 1) + 2)).const_mul _)
    (Eventually.of_forall fun ξ t _ => (hasDerivAt_resolventJet q t (ξ 0)).const_mul
      (velocityMomentIntegrand η r a i ξ))).2

theorem resolvedMomentSymbol_frequency_bound {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (r q : ℕ) {k : ℝ} (hk : k ≠ 0) (a : CollisionCoefficients n) (i : CollisionIndex n) :
    ‖resolvedMomentSymbol η r q k a i‖ ≤
      ((q.factorial : ℝ) / |k| ^ q) *
        ∫ ξ, ‖velocityMomentIntegrand η r a i ξ‖ ∂velocityMeasure n := by
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le
    ((velocityMoment_integrable hc r a i).norm.const_mul _)
  exact Eventually.of_forall fun ξ => by
    rw [resolvedMomentIntegrand, norm_mul]
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left (resolventJet_frequency_bound q hk (ξ 0))
        (norm_nonneg (velocityMomentIntegrand η r a i ξ))

theorem iteratedDeriv_resolvedMomentSymbol {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (r q m : ℕ) (a : CollisionCoefficients n) (i : CollisionIndex n) :
    iteratedDeriv m (fun k => resolvedMomentSymbol η r q k a i) =
      fun k => resolvedMomentSymbol η r (q + m) k a i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext k
    convert (hasDerivAt_resolvedMomentSymbol hc r (q + m) k a i).deriv using 1

theorem continuous_resolvedMomentSymbol {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (r q : ℕ) (a : CollisionCoefficients n) (i : CollisionIndex n) :
    Continuous (fun k => resolvedMomentSymbol η r q k a i) :=
  continuous_iff_continuousAt.mpr fun k => (hasDerivAt_resolvedMomentSymbol hc r q k a i).continuousAt

theorem contDiff_resolvedMomentSymbol {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (r q : ℕ) (a : CollisionCoefficients n) (i : CollisionIndex n) :
    ContDiff ℝ ∞ (fun k => resolvedMomentSymbol η r q k a i) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro m _
  rw [iteratedDeriv_resolvedMomentSymbol hc]
  exact fun k => (hasDerivAt_resolvedMomentSymbol hc r (q + m) k a i).differentiableAt

end BGK

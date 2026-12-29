module

public import BGK.SymbolRegularity
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Integrable grazing singularities and quantitative frequency decay -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology

theorem abs_rpow_gaussian_integrable {κ s : ℝ} (hκ : 0 < κ) (hs : -1 < s) :
    Integrable (fun x : ℝ => |x| ^ s * Real.exp (-κ * x ^ 2)) := by
  have hp : IntegrableOn (fun x : ℝ => |x| ^ s * Real.exp (-κ * x ^ 2)) (Ioi 0) := by
    apply (integrableOn_rpow_mul_exp_neg_mul_sq hκ hs).congr_fun _ measurableSet_Ioi
    intro x hx
    dsimp only
    rw [abs_of_pos hx]
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hp⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa only [Function.comp_def, abs_neg, neg_sq, neg_preimage, neg_Iio, neg_zero] using hp

theorem grazing_gaussian_integrable {n : ℕ} {κ s : ℝ} (hκ : 0 < κ) (hs : -1 < s) :
    Integrable (fun ξ : Velocity n => |ξ 0| ^ s * Real.exp (-κ * squaredSpeed ξ)) (velocityMeasure n) := by
  let f := fun (i : Fin (n + 1)) (x : ℝ) => (if i = 0 then |x| ^ s else 1) * Real.exp (-κ * x ^ 2)
  have hi : ∀ i, Integrable (f i) := by
    intro i
    by_cases hh : i = 0
    · simpa only [f, hh, ite_true] using abs_rpow_gaussian_integrable hκ hs
    · simpa only [f, hh, ite_false, one_mul] using integrable_exp_neg_mul_sq hκ
  have he (ξ : Velocity n) : (∏ i, f i (ξ i)) = |ξ 0| ^ s * Real.exp (-κ * squaredSpeed ξ) := by
    simp only [f, Finset.prod_mul_distrib]
    have hprod : (∏ i : Fin (n + 1), if i = 0 then |ξ i| ^ s else 1) = |ξ 0| ^ s := by simp
    rw [hprod, ← Real.exp_sum]
    congr 2
    simp only [squaredSpeed, Finset.mul_sum]
  simpa only [he, velocityMeasure] using Integrable.fintype_prod hi

theorem grazing_polynomial_gaussian_integrable {n : ℕ} {κ s : ℝ}
    (hκ : 0 < κ) (hs : -1 < s) (r : ℕ) :
    Integrable (fun ξ : Velocity n => |ξ 0| ^ s * ((1 + squaredSpeed ξ) ^ r * Real.exp (-κ * squaredSpeed ξ)))
      (velocityMeasure n) := by
  let C : ℝ := (r.factorial : ℝ) * Real.exp (κ / 2) / (κ / 2) ^ r
  apply ((grazing_gaussian_integrable (n := n) (show 0 < κ / 2 by positivity) hs).const_mul C).mono_nonneg
  · exact (((continuous_abs.comp (continuous_apply 0)).measurable.pow measurable_const).mul
      (((continuous_const.add continuous_squaredSpeed).pow r).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_squaredSpeed))).measurable).aestronglyMeasurable
  · exact Eventually.of_forall fun ξ => by
      have := squaredSpeed_nonneg ξ
      exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
  · exact Eventually.of_forall fun ξ => by
      have hp := polynomial_exp_bound (show 0 < κ / 2 by positivity) (squaredSpeed_nonneg ξ) r
      have he : Real.exp (-κ * squaredSpeed ξ) =
          Real.exp (-(κ / 2) * squaredSpeed ξ) * Real.exp (-(κ / 2) * squaredSpeed ξ) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he, ← mul_assoc ((1 + squaredSpeed ξ) ^ r)]
      have hh := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hp (Real.exp_pos (-(κ / 2) * squaredSpeed ξ)).le)
          (Real.rpow_nonneg (abs_nonneg (ξ 0)) s)
      convert hh using 1
      dsimp [C]
      ring

theorem naturalMaxwellian_grazing_integrable {n : ℕ} {η : NaturalState n}
    (hc : 0 < η.2.2) {s : ℝ} (hs : -1 < s) (r : ℕ) :
    Integrable (fun ξ : Velocity n => |ξ 0| ^ s * (naturalMaxwellian η ξ * (1 + squaredSpeed ξ) ^ r))
      (velocityMeasure n) := by
  let κ := η.2.2 / 4
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have ha : η ∈ naturalBand n κ ‖η‖ := ⟨le_rfl, by dsimp [κ]; linarith⟩
  have hM (ξ : Velocity n) : naturalMaxwellian η ξ ≤ naturalDerivativeEnvelope n κ ‖η‖ 0 ξ := by
    have hb := naturalDifferential_le_envelope hκ ha 0 (fun j => j.elim0) ξ
    simpa only [naturalDifferential, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      naturalMaxwellian, abs_of_pos (Real.exp_pos _)] using hb
  apply ((grazing_polynomial_gaussian_integrable hκ hs r).const_mul
    (naturalDerivativeBound n κ ‖η‖ 0)).mono_nonneg
  · exact (((continuous_abs.comp (continuous_apply 0)).measurable.pow measurable_const).mul
      ((Real.continuous_exp.comp (continuous_naturalPhase.comp (continuous_const.prodMk continuous_id))).mul
        ((continuous_const.add continuous_squaredSpeed).pow r)).measurable).aestronglyMeasurable
  · exact Eventually.of_forall fun ξ => by
      exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith [squaredSpeed_nonneg ξ]) r))
  · exact Eventually.of_forall fun ξ => by
      have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hM ξ)
        (pow_nonneg (show 0 ≤ 1 + squaredSpeed ξ by linarith [squaredSpeed_nonneg ξ]) r))
          (Real.rpow_nonneg (abs_nonneg (ξ 0)) s)
      simpa only [naturalDerivativeEnvelope, mul_assoc, mul_left_comm, mul_comm] using hh

theorem characteristicResolvent_fractional_bound {α t : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (ht : t ≠ 0) : ‖characteristicResolvent t‖ ≤ |t| ^ (-α) := by
  by_cases hsmall : |t| ≤ 1
  · exact (characteristicResolvent_norm_le t).trans
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (abs_pos.mpr ht) hsmall (neg_nonpos.mpr hα))
  · have hrecip : ‖characteristicResolvent t‖ ≤ |t|⁻¹ := by
      rw [← one_div]
      apply (le_div_iff₀ (abs_pos.mpr ht)).mpr
      simpa only [mul_comm] using characteristicResolvent_weighted_norm_le t
    exact hrecip.trans (by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (not_le.mp hsmall).le (by linarith))

def grazingMomentBound {n : ℕ} (η : NaturalState n) (s : ℝ) (r : ℕ) : ℝ :=
  ∫ ξ, |ξ 0| ^ s * (naturalMaxwellian η ξ * (1 + squaredSpeed ξ) ^ r) ∂velocityMeasure n

theorem velocityMomentIntegrand_norm_bound {n : ℕ} (η : NaturalState n) (r : ℕ)
    (a : CollisionCoefficients n) (i : CollisionIndex n) (ξ : Velocity n) :
    ‖velocityMomentIntegrand η r a i ξ‖ ≤
      collisionCoefficientBound a * (naturalMaxwellian η ξ * (1 + squaredSpeed ξ) ^ (r + 2)) := by
  rw [velocityMomentIntegrand, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (show 0 < naturalMaxwellian η ξ from Real.exp_pos _)]
  convert mul_le_mul_of_nonneg_left (velocityMoment_polynomial_bound r a i ξ)
    (show 0 ≤ naturalMaxwellian η ξ from (Real.exp_pos _).le) using 1
  ring

theorem resolvedMomentSymbol_fractional_bound {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (r : ℕ) {k : ℝ} (hk : k ≠ 0)
    (a : CollisionCoefficients n) (i : CollisionIndex n) :
    ‖resolvedMomentSymbol η r 0 k a i‖ ≤
      (collisionCoefficientBound a * grazingMomentBound η (-α) (r + 2)) * |k| ^ (-α) := by
  have hs : -1 < -α := by linarith
  have hi := (naturalMaxwellian_grazing_integrable hc hs (r + 2)).const_mul
    (collisionCoefficientBound a * |k| ^ (-α))
  have hb : ∀ᵐ ξ ∂velocityMeasure n, ‖resolvedMomentIntegrand η r 0 k a i ξ‖ ≤
      (collisionCoefficientBound a * |k| ^ (-α)) *
        (|ξ 0| ^ (-α) * (naturalMaxwellian η ξ * (1 + squaredSpeed ξ) ^ (r + 2))) := by
    filter_upwards [Measure.ae_eval_ne (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0 0] with ξ hv
    rw [resolvedMomentIntegrand, resolventJet_zero, norm_mul]
    have hR := characteristicResolvent_fractional_bound hα hα1.le (mul_ne_zero hk hv)
    rw [abs_mul, Real.mul_rpow (abs_nonneg k) (abs_nonneg (ξ 0))] at hR
    have hM := velocityMomentIntegrand_norm_bound η r a i ξ
    have hh := mul_le_mul hM hR (norm_nonneg _) (by
      exact mul_nonneg (collisionCoefficientBound_nonneg _) (mul_nonneg (Real.exp_pos _).le
        (pow_nonneg (by linarith [squaredSpeed_nonneg ξ]) _)))
    convert hh using 1
    ring
  have hh := norm_integral_le_of_norm_le hi hb
  change ‖resolvedMomentSymbol η r 0 k a i‖ ≤ ∫ ξ,
    (collisionCoefficientBound a * |k| ^ (-α)) *
      (|ξ 0| ^ (-α) * (naturalMaxwellian η ξ * (1 + squaredSpeed ξ) ^ (r + 2))) ∂velocityMeasure n at hh
  rw [integral_const_mul] at hh
  change ‖resolvedMomentSymbol η r 0 k a i‖ ≤
    (collisionCoefficientBound a * |k| ^ (-α)) * grazingMomentBound η (-α) (r + 2) at hh
  convert hh using 1
  ring

end BGK

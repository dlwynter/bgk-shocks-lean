module

public import BGK.VelocityMomentSymbol
public import Mathlib.Analysis.SpecificLimits.RCLike

/-! # Continuity and the two ends of the actual kinetic symbol

In moment-normalized coordinates the high-frequency limit is minus the
identity. At zero frequency the symbol is exactly the velocity-flux moment
matrix. The high-frequency proof discards only the measure-zero grazing set.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set Bornology
open scoped Topology

theorem characteristicResolvent_tendsto_zero :
    Tendsto characteristicResolvent (cobounded ℝ) (𝓝 0) := by
  exact tendsto_inv₀_cobounded.comp ((tendsto_const_add_cobounded (1 : ℂ)).comp
    ((tendsto_mul_left_cobounded Complex.I_ne_zero).comp (RCLike.tendsto_ofReal_cobounded_cobounded ℂ)))

theorem characteristicResolvent_mul_tendsto_zero {v : ℝ} (hv : v ≠ 0) :
    Tendsto (fun k : ℝ => characteristicResolvent (k * v)) (cobounded ℝ) (𝓝 0) :=
  characteristicResolvent_tendsto_zero.comp (tendsto_mul_right_cobounded hv)

theorem kineticSymbolMultiplier_tendsto {v : ℝ} (hv : v ≠ 0) :
    Tendsto (fun k : ℝ => kineticSymbolMultiplier k v) (cobounded ℝ) (𝓝 (-1)) := by
  simpa only [kineticSymbolMultiplier, mul_zero, zero_sub] using
    ((characteristicResolvent_mul_tendsto_zero hv).const_mul (1 + (v : ℂ))).sub_const 1

theorem continuous_kineticSymbolMultiplier_frequency (v : ℝ) :
    Continuous (fun k : ℝ => kineticSymbolMultiplier k v) :=
  (continuous_const.mul (continuous_characteristicResolvent.comp (continuous_id.mul continuous_const))).sub continuous_const

theorem kineticSymbol_integrand_bound {n : ℕ} (η : NaturalState n) (k : ℝ)
    (a : CollisionCoefficients n) (i : CollisionIndex n) (ξ : Velocity n) :
    ‖kineticSymbolIntegrand η k a i ξ‖ ≤
      (3 * collisionCoefficientBound a) * (naturalMaxwellian η ξ * (1 + squaredSpeed ξ) ^ 3) := by
  rw [kineticSymbolIntegrand, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (show 0 < naturalMaxwellian η ξ from Real.exp_pos _)]
  convert mul_le_mul_of_nonneg_left (kineticSymbol_polynomial_bound k a i ξ)
    (show 0 ≤ naturalMaxwellian η ξ from (Real.exp_pos _).le) using 1
  ring

theorem continuous_kineticSymbol {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) : Continuous (fun k => kineticSymbol η k a) := by
  apply continuous_pi
  intro i
  apply continuous_of_dominated
    (fun k => (kineticSymbol_integrable hc k a i).aestronglyMeasurable)
    (fun k => Eventually.of_forall (kineticSymbol_integrand_bound η k a i))
    ((naturalMaxwellian_polynomial_integrable hc 3).const_mul (3 * collisionCoefficientBound a))
  exact Eventually.of_forall fun ξ =>
    continuous_const.mul ((continuous_const.mul (continuous_kineticSymbolMultiplier_frequency (ξ 0))).mul continuous_const)

theorem kineticSymbol_tendsto_infinity {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) :
    Tendsto (fun k => kineticSymbol η k a) (cobounded ℝ) (𝓝 (-velocityMomentSymbol η 0 a)) := by
  let : (cobounded ℝ).IsCountablyGenerated := by
    rw [← comap_norm_atTop]
    infer_instance
  apply tendsto_pi_nhds.mpr
  intro i
  have hh : Tendsto (fun k => ∫ ξ, kineticSymbolIntegrand η k a i ξ ∂velocityMeasure n)
      (cobounded ℝ) (𝓝 (∫ ξ, -velocityMomentIntegrand η 0 a i ξ ∂velocityMeasure n)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun ξ => (3 * collisionCoefficientBound a) * (naturalMaxwellian η ξ * (1 + squaredSpeed ξ) ^ 3))
      (Eventually.of_forall fun k => (kineticSymbol_integrable hc k a i).aestronglyMeasurable)
      (Eventually.of_forall fun k => Eventually.of_forall (kineticSymbol_integrand_bound η k a i))
      ((naturalMaxwellian_polynomial_integrable hc 3).const_mul (3 * collisionCoefficientBound a))
    filter_upwards [Measure.ae_eval_ne (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0 0] with ξ hv
    have ht := (((kineticSymbolMultiplier_tendsto hv).const_mul (collisionWeight i ξ : ℂ)).mul_const
      (collisionPolynomial a ξ)).const_mul (naturalMaxwellian η ξ : ℂ)
    simpa only [kineticSymbolIntegrand, velocityMomentIntegrand, pow_zero, mul_one,
      mul_neg_one, neg_mul, mul_neg] using ht
  simpa only [integral_neg, velocityMomentSymbol, kineticSymbol, Pi.neg_apply] using hh

theorem kineticSymbol_zero {n : ℕ} (η : NaturalState n) (a : CollisionCoefficients n) :
    kineticSymbol η 0 a = velocityMomentSymbol η 1 a := by
  funext i
  unfold kineticSymbol velocityMomentSymbol
  apply integral_congr_ae
  exact Eventually.of_forall fun ξ => by
    simp [kineticSymbolIntegrand, velocityMomentIntegrand, kineticSymbolMultiplier, characteristicResolvent]

/-- The actual Gram-normalized symbol has the manuscript's high-frequency
limit `-Id`; this conclusion includes all transverse coordinates. -/
theorem momentCoordinateSymbol_tendsto_infinity {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) :
    Tendsto (fun k => momentCoordinateSymbol η hc k a) (cobounded ℝ) (𝓝 (-a)) := by
  have he : velocityMomentSymbol η 0 ((velocityEvenMomentEquiv η hc 0).symm a) = a :=
    (velocityEvenMomentEquiv η hc 0).apply_symm_apply a
  simpa only [momentCoordinateSymbol, he] using
    kineticSymbol_tendsto_infinity hc ((velocityEvenMomentEquiv η hc 0).symm a)

theorem continuous_momentCoordinateSymbol {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) : Continuous (fun k => momentCoordinateSymbol η hc k a) :=
  continuous_kineticSymbol hc _

end BGK

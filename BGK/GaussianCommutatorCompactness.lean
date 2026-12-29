module

public import BGK.GaussianCommutatorEnvelope

/-! # Global compactness of actual Gaussian transport cutoff commutators -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

theorem gaussianMomentL_bound_of_source_bound {n : ℕ} (κ : ℝ) (w : Velocity n → ℝ)
    (hw : Continuous w)
    (hi : Integrable (fun ξ => w ξ * Real.exp (-κ * squaredSpeed ξ)) (velocityMeasure n))
    (F H : GaussianSourceSpace n) (c : ℝ) (x : ℝ)
    (hb : ∀ ξ, |F (x, ξ)| ≤ H (x, ξ) * c) :
    |gaussianMomentL κ w hw hi F x| ≤
      gaussianMomentL κ (fun ξ => |w ξ|) hw.abs (gaussian_abs_weight_integrable hi) H x * c := by
  rw [gaussianMomentL_apply, gaussianMomentL_apply, ← integral_mul_const]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae (gaussianMoment_integrable κ w hw hi F x).abs
    ((gaussianMoment_integrable κ (fun ξ => |w ξ|) hw.abs (gaussian_abs_weight_integrable hi) H x).mul_const c)
  exact Eventually.of_forall fun ξ => by
    dsimp only
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc (|w ξ| * Real.exp _) _ c]
    exact mul_le_mul_of_nonneg_left (hb ξ) (by positivity)

theorem gaussianCommutatorMoment_zero_limits {n : ℕ} (κ : ℝ) (w : Velocity n → ℝ)
    (hw : Continuous w)
    (hi : Integrable (fun ξ => w ξ * Real.exp (-κ * squaredSpeed ξ)) (velocityMeasure n))
    (χ : ScalarPath) {a b : ℝ} (hl : Tendsto χ atBot (𝓝 a)) (hr : Tendsto χ atTop (𝓝 b)) :
    Tendsto (gaussianMomentL κ w hw hi (gaussianCommutatorEnvelope n χ)) atBot (𝓝 0) ∧
    Tendsto (gaussianMomentL κ w hw hi (gaussianCommutatorEnvelope n χ)) atTop (𝓝 0) := by
  constructor
  · have ht := tendsto_gaussianMomentL κ w hw hi (gaussianCommutatorEnvelope n χ)
      (g := fun _ => 0) (l := atBot) (fun ξ => gaussianCommutatorEnvelope_zero_limit χ hl
        (fun t => by simpa only [sub_eq_add_neg, id_eq] using tendsto_atBot_add_const_right atBot (-t) tendsto_id) ξ)
    simpa only [mul_zero, integral_zero] using ht
  · have ht := tendsto_gaussianMomentL κ w hw hi (gaussianCommutatorEnvelope n χ)
      (g := fun _ => 0) (l := atTop) (fun ξ => gaussianCommutatorEnvelope_zero_limit χ hr
        (fun t => by simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-t) tendsto_id) ξ)
    simpa only [mul_zero, integral_zero] using ht

/-- Any bounded continuous cutoff with finite limits at both ends has a
compact commutator with the actual transported Gaussian moment. There is
no spatial differentiability hypothesis on the cutoff or on the inputs. -/
theorem isCompactOperator_gaussianMoment_commutator {n : ℕ} (κ : ℝ) (w : Velocity n → ℝ)
    (hw : Continuous w)
    (hi : Integrable (fun ξ => w ξ * Real.exp (-κ * squaredSpeed ξ)) (velocityMeasure n))
    (χ : ScalarPath) {a b : ℝ} (hl : Tendsto χ atBot (𝓝 a)) (hr : Tendsto χ atTop (𝓝 b)) :
    IsCompactOperator ((gaussianMomentL κ w hw hi).comp (gaussianTransportCommutator n χ)) := by
  apply isCompactOperator_of_localized_and_uniform_tails
  · intro φ hφ
    rw [gaussianMomentL_commutator, ContinuousLinearMap.comp_sub]
    have hfirst : IsCompactOperator ((ContinuousLinearMap.mul ℝ ScalarPath φ).comp
        ((ContinuousLinearMap.mul ℝ ScalarPath χ).comp
          ((gaussianMomentL κ w hw hi).comp (gaussianTransportL n)))) := by
      have he : (ContinuousLinearMap.mul ℝ ScalarPath φ).comp
          ((ContinuousLinearMap.mul ℝ ScalarPath χ).comp
            ((gaussianMomentL κ w hw hi).comp (gaussianTransportL n))) =
          (ContinuousLinearMap.mul ℝ ScalarPath (φ * χ)).comp
            ((gaussianMomentL κ w hw hi).comp (gaussianTransportL n)) := by
        apply ContinuousLinearMap.ext
        intro F
        apply BoundedContinuousFunction.ext
        intro x
        exact (mul_assoc (φ x) (χ x) _).symm
      rw [he]
      exact isCompactOperator_localized_gaussianMoment κ w hw hi (φ * χ) hφ.mul_right
    exact hfirst.sub ((isCompactOperator_localized_gaussianMoment κ w hw hi φ hφ).comp_clm
      (gaussianSpatialMultiplyL n χ))
  · intro ε hε
    let q := gaussianMomentL κ (fun ξ => |w ξ|) hw.abs (gaussian_abs_weight_integrable hi)
      (gaussianCommutatorEnvelope n χ)
    have hq := gaussianCommutatorMoment_zero_limits κ (fun ξ => |w ξ|) hw.abs
      (gaussian_abs_weight_integrable hi) χ hl hr
    obtain ⟨R, hR⟩ := exists_radius_of_scalar_zero_limits hq.1 hq.2 hε
    refine ⟨R, fun F x hx => ?_⟩
    exact (gaussianMomentL_bound_of_source_bound κ w hw hi
      (gaussianTransportCommutator n χ F) (gaussianCommutatorEnvelope n χ) ‖F‖ x
      (gaussianTransportCommutator_bound χ F x)).trans
        (mul_le_mul_of_nonneg_right ((le_abs_self (q x)).trans (hR x hx).le) (norm_nonneg F))

theorem isCompactOperator_gaussianVelocityMoment_commutator {n : ℕ} {κ : ℝ}
    (hκ : 0 < κ) (r : ℕ) (i : MomentIndex n) (χ : ScalarPath) {a b : ℝ}
    (hl : Tendsto χ atBot (𝓝 a)) (hr : Tendsto χ atTop (𝓝 b)) :
    IsCompactOperator ((gaussianVelocityMomentL κ hκ r i).comp (gaussianTransportCommutator n χ)) :=
  isCompactOperator_gaussianMoment_commutator κ (fun ξ => (ξ 0) ^ r * momentWeight i ξ)
    (((continuous_apply 0).pow r).mul (continuous_momentWeight i))
    (velocityPower_momentWeight_gaussian_integrable hκ r i) χ hl hr

end BGK

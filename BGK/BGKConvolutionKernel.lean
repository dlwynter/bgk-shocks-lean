module

public import BGK.CharacteristicKernel
public import BGK.VelocityMomentSymbol

/-! # Velocity-integrated characteristic kernels with weighted L1 moments

The spatial kernel is defined by its actual velocity integral. Tonelli/Fubini
and the exact scalar characteristic moments prove its weighted integrability.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology

def velocityConvolutionKernel {n : ℕ} (w : Velocity n → ℂ) (r : ℝ) : ℂ :=
  ∫ ξ, w ξ * (characteristicKernel (ξ 0) r : ℂ) ∂velocityMeasure n

def velocityKernelMajorant {n : ℕ} (w : Velocity n → ℂ) (m : ℕ) (z : Velocity n × ℝ) : ℝ :=
  ‖w z.1‖ * (characteristicKernel (z.1 0) z.2 * |z.2| ^ m)

theorem velocityKernelMajorant_nonneg {n : ℕ} (w : Velocity n → ℂ) (m : ℕ) (z : Velocity n × ℝ) :
    0 ≤ velocityKernelMajorant w m z := by
  unfold velocityKernelMajorant
  exact mul_nonneg (norm_nonneg _) (mul_nonneg (characteristicKernel_nonneg _ _) (pow_nonneg (abs_nonneg _) _))

theorem measurable_displacement_power {n : ℕ} (m : ℕ) :
    Measurable (fun z : Velocity n × ℝ => |z.2| ^ m) := (continuous_snd.abs.pow m).measurable

theorem measurable_velocityKernelMajorant {n : ℕ} {w : Velocity n → ℂ} (hw : Continuous w) (m : ℕ) :
    Measurable (velocityKernelMajorant w m) :=
  (hw.norm.measurable.comp measurable_fst).mul
    ((measurable_characteristicKernel.comp ((measurable_pi_apply 0).comp measurable_fst |>.prodMk measurable_snd)).mul
      (measurable_displacement_power m))

theorem velocityKernelMajorant_integrable {n : ℕ} {w : Velocity n → ℂ} (hw : Continuous w) (m : ℕ)
    (hi : Integrable (fun ξ => ‖w ξ‖ * |ξ 0| ^ m) (velocityMeasure n)) :
    Integrable (velocityKernelMajorant w m) ((velocityMeasure n).prod volume) := by
  apply (integrable_prod_iff (measurable_velocityKernelMajorant hw m).aestronglyMeasurable).mpr
  constructor
  · exact Eventually.of_forall fun ξ => (characteristicKernel_moment_integrable_all (ξ 0) m).const_mul ‖w ξ‖
  · apply (hi.mul_const (m.factorial : ℝ)).congr
    filter_upwards [Measure.ae_eval_ne (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0 0] with ξ hv
    change (‖w ξ‖ * |ξ 0| ^ m) * (m.factorial : ℝ) = ∫ r, ‖velocityKernelMajorant w m (ξ, r)‖
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (velocityKernelMajorant_nonneg w m (ξ, _))]
    dsimp only [velocityKernelMajorant]
    rw [integral_const_mul, characteristicKernel_moment hv]
    ring

theorem velocityKernelMajorant_integral {n : ℕ} {w : Velocity n → ℂ} (hw : Continuous w) (m : ℕ)
    (hi : Integrable (fun ξ => ‖w ξ‖ * |ξ 0| ^ m) (velocityMeasure n)) :
    (∫ z, velocityKernelMajorant w m z ∂((velocityMeasure n).prod volume)) =
      (m.factorial : ℝ) * ∫ ξ, ‖w ξ‖ * |ξ 0| ^ m ∂velocityMeasure n := by
  let : SFinite (velocityMeasure n) := by unfold velocityMeasure; infer_instance
  rw [integral_prod _ (velocityKernelMajorant_integrable hw m hi), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Measure.ae_eval_ne (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0 0] with ξ hv
  dsimp only [velocityKernelMajorant]
  rw [integral_const_mul, characteristicKernel_moment hv]
  ring

def velocityKernelWeightedIntegrand {n : ℕ} (w : Velocity n → ℂ) (m : ℕ) (z : Velocity n × ℝ) : ℂ :=
  w z.1 * (characteristicKernel (z.1 0) z.2 : ℂ) * (|z.2| ^ m : ℝ)

theorem velocityKernelWeightedIntegrand_norm {n : ℕ} (w : Velocity n → ℂ) (m : ℕ) (z : Velocity n × ℝ) :
    ‖velocityKernelWeightedIntegrand w m z‖ = velocityKernelMajorant w m z := by
  simp only [velocityKernelWeightedIntegrand, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (characteristicKernel_nonneg _ _), abs_pow, abs_abs,
    velocityKernelMajorant, mul_assoc]

theorem velocityKernelWeightedIntegrand_integrable {n : ℕ} {w : Velocity n → ℂ}
    (hw : Continuous w) (m : ℕ) (hi : Integrable (fun ξ => ‖w ξ‖ * |ξ 0| ^ m) (velocityMeasure n)) :
    Integrable (velocityKernelWeightedIntegrand w m) ((velocityMeasure n).prod volume) := by
  apply (velocityKernelMajorant_integrable hw m hi).mono'
  · exact (((hw.measurable.comp measurable_fst).mul
      (Complex.measurable_ofReal.comp (measurable_characteristicKernel.comp
        ((measurable_pi_apply 0).comp measurable_fst |>.prodMk measurable_snd)))).mul
      (Complex.measurable_ofReal.comp (measurable_displacement_power m))).aestronglyMeasurable
  · exact Eventually.of_forall fun z => (velocityKernelWeightedIntegrand_norm w m z).le

theorem velocityConvolutionKernel_weighted_integrable {n : ℕ} {w : Velocity n → ℂ}
    (hw : Continuous w) (m : ℕ) (hi : Integrable (fun ξ => ‖w ξ‖ * |ξ 0| ^ m) (velocityMeasure n)) :
    Integrable (fun r => velocityConvolutionKernel w r * (|r| ^ m : ℝ)) := by
  let : SFinite (velocityMeasure n) := by unfold velocityMeasure; infer_instance
  have hh := (velocityKernelWeightedIntegrand_integrable hw m hi).integral_prod_right
  simpa only [velocityKernelWeightedIntegrand, integral_mul_const, velocityConvolutionKernel] using hh

theorem velocityConvolutionKernel_weighted_norm_bound {n : ℕ} {w : Velocity n → ℂ}
    (hw : Continuous w) (m : ℕ) (hi : Integrable (fun ξ => ‖w ξ‖ * |ξ 0| ^ m) (velocityMeasure n)) :
    (∫ r, ‖velocityConvolutionKernel w r‖ * |r| ^ m) ≤
      (m.factorial : ℝ) * ∫ ξ, ‖w ξ‖ * |ξ 0| ^ m ∂velocityMeasure n := by
  let : SFinite (velocityMeasure n) := by unfold velocityMeasure; infer_instance
  have hleft : Integrable (fun r => ‖velocityConvolutionKernel w r‖ * |r| ^ m) := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_pow, abs_abs] using
        (velocityConvolutionKernel_weighted_integrable hw m hi).norm
  have hright := (velocityKernelMajorant_integrable hw m hi).integral_prod_right
  rw [← velocityKernelMajorant_integral hw m hi, integral_prod_symm _ (velocityKernelMajorant_integrable hw m hi)]
  apply integral_mono hleft hright
  intro r
  have hh := norm_integral_le_integral_norm (fun ξ => velocityKernelWeightedIntegrand w m (ξ, r)) (μ := velocityMeasure n)
  change ‖∫ ξ, velocityKernelWeightedIntegrand w m (ξ, r) ∂velocityMeasure n‖ ≤
    ∫ ξ, ‖velocityKernelWeightedIntegrand w m (ξ, r)‖ ∂velocityMeasure n at hh
  simp_rw [velocityKernelWeightedIntegrand_norm] at hh
  have he : ‖∫ ξ, velocityKernelWeightedIntegrand w m (ξ, r) ∂velocityMeasure n‖ =
      ‖velocityConvolutionKernel w r‖ * |r| ^ m := by
    simp only [velocityKernelWeightedIntegrand, integral_mul_const, velocityConvolutionKernel,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_abs]
  rwa [he] at hh

/-- The Gaussian coefficients of the transported moment kernel. `p=1`
gives the kinetic moment operator and `p=2` its regularized center part. -/
def bgkConvolutionWeight {n : ℕ} (η : NaturalState n) (p : ℕ)
    (a : CollisionCoefficients n) (i : CollisionIndex n) (ξ : Velocity n) : ℂ :=
  (naturalMaxwellian η ξ : ℂ) * ((collisionWeight i ξ : ℂ) * (1 + (ξ 0 : ℂ)) ^ p * collisionPolynomial a ξ)

theorem continuous_bgkConvolutionWeight {n : ℕ} (η : NaturalState n) (p : ℕ)
    (a : CollisionCoefficients n) (i : CollisionIndex n) : Continuous (bgkConvolutionWeight η p a i) :=
  (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_naturalPhase.comp (continuous_const.prodMk continuous_id)))).mul
    (((Complex.continuous_ofReal.comp (continuous_collisionWeight i)).mul
      ((continuous_const.add (Complex.continuous_ofReal.comp (continuous_apply 0))).pow p)).mul
      (continuous_collisionPolynomial a))

theorem bgkConvolutionWeight_moment_integrable {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (p m : ℕ) (a : CollisionCoefficients n) (i : CollisionIndex n) :
    Integrable (fun ξ => ‖bgkConvolutionWeight η p a i ξ‖ * |ξ 0| ^ m) (velocityMeasure n) := by
  have hi : Integrable (fun ξ => (naturalMaxwellian η ξ : ℂ) *
      ((collisionWeight i ξ : ℂ) * (1 + (ξ 0 : ℂ)) ^ p * collisionPolynomial a ξ * (ξ 0 : ℂ) ^ m))
      (velocityMeasure n) := by
    apply naturalMaxwellian_mul_integrable hc
      ((((Complex.continuous_ofReal.comp (continuous_collisionWeight i)).mul
        ((continuous_const.add (Complex.continuous_ofReal.comp (continuous_apply 0))).pow p)).mul
        (continuous_collisionPolynomial a)).mul ((Complex.continuous_ofReal.comp (continuous_apply 0)).pow m)) (m + p + 2)
    intro ξ
    change ‖(collisionWeight i ξ : ℂ) * (1 + (ξ 0 : ℂ)) ^ p * collisionPolynomial a ξ * (ξ 0 : ℂ) ^ m‖ ≤ _
    have hS : 0 ≤ 1 + squaredSpeed ξ := by linarith [squaredSpeed_nonneg ξ]
    have hv : ‖1 + (ξ 0 : ℂ)‖ ≤ 2 * (1 + squaredSpeed ξ) := by
      calc
        _ ≤ 1 + |ξ 0| := by simpa only [norm_one, Complex.norm_real, Real.norm_eq_abs] using norm_add_le (1 : ℂ) (ξ 0 : ℂ)
        _ ≤ _ := by linarith [abs_coordinate_le_one_add_squaredSpeed ξ 0, squaredSpeed_nonneg ξ]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    calc
      _ ≤ ((1 + squaredSpeed ξ) * (2 * (1 + squaredSpeed ξ)) ^ p *
          (collisionCoefficientBound a * (1 + squaredSpeed ξ))) * (1 + squaredSpeed ξ) ^ m :=
        mul_le_mul
          (mul_le_mul (mul_le_mul (abs_momentWeight_le_one_add_squaredSpeed (collisionMomentIndex i) ξ)
            (pow_le_pow_left₀ (norm_nonneg _) hv p) (by positivity) hS)
            (norm_collisionPolynomial_le a ξ) (norm_nonneg _) (by positivity))
          (pow_le_pow_left₀ (abs_nonneg _) (abs_coordinate_le_one_add_squaredSpeed ξ 0) m)
          (by positivity) (by positivity [collisionCoefficientBound_nonneg a])
      _ = (2 ^ p * collisionCoefficientBound a) * (1 + squaredSpeed ξ) ^ (m + p + 2) := by
        simp only [pow_add, mul_pow]
        ring
  convert hi.norm using 1
  funext ξ
  simp only [bgkConvolutionWeight, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  ring

theorem bgkConvolutionKernel_all_moments {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (p m : ℕ) (a : CollisionCoefficients n) (i : CollisionIndex n) :
    Integrable (fun r => velocityConvolutionKernel (bgkConvolutionWeight η p a i) r * (|r| ^ m : ℝ)) :=
  velocityConvolutionKernel_weighted_integrable (continuous_bgkConvolutionWeight η p a i) m
    (bgkConvolutionWeight_moment_integrable hc p m a i)

theorem bgkConvolutionKernel_moment_bound {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (p m : ℕ) (a : CollisionCoefficients n) (i : CollisionIndex n) :
    (∫ r, ‖velocityConvolutionKernel (bgkConvolutionWeight η p a i) r‖ * |r| ^ m) ≤
      (m.factorial : ℝ) * ∫ ξ, ‖bgkConvolutionWeight η p a i ξ‖ * |ξ 0| ^ m ∂velocityMeasure n :=
  velocityConvolutionKernel_weighted_norm_bound (continuous_bgkConvolutionWeight η p a i) m
    (bgkConvolutionWeight_moment_integrable hc p m a i)

end BGK

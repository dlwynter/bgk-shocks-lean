module

public import BGK.BGKConvolutionFourier
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # The spatial kernel acts by the actual BGK characteristic average

The equality is proved for every bounded continuous complex path, directly
 by absolute integrability and Fubini; it is not restricted to Fourier modes.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

theorem characteristicKernel_complexTransport {v : ℝ} (hv : v ≠ 0)
    (q : ℝ → ℂ) (x : ℝ) :
    (∫ r, (characteristicKernel v r : ℂ) * q (x - r)) = complexTransportAverage v q x := by
  simpa only [Complex.real_smul, complexTransportAverage] using
    characteristicKernel_smul_integral hv (fun r => q (x - r))

def velocityKernelPathIntegrand {n : ℕ} (w : Velocity n → ℂ)
    (q : ℝ →ᵇ ℂ) (x : ℝ) (z : Velocity n × ℝ) : ℂ :=
  w z.1 * (characteristicKernel (z.1 0) z.2 : ℂ) * q (x - z.2)

theorem velocityKernelPathIntegrand_integrable {n : ℕ} {w : Velocity n → ℂ}
    (hw : Continuous w) (hi : Integrable (fun ξ => ‖w ξ‖) (velocityMeasure n))
    (q : ℝ →ᵇ ℂ) (x : ℝ) :
    Integrable (velocityKernelPathIntegrand w q x) ((velocityMeasure n).prod volume) := by
  have hi0 : Integrable (fun ξ => ‖w ξ‖ * |ξ 0| ^ 0) (velocityMeasure n) := by
    simpa only [pow_zero, mul_one] using hi
  apply ((velocityKernelMajorant_integrable hw 0 hi0).mul_const ‖q‖).mono'
  · exact (((hw.measurable.comp measurable_fst).mul
      (Complex.measurable_ofReal.comp (measurable_characteristicKernel.comp
        ((measurable_pi_apply 0).comp measurable_fst |>.prodMk measurable_snd)))).mul
      (q.continuous.comp (continuous_const.sub continuous_snd)).measurable).aestronglyMeasurable
  · exact Eventually.of_forall fun z => by
      change ‖w z.1 * (characteristicKernel (z.1 0) z.2 : ℂ) * q (x - z.2)‖ ≤ _
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (characteristicKernel_nonneg _ _), velocityKernelMajorant, pow_zero, mul_one]
      exact mul_le_mul_of_nonneg_left (q.norm_coe_le_norm _)
        (mul_nonneg (norm_nonneg _) (characteristicKernel_nonneg _ _))

theorem velocityConvolutionKernel_path_integrable {n : ℕ} {w : Velocity n → ℂ}
    (hw : Continuous w) (hi : Integrable (fun ξ => ‖w ξ‖) (velocityMeasure n))
    (q : ℝ →ᵇ ℂ) (x : ℝ) :
    Integrable (fun r => velocityConvolutionKernel w r * q (x - r)) := by
  let : SFinite (velocityMeasure n) := by unfold velocityMeasure; infer_instance
  have hh := (velocityKernelPathIntegrand_integrable hw hi q x).integral_prod_right
  simpa only [velocityKernelPathIntegrand, integral_mul_const, velocityConvolutionKernel] using hh

/-- Velocity-integrated characteristic transport equals the actual spatial
convolution for every bounded continuous input path. -/
theorem velocityConvolutionKernel_action {n : ℕ} {w : Velocity n → ℂ}
    (hw : Continuous w) (hi : Integrable (fun ξ => ‖w ξ‖) (velocityMeasure n))
    (q : ℝ →ᵇ ℂ) (x : ℝ) :
    (∫ r, velocityConvolutionKernel w r * q (x - r)) =
      ∫ ξ, w ξ * complexTransportAverage (ξ 0) q x ∂velocityMeasure n := by
  let : SFinite (velocityMeasure n) := by unfold velocityMeasure; infer_instance
  have hF := velocityKernelPathIntegrand_integrable hw hi q x
  change Integrable (Function.uncurry
    (fun ξ r => w ξ * (characteristicKernel (ξ 0) r : ℂ) * q (x - r)))
    ((velocityMeasure n).prod volume) at hF
  change (∫ r, (∫ ξ, w ξ * (characteristicKernel (ξ 0) r : ℂ) ∂velocityMeasure n) * q (x - r)) = _
  simp_rw [← integral_mul_const]
  rw [← integral_integral_swap hF]
  apply integral_congr_ae
  filter_upwards [Measure.ae_eval_ne (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0 0] with ξ hv
  simp_rw [mul_assoc]
  rw [integral_const_mul, characteristicKernel_complexTransport hv]

theorem bgkConvolutionKernel_action {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (p : ℕ) (a : CollisionCoefficients n) (i : CollisionIndex n)
    (q : ℝ →ᵇ ℂ) (x : ℝ) :
    (∫ r, velocityConvolutionKernel (bgkConvolutionWeight η p a i) r * q (x - r)) =
      ∫ ξ, bgkConvolutionWeight η p a i ξ * complexTransportAverage (ξ 0) q x ∂velocityMeasure n :=
  velocityConvolutionKernel_action (continuous_bgkConvolutionWeight η p a i)
    (bgkConvolutionWeight_norm_integrable hc p a i) q x

end BGK

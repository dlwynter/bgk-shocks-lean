module

public import BGK.BGKConvolutionKernel
public import BGK.CharacteristicFourier
public import BGK.CenterSymbol

/-! # The actual BGK convolution densities have the verified kinetic symbols

All Fourier integrals below use exp(-i k r). Fubini is justified by the
proved Gaussian/characteristic absolute-integrability majorant.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology

def velocityKernelFourierIntegrand {n : ℕ} (w : Velocity n → ℂ) (k : ℝ) (z : Velocity n × ℝ) : ℂ :=
  w z.1 * (characteristicKernel (z.1 0) z.2 : ℂ) * complexMode k (-z.2)

theorem velocityKernelFourierIntegrand_integrable {n : ℕ} {w : Velocity n → ℂ}
    (hw : Continuous w) (hi : Integrable (fun ξ => ‖w ξ‖) (velocityMeasure n)) (k : ℝ) :
    Integrable (velocityKernelFourierIntegrand w k) ((velocityMeasure n).prod volume) := by
  have hi0 : Integrable (fun ξ => ‖w ξ‖ * |ξ 0| ^ 0) (velocityMeasure n) := by simpa only [pow_zero, mul_one] using hi
  apply (velocityKernelMajorant_integrable hw 0 hi0).mono'
  · have hmode : Continuous (fun z : Velocity n × ℝ => complexMode k (-z.2)) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd.neg))
    exact (((hw.measurable.comp measurable_fst).mul
      (Complex.measurable_ofReal.comp (measurable_characteristicKernel.comp
        ((measurable_pi_apply 0).comp measurable_fst |>.prodMk measurable_snd)))).mul hmode.measurable).aestronglyMeasurable
  · exact Eventually.of_forall fun z => by
      change ‖w z.1 * (characteristicKernel (z.1 0) z.2 : ℂ) * complexMode k (-z.2)‖ ≤ _
      simp only [norm_mul, complexMode_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (characteristicKernel_nonneg _ _), velocityKernelMajorant, pow_zero, mul_one]
      exact le_rfl

theorem velocityConvolutionKernel_fourier_integrable {n : ℕ} {w : Velocity n → ℂ}
    (hw : Continuous w) (hi : Integrable (fun ξ => ‖w ξ‖) (velocityMeasure n)) (k : ℝ) :
    Integrable (fun r => velocityConvolutionKernel w r * complexMode k (-r)) := by
  let : SFinite (velocityMeasure n) := by unfold velocityMeasure; infer_instance
  have hh := (velocityKernelFourierIntegrand_integrable hw hi k).integral_prod_right
  simpa only [velocityKernelFourierIntegrand, integral_mul_const, velocityConvolutionKernel] using hh

theorem velocityConvolutionKernel_fourier {n : ℕ} {w : Velocity n → ℂ}
    (hw : Continuous w) (hi : Integrable (fun ξ => ‖w ξ‖) (velocityMeasure n)) (k : ℝ) :
    (∫ r, velocityConvolutionKernel w r * complexMode k (-r)) =
      ∫ ξ, w ξ * characteristicResolvent (k * ξ 0) ∂velocityMeasure n := by
  let : SFinite (velocityMeasure n) := by unfold velocityMeasure; infer_instance
  have hF := velocityKernelFourierIntegrand_integrable hw hi k
  change Integrable (Function.uncurry (fun ξ r => w ξ * (characteristicKernel (ξ 0) r : ℂ) * complexMode k (-r)))
    ((velocityMeasure n).prod volume) at hF
  change (∫ r, (∫ ξ, w ξ * (characteristicKernel (ξ 0) r : ℂ) ∂velocityMeasure n) * complexMode k (-r)) = _
  simp_rw [← integral_mul_const]
  rw [← integral_integral_swap hF]
  apply integral_congr_ae
  filter_upwards [Measure.ae_eval_ne (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0 0] with ξ hv
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  congr 1
  exact characteristicKernel_fourier hv k

theorem bgkConvolutionWeight_norm_integrable {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (p : ℕ) (a : CollisionCoefficients n) (i : CollisionIndex n) :
    Integrable (fun ξ => ‖bgkConvolutionWeight η p a i ξ‖) (velocityMeasure n) := by
  simpa only [pow_zero, mul_one] using bgkConvolutionWeight_moment_integrable hc p 0 a i

theorem bgkConvolutionWeight_integrable {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (p : ℕ) (a : CollisionCoefficients n) (i : CollisionIndex n) :
    Integrable (bgkConvolutionWeight η p a i) (velocityMeasure n) :=
  (bgkConvolutionWeight_norm_integrable hc p a i).mono'
    (continuous_bgkConvolutionWeight η p a i).aestronglyMeasurable (Eventually.of_forall fun _ => le_rfl)

theorem bgkConvolutionWeight_resolvent_integrable {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (p : ℕ) (a : CollisionCoefficients n) (i : CollisionIndex n) (k : ℝ) :
    Integrable (fun ξ => bgkConvolutionWeight η p a i ξ * characteristicResolvent (k * ξ 0)) (velocityMeasure n) := by
  apply (bgkConvolutionWeight_norm_integrable hc p a i).mono'
    (((continuous_bgkConvolutionWeight η p a i).mul
      (continuous_characteristicResolvent.comp (continuous_const.mul (continuous_apply 0)))).aestronglyMeasurable)
  exact Eventually.of_forall fun ξ => by
    change ‖bgkConvolutionWeight η p a i ξ * characteristicResolvent (k * ξ 0)‖ ≤ ‖bgkConvolutionWeight η p a i ξ‖
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (characteristicResolvent_norm_le _) (norm_nonneg _)).trans_eq (mul_one _)

/-- The kinetic symbol is a constant matrix plus the Fourier transform
of an actual density having every absolute polynomial moment. -/
theorem kineticSymbol_convolution_representation {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (k : ℝ) (a : CollisionCoefficients n) (i : CollisionIndex n) :
    kineticSymbol η k a i = -velocityMomentSymbol η 0 a i +
      ∫ r, velocityConvolutionKernel (bgkConvolutionWeight η 1 a i) r * complexMode k (-r) := by
  rw [velocityConvolutionKernel_fourier (continuous_bgkConvolutionWeight η 1 a i)
    (bgkConvolutionWeight_norm_integrable hc 1 a i)]
  change (∫ ξ, kineticSymbolIntegrand η k a i ξ ∂velocityMeasure n) =
    -(∫ ξ, velocityMomentIntegrand η 0 a i ξ ∂velocityMeasure n) +
      ∫ ξ, bgkConvolutionWeight η 1 a i ξ * characteristicResolvent (k * ξ 0) ∂velocityMeasure n
  rw [neg_add_eq_sub, ← integral_sub (bgkConvolutionWeight_resolvent_integrable hc 1 a i k)
    (velocityMoment_integrable hc 0 a i)]
  apply integral_congr_ae
  exact Eventually.of_forall fun ξ => by
    dsimp only
    unfold kineticSymbolIntegrand kineticSymbolMultiplier velocityMomentIntegrand bgkConvolutionWeight
    simp only [pow_zero, pow_one]
    ring

theorem centerSymbol_convolution_representation {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (k : ℝ) (a : CollisionCoefficients n) (i : CollisionIndex n) :
    centerSymbol η k a i = velocityMomentSymbol η 0 a i + velocityMomentSymbol η 1 a i -
      ∫ r, velocityConvolutionKernel (bgkConvolutionWeight η 2 a i) r * complexMode k (-r) := by
  rw [velocityConvolutionKernel_fourier (continuous_bgkConvolutionWeight η 2 a i)
    (bgkConvolutionWeight_norm_integrable hc 2 a i)]
  change (∫ ξ, centerSymbolIntegrand η k a i ξ ∂velocityMeasure n) =
    (∫ ξ, velocityMomentIntegrand η 0 a i ξ ∂velocityMeasure n) +
      (∫ ξ, velocityMomentIntegrand η 1 a i ξ ∂velocityMeasure n) -
        ∫ ξ, bgkConvolutionWeight η 2 a i ξ * characteristicResolvent (k * ξ 0) ∂velocityMeasure n
  have hiAdd := (velocityMoment_integrable hc 0 a i).add (velocityMoment_integrable hc 1 a i)
  change Integrable (fun ξ => velocityMomentIntegrand η 0 a i ξ + velocityMomentIntegrand η 1 a i ξ) _ at hiAdd
  rw [← integral_add (velocityMoment_integrable hc 0 a i) (velocityMoment_integrable hc 1 a i),
    ← integral_sub hiAdd (bgkConvolutionWeight_resolvent_integrable hc 2 a i k)]
  apply integral_congr_ae
  exact Eventually.of_forall fun ξ => by
    dsimp only
    unfold centerSymbolIntegrand kineticSymbolIntegrand kineticSymbolMultiplier velocityMomentIntegrand bgkConvolutionWeight
    simp only [pow_zero, pow_one]
    ring

end BGK

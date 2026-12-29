module

public import BGK.ConvolutionPathOperator
public import Mathlib.Analysis.Calculus.MeanValue

/-! # A first-moment estimate for slowly varying paths -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction NNReal

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem operatorKernel_slow_integrable {K : ℝ → E →L[𝕜] E} (hK : Integrable K)
    (f : ℝ →ᵇ E) (a z : ℝ) : Integrable (fun t => K t (f (z - a * t))) := by
  apply (hK.norm.mul_const ‖f‖).mono'
    ((ContinuousLinearMap.id 𝕜 (E →L[𝕜] E)).aestronglyMeasurable_comp₂
      hK.aestronglyMeasurable ((f.continuous.comp (by fun_prop)).aestronglyMeasurable))
  exact Eventually.of_forall fun t => (K t).le_opNorm_of_le (f.norm_coe_le_norm _)

/-- This is the actual slow-scale convolution error, controlled by the first
absolute moment of the kernel. No Fourier or asymptotic approximation is assumed. -/
theorem operatorKernel_slow_error {K : ℝ → E →L[𝕜] E} (hK : Integrable K)
    (hK1 : Integrable (fun t => ‖K t‖ * |t|))
    (f : ℝ →ᵇ E) {C : ℝ≥0} (hf : LipschitzWith C (f : ℝ → E)) (a z : ℝ) :
    ‖(∫ t, K t (f (z - a * t))) - (∫ t, K t) (f z)‖ ≤
      |a| * (∫ t, ‖K t‖ * |t|) * C := by
  have hc : Integrable (fun t => K t (f z)) :=
    (ContinuousLinearMap.apply 𝕜 E (f z)).integrable_comp hK
  have hi := (operatorKernel_slow_integrable hK f a z).sub hc
  have he : (∫ t, K t (f (z - a * t))) - (∫ t, K t) (f z) =
      ∫ t, K t (f (z - a * t) - f z) := by
    have hev : (∫ t, K t) (f z) = ∫ t, K t (f z) :=
      ((ContinuousLinearMap.apply 𝕜 E (f z)).integral_comp_comm hK).symm
    rw [hev, ← integral_sub (operatorKernel_slow_integrable hK f a z) hc]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => (map_sub (K t) _ _).symm
  rw [he]
  have hpoint (t : ℝ) : ‖K t (f (z - a * t) - f z)‖ ≤ (‖K t‖ * |t|) * (|a| * C) := by
    have hdist := hf.dist_le_mul (z - a * t) z
    have hsub : z - a * t - z = -(a * t) := by ring
    rw [dist_eq_norm, dist_eq_norm, hsub, norm_neg, Real.norm_eq_abs, abs_mul] at hdist
    calc
      _ ≤ ‖K t‖ * ‖f (z - a * t) - f z‖ := (K t).le_opNorm _
      _ ≤ ‖K t‖ * (C * (|a| * |t|)) := mul_le_mul_of_nonneg_left hdist (norm_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ ∫ t, ‖K t (f (z - a * t) - f z)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, (‖K t‖ * |t|) * (|a| * C) := by
      apply integral_mono _ (hK1.mul_const (|a| * C)) hpoint
      simpa only [map_sub, Pi.sub_apply] using hi.norm
    _ = _ := by rw [integral_mul_const]; ring

omit [CompleteSpace E] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] in
theorem bcf_lipschitz_of_hasDerivAt (f f' : ℝ →ᵇ E)
    (hd : ∀ x, HasDerivAt f (f' x) x) : LipschitzWith ‖f'‖₊ (f : ℝ → E) := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hd x).differentiableAt)
  intro x
  rw [(hd x).deriv]
  exact f'.nnnorm_coe_le_nnnorm x

theorem operatorKernel_slow_error_of_hasDerivAt {K : ℝ → E →L[𝕜] E} (hK : Integrable K)
    (hK1 : Integrable (fun t => ‖K t‖ * |t|))
    (f f' : ℝ →ᵇ E) (hd : ∀ x, HasDerivAt f (f' x) x) (a z : ℝ) :
    ‖(∫ t, K t (f (z - a * t))) - (∫ t, K t) (f z)‖ ≤
      |a| * (∫ t, ‖K t‖ * |t|) * ‖f'‖ :=
  operatorKernel_slow_error hK hK1 f (bcf_lipschitz_of_hasDerivAt f f' hd) a z

end BGK

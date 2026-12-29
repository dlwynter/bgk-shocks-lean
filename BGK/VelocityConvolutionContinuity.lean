module

public import BGK.FluxSonicPhysical

/-! # Weighted continuity bounds for the actual velocity-integrated kernels -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter
open scoped Topology

/-- Subtraction commutes with velocity integration almost everywhere in
spatial displacement; integrability is proved on the product measure. -/
theorem velocityConvolutionKernel_sub_ae {n : ℕ} {w v : Velocity n → ℂ}
    (hw : Continuous w) (hv : Continuous v)
    (hiw : Integrable (fun ξ => ‖w ξ‖) (velocityMeasure n))
    (hiv : Integrable (fun ξ => ‖v ξ‖) (velocityMeasure n)) :
    velocityConvolutionKernel (fun ξ => w ξ - v ξ) =ᵐ[volume]
      (fun t => velocityConvolutionKernel w t - velocityConvolutionKernel v t) := by
  let : SFinite (velocityMeasure n) := by unfold velocityMeasure; infer_instance
  have hw0 : Integrable (fun ξ => ‖w ξ‖ * |ξ 0| ^ 0) (velocityMeasure n) := by simpa using hiw
  have hv0 : Integrable (fun ξ => ‖v ξ‖ * |ξ 0| ^ 0) (velocityMeasure n) := by simpa using hiv
  have hwprod := (velocityKernelWeightedIntegrand_integrable hw 0 hw0).prod_left_ae
  have hvprod := (velocityKernelWeightedIntegrand_integrable hv 0 hv0).prod_left_ae
  filter_upwards [hwprod, hvprod] with t hwt hvt
  change Integrable (fun ξ => w ξ * (characteristicKernel (ξ 0) t : ℂ) * (|t| ^ 0 : ℝ)) _ at hwt
  change Integrable (fun ξ => v ξ * (characteristicKernel (ξ 0) t : ℂ) * (|t| ^ 0 : ℝ)) _ at hvt
  simp only [pow_zero, Complex.ofReal_one, mul_one] at hwt hvt
  unfold velocityConvolutionKernel
  simp_rw [sub_mul]
  exact integral_sub hwt hvt

theorem velocityConvolutionKernel_norm_moment_integrable {n : ℕ} {w : Velocity n → ℂ}
    (hw : Continuous w) (r : ℕ)
    (hi : Integrable (fun ξ => ‖w ξ‖ * |ξ 0| ^ r) (velocityMeasure n)) :
    Integrable (fun t => ‖velocityConvolutionKernel w t‖ * |t| ^ r) := by
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_abs] using
    (velocityConvolutionKernel_weighted_integrable hw r hi).norm

/-- Weighted kernel differences are bounded by actual weighted velocity
source differences. This estimate includes the first moment without
any frequency-space substitute. -/
theorem velocityConvolutionKernel_difference_bound {n : ℕ} {w v : Velocity n → ℂ}
    (hw : Continuous w) (hv : Continuous v) (r : ℕ)
    (hiw : Integrable (fun ξ => ‖w ξ‖) (velocityMeasure n))
    (hiv : Integrable (fun ξ => ‖v ξ‖) (velocityMeasure n))
    (hid : Integrable (fun ξ => ‖w ξ - v ξ‖ * |ξ 0| ^ r) (velocityMeasure n)) :
    (∫ t, ‖velocityConvolutionKernel w t - velocityConvolutionKernel v t‖ * |t| ^ r) ≤
      (r.factorial : ℝ) * ∫ ξ, ‖w ξ - v ξ‖ * |ξ 0| ^ r ∂velocityMeasure n := by
  have he := velocityConvolutionKernel_sub_ae hw hv hiw hiv
  calc
    _ = ∫ t, ‖velocityConvolutionKernel (fun ξ => w ξ - v ξ) t‖ * |t| ^ r := by
      apply integral_congr_ae
      filter_upwards [he] with t ht
      rw [ht]
    _ ≤ _ := velocityConvolutionKernel_weighted_norm_bound (hw.sub hv) r hid

/-- Weighted velocity convergence passes to the actual spatial kernels. -/
theorem velocityConvolutionKernel_tendsto_moment {X : Type*} {l : Filter X} {n : ℕ}
    {w : X → Velocity n → ℂ} {v : Velocity n → ℂ} (r : ℕ)
    (hw : ∀ x, Continuous (w x)) (hv : Continuous v)
    (hiw : ∀ x, Integrable (fun ξ => ‖w x ξ‖) (velocityMeasure n))
    (hiv : Integrable (fun ξ => ‖v ξ‖) (velocityMeasure n))
    (hid : ∀ᶠ x in l, Integrable (fun ξ => ‖w x ξ - v ξ‖ * |ξ 0| ^ r) (velocityMeasure n))
    (ht : Tendsto (fun x => ∫ ξ, ‖w x ξ - v ξ‖ * |ξ 0| ^ r ∂velocityMeasure n) l (𝓝 0)) :
    Tendsto (fun x => ∫ t, ‖velocityConvolutionKernel (w x) t - velocityConvolutionKernel v t‖ * |t| ^ r)
      l (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun x => integral_nonneg fun t => by positivity)
    (hid.mono fun x hx => velocityConvolutionKernel_difference_bound (hw x) hv r (hiw x) hiv hx)
  simpa only [mul_zero] using ht.const_mul (r.factorial : ℝ)

end BGK

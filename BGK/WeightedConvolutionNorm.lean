module

public import BGK.WeightedConvolutionProduct

/-! # Submultiplicative weighted L1 bounds for concrete convolution kernels -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter
open scoped Topology Convolution

variable {R : Type*} [NormedRing R] [NormedSpace ℂ R]
  [IsScalarTower ℂ R R] [SMulCommClass ℂ R R]

/-- The actual polynomially weighted L1 norm is submultiplicative for
noncommutative operator convolution. -/
theorem weighted_convolution_norm_le (q : ℕ) {f g : ℝ → R}
    (hf : Integrable f) (hg : Integrable g)
    (hfw : Integrable (fun x => ‖f x‖ * (1 + |x|) ^ q))
    (hgw : Integrable (fun x => ‖g x‖ * (1 + |x|) ^ q)) :
    (∫ x, ‖(f ⋆[ContinuousLinearMap.mul ℂ R] g) x‖ * (1 + |x|) ^ q) ≤
      (∫ x, ‖f x‖ * (1 + |x|) ^ q) * (∫ x, ‖g x‖ * (1 + |x|) ^ q) := by
  let w := fun x : ℝ => (1 + |x|) ^ q
  have hwa (x : ℝ) : 0 ≤ w x := by dsimp [w]; positivity
  have hb : ∀ᵐ x, ‖(f ⋆[ContinuousLinearMap.mul ℂ R] g) x‖ * w x ≤
      ((fun t => ‖f t‖ * w t) ⋆[ContinuousLinearMap.mul ℝ ℝ] (fun t => ‖g t‖ * w t)) x := by
    filter_upwards [hf.ae_convolution_exists (ContinuousLinearMap.mul ℂ R) hg,
      hfw.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hgw] with x hx hwx
    change Integrable (fun t => f t * g (x - t)) at hx
    change Integrable (fun t => (‖f t‖ * w t) * (‖g (x - t)‖ * w (x - t))) at hwx
    change ‖∫ t, f t * g (x - t)‖ * w x ≤ ∫ t, (‖f t‖ * w t) * (‖g (x - t)‖ * w (x - t))
    calc
      _ ≤ (∫ t, ‖f t * g (x - t)‖) * w x :=
        mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (hwa x)
      _ = ∫ t, ‖f t * g (x - t)‖ * w x := (integral_mul_const _ _).symm
      _ ≤ _ := by
        apply integral_mono (hx.norm.mul_const (w x)) hwx
        intro t
        calc
          _ ≤ (‖f t‖ * ‖g (x - t)‖) * w x := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (hwa x)
          _ ≤ (‖f t‖ * ‖g (x - t)‖) * (w t * w (x - t)) :=
            mul_le_mul_of_nonneg_left (polynomialWeight_submultiplicative q x t) (by positivity)
          _ = _ := by ring
  calc
    _ ≤ ∫ x, ((fun t => ‖f t‖ * w t) ⋆[ContinuousLinearMap.mul ℝ ℝ] (fun t => ‖g t‖ * w t)) x :=
      integral_mono_ae (weighted_convolution_norm_integrable q hf hg hfw hgw)
        (hfw.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hgw) hb
    _ = _ := integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hfw hgw

end BGK

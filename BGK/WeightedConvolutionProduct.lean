module

public import BGK.ConvolutionPathOperator

/-! # Polynomial weighted closure of actual convolution products -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter
open scoped Topology Convolution

variable {R : Type*} [NormedRing R] [NormedSpace ℂ R]
  [IsScalarTower ℂ R R] [SMulCommClass ℂ R R]

theorem polynomialWeight_submultiplicative (q : ℕ) (x t : ℝ) :
    (1 + |x|) ^ q ≤ (1 + |t|) ^ q * (1 + |x - t|) ^ q := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hh : |x| ≤ |t| + |x - t| := by simpa using abs_add_le t (x - t)
  nlinarith [mul_nonneg (abs_nonneg t) (abs_nonneg (x - t))]

/-- Closure for operator-valued kernels; the products are noncommutative. -/
theorem weighted_convolution_integrable (q : ℕ) {f g : ℝ → R}
    (hf : Integrable f) (hg : Integrable g)
    (hfw : Integrable (fun x => ‖f x‖ * (1 + |x|) ^ q))
    (hgw : Integrable (fun x => ‖g x‖ * (1 + |x|) ^ q)) :
    Integrable (fun x => ((1 + |x|) ^ q : ℝ) • (f ⋆[ContinuousLinearMap.mul ℂ R] g) x) := by
  let w := fun x : ℝ => (1 + |x|) ^ q
  have hw (x : ℝ) : 0 ≤ w x := by dsimp [w]; positivity
  have hdom := hfw.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hgw
  have hmeas := hf.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.mul ℂ R)
    hg.aestronglyMeasurable
  have hp : Integrable (fun p : ℝ × ℝ => w p.1 • (f p.2 * g (p.1 - p.2)))
      ((volume : Measure ℝ).prod volume) := by
    apply hdom.mono'
      ((((continuous_const.add continuous_fst.abs).pow q).aestronglyMeasurable).smul hmeas)
    exact Eventually.of_forall fun p => by
      change ‖w p.1 • (f p.2 * g (p.1 - p.2))‖ ≤
        (‖f p.2‖ * w p.2) * (‖g (p.1 - p.2)‖ * w (p.1 - p.2))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw _)]
      calc
        _ ≤ w p.1 * (‖f p.2‖ * ‖g (p.1 - p.2)‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le _ _) (hw _)
        _ ≤ (w p.2 * w (p.1 - p.2)) * (‖f p.2‖ * ‖g (p.1 - p.2)‖) :=
          mul_le_mul_of_nonneg_right (polynomialWeight_submultiplicative q _ _) (by positivity)
        _ = _ := by ring
  have hi := hp.integral_prod_left
  simpa only [integral_smul, convolution, ContinuousLinearMap.mul_apply', w] using hi

theorem weighted_convolution_norm_integrable (q : ℕ) {f g : ℝ → R}
    (hf : Integrable f) (hg : Integrable g)
    (hfw : Integrable (fun x => ‖f x‖ * (1 + |x|) ^ q))
    (hgw : Integrable (fun x => ‖g x‖ * (1 + |x|) ^ q)) :
    Integrable (fun x => ‖(f ⋆[ContinuousLinearMap.mul ℂ R] g) x‖ * (1 + |x|) ^ q) := by
  have he (x : ℝ) : |(1 + |x|) ^ q| = (1 + |x|) ^ q := abs_of_nonneg (by positivity)
  simpa only [norm_smul, Real.norm_eq_abs, he, mul_comm] using
    (weighted_convolution_integrable q hf hg hfw hgw).norm

/-- The unitized product retains every polynomial kernel moment supplied by
its two factors. No weighted convolution algebra axiom is used. -/
theorem convolutionProductDensity_weighted_integrable (q : ℕ) (A B : R) {f g : ℝ → R}
    (hf : Integrable f) (hg : Integrable g)
    (hfw : Integrable (fun x => ‖f x‖ * (1 + |x|) ^ q))
    (hgw : Integrable (fun x => ‖g x‖ * (1 + |x|) ^ q)) :
    Integrable (fun x => ‖convolutionProductDensity A B f g x‖ * (1 + |x|) ^ q) := by
  have hconv := weighted_convolution_norm_integrable q hf hg hfw hgw
  apply (((hgw.const_mul ‖A‖).add (hfw.mul_const ‖B‖)).add hconv).mono'
    (((convolutionProductDensity_integrable A B hf hg).aestronglyMeasurable.norm).mul
      ((continuous_const.add continuous_abs).pow q).aestronglyMeasurable)
  exact Eventually.of_forall fun x => by
    simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity))]
    change ‖A * g x + f x * B + (f ⋆[ContinuousLinearMap.mul ℂ R] g) x‖ * (1 + |x|) ^ q ≤ _
    calc
      _ ≤ ((‖A‖ * ‖g x‖ + ‖f x‖ * ‖B‖) + ‖(f ⋆[ContinuousLinearMap.mul ℂ R] g) x‖) * (1 + |x|) ^ q := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) le_rfl)
      _ = _ := by ring

end BGK

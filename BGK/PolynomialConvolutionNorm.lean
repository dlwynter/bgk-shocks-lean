module

public import BGK.PolynomialConvolution
public import BGK.WeightedConvolutionNorm

/-! # Weighted perturbation estimates for certified convolution operators -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter FourierTransform
open scoped Topology Convolution BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

namespace PolynomialConvolution

def sum (K J : PolynomialConvolution E) : PolynomialConvolution E where
  constant := K.constant + J.constant
  density := fun t => K.density t + J.density t
  integrable := K.integrable.add J.integrable
  moments := fun q => by
    apply ((K.moments q).add (J.moments q)).mono'
      ((K.integrable.add J.integrable).aestronglyMeasurable.norm.mul
        ((continuous_const.add continuous_abs).pow q).aestronglyMeasurable)
    exact Eventually.of_forall fun t => by
      change ‖‖K.density t + J.density t‖ * (1 + |t|) ^ q‖ ≤
        ‖K.density t‖ * (1 + |t|) ^ q + ‖J.density t‖ * (1 + |t|) ^ q
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← add_mul]
      exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)

def diff (K J : PolynomialConvolution E) : PolynomialConvolution E where
  constant := K.constant - J.constant
  density := fun t => K.density t - J.density t
  integrable := K.integrable.sub J.integrable
  moments := fun q => by
    apply ((K.moments q).add (J.moments q)).mono'
      ((K.integrable.sub J.integrable).aestronglyMeasurable.norm.mul
        ((continuous_const.add continuous_abs).pow q).aestronglyMeasurable)
    exact Eventually.of_forall fun t => by
      change ‖‖K.density t - J.density t‖ * (1 + |t|) ^ q‖ ≤
        ‖K.density t‖ * (1 + |t|) ^ q + ‖J.density t‖ * (1 + |t|) ^ q
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← add_mul]
      exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)

def weightedNorm (q : ℕ) (K : PolynomialConvolution E) : ℝ :=
  ‖K.constant‖ + ∫ t, ‖K.density t‖ * (1 + |t|) ^ q

omit [CompleteSpace E] in
theorem weightedNorm_nonneg (q : ℕ) (K : PolynomialConvolution E) : 0 ≤ K.weightedNorm q :=
  add_nonneg (norm_nonneg _) (integral_nonneg fun t => by positivity)

omit [CompleteSpace E] in
theorem symbol_sum (K J : PolynomialConvolution E) (k : ℝ) :
    (K.sum J).symbol k = K.symbol k + J.symbol k := by
  have hf : 𝓕 (fun t => K.density t + J.density t) k = 𝓕 K.density k + 𝓕 J.density k := by
    simp only [Real.fourier_eq, smul_add]
    exact integral_add ((Real.fourierIntegral_convergent_iff k).2 K.integrable)
      ((Real.fourierIntegral_convergent_iff k).2 J.integrable)
  change K.constant + J.constant + 𝓕 (fun t => K.density t + J.density t) k = _
  rw [hf]
  simp only [symbol]
  abel

omit [CompleteSpace E] in
theorem symbol_diff (K J : PolynomialConvolution E) (k : ℝ) :
    (K.diff J).symbol k = K.symbol k - J.symbol k := by
  have hf : 𝓕 (fun t => K.density t - J.density t) k = 𝓕 K.density k - 𝓕 J.density k := by
    simp only [Real.fourier_eq, smul_sub]
    exact integral_sub ((Real.fourierIntegral_convergent_iff k).2 K.integrable)
      ((Real.fourierIntegral_convergent_iff k).2 J.integrable)
  change K.constant - J.constant + 𝓕 (fun t => K.density t - J.density t) k = _
  rw [hf]
  simp only [symbol]
  abel

/-- Equality of symbols yields equality of these spatial weighted norms
by integrable-kernel uniqueness, not a frequency-norm comparison. -/
theorem weightedNorm_congr (q : ℕ) (K J : PolynomialConvolution E)
    (hs : ∀ k, K.symbol k = J.symbol k) : K.weightedNorm q = J.weightedNorm q := by
  obtain ⟨hA, hK⟩ := representation_unique K.constant J.constant K.integrable J.integrable hs
  unfold weightedNorm
  rw [hA]
  congr 1
  apply integral_congr_ae
  exact hK.mono fun t ht => by dsimp only; rw [ht]

omit [CompleteSpace E] in
theorem weightedNorm_sum_le (q : ℕ) (K J : PolynomialConvolution E) :
    (K.sum J).weightedNorm q ≤ K.weightedNorm q + J.weightedNorm q := by
  have hi : (∫ t, ‖K.density t + J.density t‖ * (1 + |t|) ^ q) ≤
      (∫ t, ‖K.density t‖ * (1 + |t|) ^ q) + ∫ t, ‖J.density t‖ * (1 + |t|) ^ q := by
    rw [← integral_add (K.moments q) (J.moments q)]
    apply integral_mono ((K.sum J).moments q) ((K.moments q).add (J.moments q))
    intro t
    change ‖K.density t + J.density t‖ * (1 + |t|) ^ q ≤
      ‖K.density t‖ * (1 + |t|) ^ q + ‖J.density t‖ * (1 + |t|) ^ q
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
  have hA := norm_add_le K.constant J.constant
  change ‖K.constant + J.constant‖ + (∫ t, ‖K.density t + J.density t‖ * (1 + |t|) ^ q) ≤
    (‖K.constant‖ + _) + (‖J.constant‖ + _)
  linarith

omit [CompleteSpace E] in
/-- The weighted constant-plus-kernel norm obeys the actual convolution
algebra product estimate. -/
theorem weightedNorm_prod_le (q : ℕ) (K J : PolynomialConvolution E) :
    (K.prod J).weightedNorm q ≤ K.weightedNorm q * J.weightedNorm q := by
  let f := K.density
  let g := J.density
  let w := fun t : ℝ => (1 + |t|) ^ q
  have hiC := weighted_convolution_norm_integrable q K.integrable J.integrable (K.moments q) (J.moments q)
  have hi : (∫ t, ‖(K.prod J).density t‖ * w t) ≤
      ‖K.constant‖ * (∫ t, ‖g t‖ * w t) +
        (∫ t, ‖f t‖ * w t) * ‖J.constant‖ +
          ∫ t, ‖(f ⋆[ContinuousLinearMap.mul ℂ (E →L[ℂ] E)] g) t‖ * w t := by
    have hiAB : Integrable (fun t => ‖K.constant‖ * (‖g t‖ * w t) + (‖f t‖ * w t) * ‖J.constant‖) :=
      ((J.moments q).const_mul ‖K.constant‖).add ((K.moments q).mul_const ‖J.constant‖)
    have hiC' : Integrable (fun t => ‖(f ⋆[ContinuousLinearMap.mul ℂ (E →L[ℂ] E)] g) t‖ * w t) := hiC
    calc
      _ ≤ ∫ t, (‖K.constant‖ * (‖g t‖ * w t) + (‖f t‖ * w t) * ‖J.constant‖) +
          ‖(f ⋆[ContinuousLinearMap.mul ℂ (E →L[ℂ] E)] g) t‖ * w t := by
        apply integral_mono ((K.prod J).moments q) (hiAB.add hiC')
        intro t
        change ‖K.constant * g t + f t * J.constant + (f ⋆[ContinuousLinearMap.mul ℂ (E →L[ℂ] E)] g) t‖ * w t ≤ _
        have hb := (norm_add_le (K.constant * g t + f t * J.constant)
          ((f ⋆[ContinuousLinearMap.mul ℂ (E →L[ℂ] E)] g) t)).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_mul_le K.constant (g t)) (norm_mul_le (f t) J.constant))) le_rfl)
        have hw : 0 ≤ w t := by dsimp [w]; positivity
        convert mul_le_mul_of_nonneg_right hb hw using 1; dsimp only [Pi.add_apply]; ring
      _ = _ := by
        rw [integral_add hiAB hiC', integral_add ((J.moments q).const_mul ‖K.constant‖)
          ((K.moments q).mul_const ‖J.constant‖), integral_const_mul, integral_mul_const]
  have hc := weighted_convolution_norm_le q K.integrable J.integrable (K.moments q) (J.moments q)
  have hA := norm_mul_le K.constant J.constant
  change ‖K.constant * J.constant‖ + _ ≤ (‖K.constant‖ + _) * (‖J.constant‖ + _)
  dsimp only [f, g, w] at hi
  nlinarith

/-- Weighted perturbation estimate, valid for the actual spatial kernels. -/
theorem weightedNorm_prod_difference_le (q : ℕ) (K J K₀ J₀ : PolynomialConvolution E) :
    ((K.prod J).diff (K₀.prod J₀)).weightedNorm q ≤
      (K.diff K₀).weightedNorm q * J.weightedNorm q + K₀.weightedNorm q * (J.diff J₀).weightedNorm q := by
  have he := weightedNorm_congr q ((K.prod J).diff (K₀.prod J₀))
    (((K.diff K₀).prod J).sum (K₀.prod (J.diff J₀))) (fun k => by
      simp only [symbol_diff, symbol_sum, symbol_prod, sub_mul, mul_sub]
      abel)
  rw [he]
  exact (weightedNorm_sum_le q _ _).trans (add_le_add (weightedNorm_prod_le q _ _) (weightedNorm_prod_le q _ _))

end PolynomialConvolution
end BGK

module

public import BGK.PolynomialConvolutionNorm

/-! # Weighted continuity under coordinate maps and actual convolution products -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter FourierTransform
open scoped Topology Convolution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
namespace PolynomialConvolution

def map (L : (E →L[ℂ] E) →L[ℂ] (F →L[ℂ] F)) (K : PolynomialConvolution E) : PolynomialConvolution F where
  constant := L K.constant
  density := fun t => L (K.density t)
  integrable := L.integrable_comp K.integrable
  moments := fun q => weighted_clm_norm_integrable L K.integrable q (K.moments q)

theorem symbol_map (L : (E →L[ℂ] E) →L[ℂ] (F →L[ℂ] F)) (K : PolynomialConvolution E) (k : ℝ) :
    (K.map L).symbol k = L (K.symbol k) := by
  change L K.constant + 𝓕 (fun t => L (K.density t)) k = _
  rw [fourier_continuousLinearMap L K.integrable, ← map_add]
  rfl

omit [CompleteSpace E] [CompleteSpace F] in
theorem weightedNorm_map_le (q : ℕ) (L : (E →L[ℂ] E) →L[ℂ] (F →L[ℂ] F))
    (K : PolynomialConvolution E) : (K.map L).weightedNorm q ≤ ‖L‖ * K.weightedNorm q := by
  have hi : (∫ t, ‖L (K.density t)‖ * (1 + |t|) ^ q) ≤ ‖L‖ * ∫ t, ‖K.density t‖ * (1 + |t|) ^ q := by
    rw [← integral_const_mul]
    apply integral_mono ((K.map L).moments q) ((K.moments q).const_mul ‖L‖)
    intro t
    dsimp only
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (L.le_opNorm _) (by positivity)
  have hA := L.le_opNorm K.constant
  change ‖L K.constant‖ + (∫ t, ‖L (K.density t)‖ * (1 + |t|) ^ q) ≤ ‖L‖ * (‖K.constant‖ + _)
  nlinarith

theorem weightedNorm_le_diff_add (q : ℕ) (K J : PolynomialConvolution E) :
    K.weightedNorm q ≤ (K.diff J).weightedNorm q + J.weightedNorm q := by
  rw [weightedNorm_congr q K ((K.diff J).sum J) (fun k => by rw [symbol_sum, symbol_diff, sub_add_cancel])]
  exact weightedNorm_sum_le q _ _

omit [CompleteSpace E] in
theorem weightedNorm_diff_comm (q : ℕ) (K J : PolynomialConvolution E) :
    (K.diff J).weightedNorm q = (J.diff K).weightedNorm q := by
  unfold weightedNorm
  change ‖K.constant - J.constant‖ + (∫ t, ‖K.density t - J.density t‖ * (1 + |t|) ^ q) = _
  simp only [norm_sub_rev K.constant J.constant]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by dsimp only [diff]; rw [norm_sub_rev]

theorem weightedNorm_map_difference_le (q : ℕ)
    (L L₀ : (E →L[ℂ] E) →L[ℂ] (F →L[ℂ] F)) (K K₀ : PolynomialConvolution E) :
    ((K.map L).diff (K₀.map L₀)).weightedNorm q ≤
      ‖L‖ * (K.diff K₀).weightedNorm q + ‖L - L₀‖ * K₀.weightedNorm q := by
  rw [weightedNorm_congr q ((K.map L).diff (K₀.map L₀))
    (((K.diff K₀).map L).sum (K₀.map (L - L₀))) (fun k => by
      simp only [symbol_diff, symbol_sum, symbol_map, map_sub, sub_apply]
      abel)]
  exact (weightedNorm_sum_le q _ _).trans (add_le_add (weightedNorm_map_le q _ _) (weightedNorm_map_le q _ _))

/-- Product continuity in the spatial constant-plus-weighted-kernel norm. -/
theorem tendsto_prod_difference {X : Type*} {l : Filter X} (q : ℕ)
    (K J : X → PolynomialConvolution E) (K₀ J₀ : PolynomialConvolution E)
    (hK : Tendsto (fun x => ((K x).diff K₀).weightedNorm q) l (𝓝 0))
    (hJ : Tendsto (fun x => ((J x).diff J₀).weightedNorm q) l (𝓝 0)) :
    Tendsto (fun x => (((K x).prod (J x)).diff (K₀.prod J₀)).weightedNorm q) l (𝓝 0) := by
  have hb (x : X) : (((K x).prod (J x)).diff (K₀.prod J₀)).weightedNorm q ≤
      ((K x).diff K₀).weightedNorm q * (((J x).diff J₀).weightedNorm q + J₀.weightedNorm q) +
        K₀.weightedNorm q * ((J x).diff J₀).weightedNorm q :=
    (weightedNorm_prod_difference_le q _ _ _ _).trans (add_le_add
      (mul_le_mul_of_nonneg_left (weightedNorm_le_diff_add q _ _) (weightedNorm_nonneg q _)) le_rfl)
  have ht := (hK.mul (hJ.add_const (J₀.weightedNorm q))).add (hJ.const_mul (K₀.weightedNorm q))
  simp only [zero_add, zero_mul, mul_zero, add_zero] at ht
  exact squeeze_zero (fun x => weightedNorm_nonneg q _) hb ht

/-- Coordinate-map continuity allows the maps themselves to vary. -/
theorem tendsto_map_difference {X : Type*} {l : Filter X} (q : ℕ)
    (L : X → (E →L[ℂ] E) →L[ℂ] (F →L[ℂ] F)) (L₀ : (E →L[ℂ] E) →L[ℂ] (F →L[ℂ] F))
    (K : X → PolynomialConvolution E) (K₀ : PolynomialConvolution E)
    (hL : Tendsto L l (𝓝 L₀))
    (hK : Tendsto (fun x => ((K x).diff K₀).weightedNorm q) l (𝓝 0)) :
    Tendsto (fun x => (((K x).map (L x)).diff (K₀.map L₀)).weightedNorm q) l (𝓝 0) := by
  have hD : Tendsto (fun x => ‖L x - L₀‖) l (𝓝 0) := by
    simpa only [sub_self, norm_zero (E := (E →L[ℂ] E) →L[ℂ] (F →L[ℂ] F))] using
      (show Tendsto (fun x => ‖L x - L₀‖) l (𝓝 ‖L₀ - L₀‖) from Filter.Tendsto.norm (E := (E →L[ℂ] E) →L[ℂ] (F →L[ℂ] F)) (hL.sub tendsto_const_nhds))
  have ht := ((Filter.Tendsto.norm (E := (E →L[ℂ] E) →L[ℂ] (F →L[ℂ] F)) hL).mul hK).add (hD.mul_const (K₀.weightedNorm q))
  simp only [mul_zero, zero_mul, add_zero] at ht
  exact squeeze_zero (fun x => weightedNorm_nonneg q _) (fun x => weightedNorm_map_difference_le q _ _ _ _) ht

end PolynomialConvolution
end BGK

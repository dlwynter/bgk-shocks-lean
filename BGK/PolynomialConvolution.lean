module

public import BGK.WeightedConvolutionProduct
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-! # Certified polynomially weighted convolution operators

This packages concrete constant-plus-density kernels and their actual
spatial composition. It does not postulate completeness or inversion of a
weighted algebra.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter FourierTransform
open scoped Topology Convolution BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

instance continuousOperator_scalarTower : IsScalarTower ℂ (E →L[ℂ] E) (E →L[ℂ] E) where
  smul_assoc c A B := by ext a : 1; rfl

instance continuousOperator_scalarComm : SMulCommClass ℂ (E →L[ℂ] E) (E →L[ℂ] E) where
  smul_comm c A B := by ext a : 1; exact (A.map_smul c (B a)).symm

structure PolynomialConvolution (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  constant : E →L[ℂ] E
  density : ℝ → E →L[ℂ] E
  integrable : Integrable density
  moments : ∀ q : ℕ, Integrable (fun x => ‖density x‖ * (1 + |x|) ^ q)

namespace PolynomialConvolution

def symbol (K : PolynomialConvolution E) (k : ℝ) : E →L[ℂ] E := K.constant + 𝓕 K.density k

def pathL (K : PolynomialConvolution E) : (ℝ →ᵇ E) →L[ℂ] (ℝ →ᵇ E) :=
  unitizedKernelPathL K.constant K.integrable

def prod (K J : PolynomialConvolution E) : PolynomialConvolution E where
  constant := K.constant * J.constant
  density := convolutionProductDensity K.constant J.constant K.density J.density
  integrable := convolutionProductDensity_integrable _ _ K.integrable J.integrable
  moments := fun q => convolutionProductDensity_weighted_integrable q _ _ K.integrable J.integrable
    (K.moments q) (J.moments q)

theorem symbol_prod (K J : PolynomialConvolution E) (k : ℝ) :
    (K.prod J).symbol k = K.symbol k * J.symbol k := by
  change K.constant * J.constant + 𝓕 (convolutionProductDensity K.constant J.constant K.density J.density) k = _
  rw [convolutionProductDensity_fourier _ _ K.integrable J.integrable]
  simp only [symbol, add_mul, mul_add]
  abel

theorem pathL_prod (K J : PolynomialConvolution E) :
    (K.prod J).pathL = K.pathL * J.pathL := by
  symm
  exact unitizedKernelPathL_mul K.constant J.constant K.integrable J.integrable

omit [CompleteSpace E] in
theorem symbol_tendsto (K : PolynomialConvolution E) :
    Tendsto K.symbol (cocompact ℝ) (𝓝 K.constant) := by
  have ht : Tendsto (fun k : ℝ => K.constant + 𝓕 K.density k) (cocompact ℝ) (𝓝 (K.constant + 0)) :=
    tendsto_const_nhds.add (Real.zero_at_infty_fourier K.density)
  change Tendsto (fun k : ℝ => K.constant + 𝓕 K.density k) (cocompact ℝ) (𝓝 K.constant)
  simpa only [add_zero] using ht

omit [CompleteSpace E] in
/-- Constant inversion is a consequence of the symbols at infinity. -/
theorem constant_mul_eq_one (K J : PolynomialConvolution E)
    (hs : ∀ k, K.symbol k * J.symbol k = 1) : K.constant * J.constant = 1 := by
  have ht := K.symbol_tendsto.mul J.symbol_tendsto
  simp only [hs] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem inverse_spatial (K J : PolynomialConvolution E)
    (hs : ∀ k, K.symbol k * J.symbol k = 1) :
    ∀ᵐ x, convolutionProductDensity K.constant J.constant K.density J.density x = 0 :=
  convolutionProductDensity_ae_zero_of_symbol_inverse _ _ K.integrable J.integrable
    (K.constant_mul_eq_one J hs) hs

theorem pathL_inverse (K J : PolynomialConvolution E)
    (hs : ∀ k, K.symbol k * J.symbol k = 1) : K.pathL * J.pathL = 1 :=
  unitizedKernelPathL_mul_eq_one _ _ K.integrable J.integrable
    (K.constant_mul_eq_one J hs) (K.inverse_spatial J hs)

def equiv (K J : PolynomialConvolution E)
    (hs : ∀ k, K.symbol k * J.symbol k = 1)
    (hs' : ∀ k, J.symbol k * K.symbol k = 1) : (ℝ →ᵇ E) ≃L[ℂ] (ℝ →ᵇ E) :=
  unitizedKernelPathEquiv K.constant J.constant K.integrable J.integrable
    (K.constant_mul_eq_one J hs) (J.constant_mul_eq_one K hs')
    (K.inverse_spatial J hs) (J.inverse_spatial K hs')

/-- Equality of unitized Fourier representations determines both the
constant and the integrable density, up to null sets. -/
theorem representation_unique {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (A B : F) {K J : ℝ → F} (hK : Integrable K) (hJ : Integrable J)
    (hs : ∀ k, A + 𝓕 K k = B + 𝓕 J k) : A = B ∧ K =ᵐ[volume] J := by
  have hA : Tendsto (fun k => A + 𝓕 K k) (cocompact ℝ) (𝓝 A) := by
    simpa only [add_zero] using tendsto_const_nhds.add (Real.zero_at_infty_fourier K)
  have hB : Tendsto (fun k => B + 𝓕 J k) (cocompact ℝ) (𝓝 B) := by
    simpa only [add_zero] using tendsto_const_nhds.add (Real.zero_at_infty_fourier J)
  have hab : A = B := tendsto_nhds_unique (hA.congr hs) hB
  refine ⟨hab, ?_⟩
  have hz := integrable_ae_zero_of_fourier_zero (hK.sub hJ) (fun k => ?_)
  · exact hz.mono fun t ht => sub_eq_zero.mp ht
  · rw [Real.fourier_eq]
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub ((Real.fourierIntegral_convergent_iff k).2 hK)
      ((Real.fourierIntegral_convergent_iff k).2 hJ)]
    apply sub_eq_zero.mpr
    have hh : 𝓕 K k = 𝓕 J k := add_left_cancel (by simpa only [hab] using hs k)
    simpa only [Real.fourier_eq] using hh

/-- Rank-one bounded paths, used to pass from scalar density identities to
operator equalities without a Fourier-mode density assumption. -/
def columnPath (b : E) (q : ℝ →ᵇ ℂ) : ℝ →ᵇ E :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight b).compLeftContinuousBounded ℝ q

omit [CompleteSpace E] in
@[simp] theorem columnPath_apply (b : E) (q : ℝ →ᵇ ℂ) (x : ℝ) :
    columnPath b q x = q x • b := rfl

theorem pathL_column (K : PolynomialConvolution E) (e : E →L[ℂ] ℂ)
    (b : E) (B : ℂ) {J : ℝ → ℂ} (hJ : Integrable J)
    (hs : ∀ k, e (K.symbol k b) = B + 𝓕 J k) (q : ℝ →ᵇ ℂ) (x : ℝ) :
    e (K.pathL (columnPath b q) x) = B * q x + ∫ t, J t * q (x - t) := by
  let ev : (E →L[ℂ] E) →L[ℂ] ℂ := e.comp (ContinuousLinearMap.apply ℂ E b)
  have hcol : Integrable (fun t => e (K.density t b)) := ev.integrable_comp K.integrable
  have hrep : ∀ k, e (K.constant b) + 𝓕 (fun t => e (K.density t b)) k = B + 𝓕 J k := by
    intro k
    rw [show (fun t => e (K.density t b)) = (fun t => ev (K.density t)) from rfl,
      fourier_continuousLinearMap ev K.integrable]
    simpa only [symbol, add_apply, map_add, ev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using hs k
  obtain ⟨hconst, hkernel⟩ := representation_unique _ _ hcol hJ hrep
  change e (K.constant (q x • b) + ∫ t, K.density t (q (x - t) • b)) = _
  rw [map_add, map_smul, map_smul, hconst]
  have hint := e.integral_comp_comm (operatorKernel_path_integrable K.integrable (columnPath b q) x)
  change (∫ t, e (K.density t (q (x - t) • b))) = e (∫ t, K.density t (q (x - t) • b)) at hint
  rw [← hint, smul_eq_mul, mul_comm (q x)]
  congr 1
  apply integral_congr_ae
  filter_upwards [hkernel] with t ht
  simp only [map_smul, smul_eq_mul, ht, mul_comm]

end PolynomialConvolution

/-- Transporting a density by a bounded linear map retains all supplied
polynomial moments. -/
theorem weighted_clm_norm_integrable
    {𝕜 F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (L : F →L[𝕜] G) {f : ℝ → F} (hf : Integrable f) (q : ℕ)
    (hw : Integrable (fun t => ‖f t‖ * (1 + |t|) ^ q)) :
    Integrable (fun t => ‖L (f t)‖ * (1 + |t|) ^ q) := by
  apply (hw.const_mul ‖L‖).mono'
    ((L.integrable_comp hf).aestronglyMeasurable.norm.mul
      ((continuous_const.add continuous_abs).pow q).aestronglyMeasurable)
  exact Eventually.of_forall fun t => by
    change ‖‖L (f t)‖ * (1 + |t|) ^ q‖ ≤ ‖L‖ * (‖f t‖ * (1 + |t|) ^ q)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (L.le_opNorm _) (by positivity)

end BGK

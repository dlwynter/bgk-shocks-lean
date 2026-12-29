module

public import BGK.BGKConvolutionSonic
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Certification of actual convolution inverses

Fourier symbol identities determine integrable spatial kernels almost
 everywhere. This is the analytic implication needed to certify a constructed
 inverse density, beyond a pointwise matrix inverse in frequency space.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory FourierTransform
open scoped Topology Convolution ContDiff

/-- An integrable complex vector valued function with zero Fourier transform
vanishes almost everywhere. No continuity of the function is assumed. -/
theorem integrable_ae_zero_of_fourier_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : ℝ → F} (hf : Integrable f) (hFourier : ∀ k, 𝓕 f k = 0) :
    ∀ᵐ x, f x = 0 := by
  let : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
  intro g hg hgC
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgC.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let G : SchwartzMap ℝ ℂ := hg₁.toSchwartzMap hg₂
  let U : SchwartzMap ℝ ℂ := 𝓕⁻ G
  have hp : (∫ x, 𝓕 (U : ℝ → ℂ) x • f x) =
      ∫ x, U x • 𝓕 f x := by
    simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner U.integrable hf)
  have hU : 𝓕 (U : ℝ → ℂ) = (G : ℝ → ℂ) := by
    change ((𝓕 (𝓕⁻ G) : SchwartzMap ℝ ℂ) : ℝ → ℂ) = G
    rw [fourier_fourierInv_eq]
  rw [hU] at hp
  simpa [hFourier, G] using hp

/-- Fourier transformation commutes with bounded complex linear maps. -/
theorem fourier_continuousLinearMap
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (A : F →L[ℂ] G) {f : ℝ → F} (hf : Integrable f) (k : ℝ) :
    𝓕 (fun x => A (f x)) k = A (𝓕 f k) := by
  simp only [Real.fourier_eq, Circle.smul_def, ← A.map_smul]
  simpa only [Circle.smul_def] using A.integral_comp_comm
    ((Real.fourierIntegral_convergent_iff k).2 hf)

theorem fourier_integrable_add
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f g : ℝ → F} (hf : Integrable f) (hg : Integrable g) (k : ℝ) :
    𝓕 (fun x => f x + g x) k = 𝓕 f k + 𝓕 g k := by
  exact congrFun (VectorFourier.fourierIntegral_add (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hf hg) k

section Algebra

variable {R : Type*} [NormedRing R] [NormedSpace ℂ R]
  [IsScalarTower ℂ R R] [SMulCommClass ℂ R R] [CompleteSpace R]

/-- The integrable density of the product `(A δ + a) * (B δ + b)`. -/
def convolutionProductDensity (A B : R) (a b : ℝ → R) (x : ℝ) : R :=
  A * b x + a x * B + (a ⋆[ContinuousLinearMap.mul ℂ R] b) x

omit [CompleteSpace R] in
theorem convolutionProductDensity_integrable (A B : R) {a b : ℝ → R}
    (ha : Integrable a) (hb : Integrable b) :
    Integrable (convolutionProductDensity A B a b) :=
  ((hb.const_mul A).add (ha.mul_const B)).add
    (ha.integrable_convolution (ContinuousLinearMap.mul ℂ R) hb)

theorem convolutionProductDensity_fourier (A B : R) {a b : ℝ → R}
    (ha : Integrable a) (hb : Integrable b) (k : ℝ) :
    𝓕 (convolutionProductDensity A B a b) k =
      A * 𝓕 b k + 𝓕 a k * B + 𝓕 a k * 𝓕 b k := by
  unfold convolutionProductDensity
  have hadd := fourier_integrable_add ((hb.const_mul A).add (ha.mul_const B))
    (ha.integrable_convolution (ContinuousLinearMap.mul ℂ R) hb) k
  change 𝓕 (fun x => A * b x + a x * B + (a ⋆[ContinuousLinearMap.mul ℂ R] b) x) k =
    𝓕 (fun x => A * b x + a x * B) k + 𝓕 (a ⋆[ContinuousLinearMap.mul ℂ R] b) k at hadd
  rw [hadd, fourier_integrable_add (hb.const_mul A) (ha.mul_const B),
    Real.fourier_mul_convolution_eq ha hb]
  congr 2
  · exact fourier_continuousLinearMap (ContinuousLinearMap.mul ℂ R A) hb k
  · exact fourier_continuousLinearMap ((ContinuousLinearMap.mul ℂ R).flip B) ha k

/-- A pointwise inverse Fourier symbol certifies that the actual product
 density vanishes almost everywhere. Integrability of both candidate densities
 is essential; no pointwise Fourier inversion or continuity is assumed. -/
theorem convolutionProductDensity_ae_zero_of_symbol_inverse
    (A B : R) {a b : ℝ → R} (ha : Integrable a) (hb : Integrable b)
    (hAB : A * B = 1)
    (hSymbol : ∀ k, (A + 𝓕 a k) * (B + 𝓕 b k) = 1) :
    ∀ᵐ x, convolutionProductDensity A B a b x = 0 := by
  apply integrable_ae_zero_of_fourier_zero (convolutionProductDensity_integrable A B ha hb)
  intro k
  rw [convolutionProductDensity_fourier A B ha hb]
  have hh := hSymbol k
  rw [add_mul, mul_add, mul_add, hAB] at hh
  exact add_left_cancel (show (1 : R) + (A * 𝓕 b k + 𝓕 a k * B + 𝓕 a k * 𝓕 b k) =
    1 + 0 by simpa only [add_assoc, add_zero] using hh)

/-- Two-sided certification of the convolution inverse represented by
`B δ + b`, including the actual almost-everywhere spatial kernel identities. -/
theorem convolutionProductDensity_two_sided_inverse
    (A B : R) {a b : ℝ → R} (ha : Integrable a) (hb : Integrable b)
    (hAB : A * B = 1) (hBA : B * A = 1)
    (hSymbol : ∀ k, (A + 𝓕 a k) * (B + 𝓕 b k) = 1)
    (hSymbol' : ∀ k, (B + 𝓕 b k) * (A + 𝓕 a k) = 1) :
    (∀ᵐ x, convolutionProductDensity A B a b x = 0) ∧
      (∀ᵐ x, convolutionProductDensity B A b a x = 0) :=
  ⟨convolutionProductDensity_ae_zero_of_symbol_inverse A B ha hb hAB hSymbol,
    convolutionProductDensity_ae_zero_of_symbol_inverse B A hb ha hBA hSymbol'⟩

end Algebra

/-- Conversion between the project's angular-frequency convention and the
standard Fourier convention used by Mathlib. -/
theorem fourier_eq_angularFrequency (f : ℝ → ℂ) (k : ℝ) :
    𝓕 f k = ∫ r, f r * complexMode (2 * Real.pi * k) (-r) := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with r
  simp only [complexMode, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat, smul_eq_mul]
  rw [mul_comm (f r)]
  congr 2
  ring

end BGK

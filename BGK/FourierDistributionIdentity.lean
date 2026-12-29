module

public import Mathlib.Analysis.Distribution.TemperedDistribution

/-! # Recovering pointwise Fourier identities from tempered distributions -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory TemperedDistribution FourierTransform
open scoped Topology SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Fubini identifies the inverse transform of an integrable function in every
Schwartz test pairing. -/
theorem integral_fourierInv_smul_of_integrable (φ : 𝓢(E, ℂ))
    {g : E → F} (hg : Integrable g) :
    ∫ x, (𝓕⁻ φ) x • g x = ∫ x, φ x • (𝓕⁻ g) x := by
  have hflip : (-(innerₗ E)).flip = -(innerₗ E) := by
    ext x y
    simp [real_inner_comm]
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := Real.fourierChar) (μ := volume) (ν := volume) (L := -(innerₗ E)) Real.continuous_fourierChar
    (by change Continuous (fun p : E × E => -inner ℝ p.1 p.2); fun_prop) φ.integrable hg
  rw [hflip] at h
  change (∫ x, 𝓕⁻ (φ : E → ℂ) x • g x) = ∫ x, φ x • (𝓕⁻ g) x at h
  simpa only [← SchwartzMap.fourierInv_coe] using h

/-- Equality of a continuous square-integrable function's distribution with the
inverse Fourier transform of an `L1` function gives equality at every point. -/
theorem continuous_eq_fourierInv_of_distribution_eq
    {f : E → F} (hf : Continuous f) (hf2 : MemLp f 2)
    (g : Lp F 1 (volume : Measure E))
    (heq : (hf2.toLp f : 𝓢'(E, F)) = 𝓕⁻ (g : 𝓢'(E, F))) :
    f = 𝓕⁻ (g : E → F) := by
  have hg : Continuous (𝓕⁻ (g : E → F)) := by
    change Continuous (fun x : E => 𝓕⁻ (g : E → F) x)
    simp only [Real.fourierInv_eq_fourier_neg]
    exact (Real.Lp.fourierTransform g).continuous.comp continuous_neg
  apply Measure.eq_of_ae_eq (μ := volume) ?_ hf hg
  apply ae_eq_of_integral_contDiff_smul_eq (μ := (volume : Measure E))
    hf.locallyIntegrable hg.locallyIntegrable
  intro ψ hψ hcψ
  let φ : 𝓢(E, ℂ) := (hcψ.comp_left (by simp : Complex.ofReal (0 : ℝ) = 0)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hψ)
  have htest := congrArg (fun T : 𝓢'(E, F) => T φ) heq
  simp only [Lp.toTemperedDistribution_apply, fourierInv_apply] at htest
  rw [integral_fourierInv_smul_of_integrable φ (L1.integrable_coeFn g)] at htest
  calc
    (∫ x, ψ x • f x) = ∫ x, φ x • (hf2.toLp f) x := by
      apply integral_congr_ae
      filter_upwards [hf2.coeFn_toLp] with x hx
      simp [φ, hx]
    _ = ∫ x, φ x • (𝓕⁻ (g : E → F)) x := htest
    _ = ∫ x, ψ x • (𝓕⁻ (g : E → F)) x := by
      apply integral_congr_ae
      filter_upwards with x
      simp [φ]
  rfl

/-- A continuous symbol represented by an `L1` Fourier transform satisfies the
classical inverse integral identity pointwise. -/
theorem continuous_eq_fourierInv_of_fourier_distribution_eq
    {f : E → F} (hf : Continuous f) (hf2 : MemLp f 2)
    (g : Lp F 1 (volume : Measure E))
    (heq : 𝓕 (hf2.toLp f : 𝓢'(E, F)) = (g : 𝓢'(E, F))) :
    f = 𝓕⁻ (g : E → F) := by
  apply continuous_eq_fourierInv_of_distribution_eq hf hf2 g
  rw [← heq, fourierInv_fourier_eq]

end BGK

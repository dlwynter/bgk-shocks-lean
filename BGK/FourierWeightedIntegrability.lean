module

public import BGK.FourierSobolevInverse
public import BGK.WeightedInverseDistribution

/-! # Polynomial moments of Sobolev inverse kernels -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory TemperedDistribution FourierTransform LineDeriv
open scoped Topology SchwartzMap Laplacian

/-- Distributional multiplication agrees with ordinary multiplication, even
before global integrability of the product has been established. -/
theorem integrable_mul_of_smulLeftCLM_eq_L1 {w : ℝ → ℂ}
    (hw : w.HasTemperateGrowth) (g h : Lp ℂ 1 (volume : Measure ℝ))
    (heq : smulLeftCLM ℂ w (g : 𝓢'(ℝ, ℂ)) = (h : 𝓢'(ℝ, ℂ))) :
    Integrable (fun x => w x * g x) := by
  have hae : (fun x => w x * g x) =ᵐ[volume] (h : ℝ → ℂ) := by
    apply ae_eq_of_integral_contDiff_smul_eq (μ := (volume : Measure ℝ))
      ((L1.integrable_coeFn g).locallyIntegrable.continuous_mul hw.1.continuous)
      (L1.integrable_coeFn h).locallyIntegrable
    intro ψ hψ hcψ
    let φ : 𝓢(ℝ, ℂ) := (hcψ.comp_left (by simp : Complex.ofReal (0 : ℝ) = 0)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hψ)
    have ht := congrArg (fun T : 𝓢'(ℝ, ℂ) => T φ) heq
    simp only [smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply] at ht
    simpa [φ, SchwartzMap.smulLeftCLM_apply hw, smul_eq_mul, mul_assoc, mul_left_comm] using ht
  exact (L1.integrable_coeFn h).congr hae.symm

/-- The Fourier transform of an ordinary distribution derivative is multiplication
by the correctly normalized frequency coordinate. -/
theorem fourier_derivCLM_real (T : 𝓢'(ℝ, ℂ)) :
    𝓕 (TemperedDistribution.derivCLM ℂ T) =
      smulLeftCLM ℂ (fun x : ℝ => (2 * Real.pi * Complex.I) * x) (𝓕 T) := by
  rw [← tempered_lineDeriv_one_eq_deriv, fourier_lineDerivOp_eq]
  have he : (fun x : ℝ => (2 * Real.pi * Complex.I) * x) =
      (2 * Real.pi * Complex.I) • (fun x : ℝ => (inner ℝ x (1 : ℝ) : ℂ)) := by
    ext x
    simp
  rw [he, smulLeftCLM_smul (by fun_prop)]
  rfl

/-- Every frequency derivative gives a polynomial multiplier of the same base
Fourier distribution. -/
theorem fourier_iterated_derivCLM_real (T : 𝓢'(ℝ, ℂ)) (q : ℕ) :
    𝓕 ((TemperedDistribution.derivCLM ℂ)^[q] T) =
      smulLeftCLM ℂ (fun x : ℝ => ((2 * Real.pi * Complex.I) * x) ^ q) (𝓕 T) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Function.iterate_succ_apply', fourier_derivCLM_real, ih,
      smulLeftCLM_smulLeftCLM_apply (by fun_prop) (by fun_prop)]
    congr 1

/-- All actual square-integrable frequency derivatives give integrable polynomial
moments of any `L1` representative of the base Fourier distribution. -/
theorem integrable_fourier_polynomial_moment_of_all_l2
    (f : ℕ → ℝ → ℂ) (hf : ∀ q, MemLp (f q) 2 volume)
    (hd : ∀ q x, HasDerivAt (f q) (f (q + 1) x) x)
    (g : Lp ℂ 1 (volume : Measure ℝ))
    (hg : 𝓕 (l2FrequencyDistribution (f 0) (hf 0)) = (g : 𝓢'(ℝ, ℂ))) (q : ℕ) :
    Integrable (fun x : ℝ => ((2 * Real.pi * Complex.I) * x) ^ q * g x) := by
  obtain ⟨h, hh⟩ := fourier_memL1_of_laplacian_L2 (E := ℝ) (F := ℂ) (by simp)
    (l2FrequencyDistribution (f q) (hf q)) ((hf q).toLp (f q))
    ((hf (q + 2)).toLp (f (q + 2))) rfl
    (by simpa only [Nat.add_assoc, l2FrequencyDistribution] using
      (l2FrequencyDistribution_laplacian (hf q) (hf (q + 1)) (hf (q + 1 + 1))
        (hd q) (hd (q + 1))))
  apply integrable_mul_of_smulLeftCLM_eq_L1 (by fun_prop) g h
  rw [← hg, ← fourier_iterated_derivCLM_real,
    l2FrequencyDistribution_iterated_deriv f hf hd]
  exact hh

/-- The normalization in the Fourier derivative identity does not alter
integrability of the ordinary real polynomial moments. -/
theorem integrable_polynomial_moment_of_all_l2
    (f : ℕ → ℝ → ℂ) (hf : ∀ q, MemLp (f q) 2 volume)
    (hd : ∀ q x, HasDerivAt (f q) (f (q + 1) x) x)
    (g : Lp ℂ 1 (volume : Measure ℝ))
    (hg : 𝓕 (l2FrequencyDistribution (f 0) (hf 0)) = (g : 𝓢'(ℝ, ℂ))) (q : ℕ) :
    Integrable (fun x : ℝ => (x ^ q) • g x) := by
  have hi := integrable_fourier_polynomial_moment_of_all_l2 f hf hd g hg q
  have hc : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  convert hi.const_mul (((2 * Real.pi * Complex.I : ℂ) ^ q)⁻¹) using 1
  ext x
  simp only [Complex.real_smul, Complex.ofReal_pow]
  rw [mul_pow (2 * Real.pi * Complex.I : ℂ) (x : ℂ) q,
    ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero q hc), one_mul]

/-- The same representative has every polynomially weighted `L1` moment. -/
theorem integrable_all_weighted_fourier_of_all_l2
    (f : ℕ → ℝ → ℂ) (hf : ∀ q, MemLp (f q) 2 volume)
    (hd : ∀ q x, HasDerivAt (f q) (f (q + 1) x) x)
    (g : Lp ℂ 1 (volume : Measure ℝ))
    (hg : 𝓕 (l2FrequencyDistribution (f 0) (hf 0)) = (g : 𝓢'(ℝ, ℂ))) (q : ℕ) :
    Integrable (fun x : ℝ => (1 + |x|) ^ q • g x) := by
  have hm := integrable_polynomial_moment_of_all_l2 f hf hd g hg q
  have h0 := L1.integrable_coeFn g
  apply ((h0.norm.add hm.norm).const_mul (2 ^ (q - 1) : ℝ)).mono'
    (((continuous_const.add continuous_abs).pow q).aestronglyMeasurable.smul
      h0.aestronglyMeasurable)
  filter_upwards with x
  have hpow := add_pow_le (show (0 : ℝ) ≤ 1 by norm_num) (abs_nonneg x) q
  calc
    ‖(1 + |x|) ^ q • g x‖ = (1 + |x|) ^ q * ‖g x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    _ ≤ (2 ^ (q - 1) * (1 ^ q + |x| ^ q)) * ‖g x‖ :=
      mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = 2 ^ (q - 1) * (‖g x‖ + ‖x ^ q • g x‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_pow, one_pow]
      ring

end BGK

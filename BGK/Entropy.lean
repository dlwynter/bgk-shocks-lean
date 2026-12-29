module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # The entropy test inequality used at a density peak -/

@[expose] public noncomputable section

namespace BGK

open MeasureTheory

def entropyDissipationDensity (f M : ℝ) : ℝ := (f - M) * Real.log (f / M)

/-- The scalar convex-duality estimate, including the reverse relative entropy.
No normalization or equality of masses is needed for this pointwise version. -/
theorem entropy_test_ratio {t : ℝ} (ht : 0 < t) (φ : ℝ) :
    φ * t - (Real.exp φ - 1) ≤ (t - 1) * Real.log t := by
  have hlog := Real.log_le_sub_one_of_pos ht
  have hexp := Real.add_one_le_exp (φ - Real.log t)
  rw [Real.exp_sub, Real.exp_log ht] at hexp
  have h := (le_div_iff₀ ht).mp hexp
  nlinarith

theorem entropy_test {f M : ℝ} (hf : 0 < f) (hM : 0 < M) (φ : ℝ) :
    φ * f - (Real.exp φ - 1) * M ≤ entropyDissipationDensity f M := by
  have h := mul_le_mul_of_nonneg_left (entropy_test_ratio (div_pos hf hM) φ) hM.le
  unfold entropyDissipationDensity
  convert h using 1 <;> field_simp

theorem entropy_dissipation_nonneg {f M : ℝ} (hf : 0 < f) (hM : 0 < M) :
    0 ≤ entropyDissipationDensity f M := by
  simpa using entropy_test hf hM 0

theorem entropy_dissipation_eq_zero_iff {f M : ℝ} (hf : 0 < f) (hM : 0 < M) :
    entropyDissipationDensity f M = 0 ↔ f = M := by
  constructor
  · intro h
    obtain hdiff | hlog := mul_eq_zero.mp h
    · exact sub_eq_zero.mp hdiff
    · have he := congrArg Real.exp hlog
      rw [Real.exp_log (div_pos hf hM), Real.exp_zero] at he
      exact (div_eq_one_iff_eq (ne_of_gt hM)).mp he
  · intro h
    simp [entropyDissipationDensity, h]

/-- Integrability is explicit: Lean's totalized integral must not silently
turn a nonintegrable expression into a false entropy estimate. -/
theorem integral_entropy_test {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f M φ : α → ℝ)
    (hf : ∀ᵐ x ∂μ, 0 < f x) (hM : ∀ᵐ x ∂μ, 0 < M x)
    (htest : Integrable (fun x => φ x * f x - (Real.exp (φ x) - 1) * M x) μ)
    (hD : Integrable (fun x => entropyDissipationDensity (f x) (M x)) μ) :
    (∫ x, φ x * f x - (Real.exp (φ x) - 1) * M x ∂μ) ≤
      ∫ x, entropyDissipationDensity (f x) (M x) ∂μ := by
  apply integral_mono_ae htest hD
  filter_upwards [hf, hM] with x hfx hMx
  exact entropy_test hfx hMx (φ x)

/-- Zero total dissipation forces equality with the Maxwellian almost
everywhere; this is the rigidity input in the entropy compactness argument. -/
theorem zero_dissipation_iff {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f M : α → ℝ)
    (hf : ∀ᵐ x ∂μ, 0 < f x) (hM : ∀ᵐ x ∂μ, 0 < M x)
    (hD : Integrable (fun x => entropyDissipationDensity (f x) (M x)) μ) :
    (∫ x, entropyDissipationDensity (f x) (M x) ∂μ) = 0 ↔ f =ᵐ[μ] M := by
  have hnonneg : ∀ᵐ x ∂μ, 0 ≤ entropyDissipationDensity (f x) (M x) := by
    filter_upwards [hf, hM] with x hfx hMx
    exact entropy_dissipation_nonneg hfx hMx
  rw [integral_eq_zero_iff_of_nonneg_ae hnonneg hD]
  constructor
  · intro h
    filter_upwards [h, hf, hM] with x hx hfx hMx
    exact (entropy_dissipation_eq_zero_iff hfx hMx).mp hx
  · intro h
    filter_upwards [h] with x hx
    simp [entropyDissipationDensity, hx]

end BGK

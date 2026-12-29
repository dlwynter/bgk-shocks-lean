module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Cutoff estimates for the heat-carrying third moment

`s` can be instantiated with the speed relative to the local mean. These
lemmas work for any measure and do not assume Gaussian velocity tails.
`ProfileTails` supplies small tails for actual profiles, using the mild
transport equation and the Gaussian source estimates.
-/

@[expose] public noncomputable section

namespace BGK

open MeasureTheory

def thirdMomentTail (R s f : ℝ) : ℝ := if R ≤ s then s ^ 3 * f else 0

def secondMomentOutside (r₀ s f : ℝ) : ℝ := if r₀ ≤ s then s ^ 2 * f else 0

def thirdMomentCore (r₀ s f : ℝ) : ℝ := if s < r₀ then s ^ 3 * f else 0

def thirdMomentMiddle (r₀ R s f : ℝ) : ℝ :=
  if r₀ ≤ s ∧ s < R then s ^ 3 * f else 0

theorem third_moment_cutoff {R s f : ℝ} (hR : 0 ≤ R) (_hs : 0 ≤ s) (hf : 0 ≤ f) :
    s ^ 3 * f ≤ R * (s ^ 2 * f) + thirdMomentTail R s f := by
  unfold thirdMomentTail
  split_ifs with h
  · have hp : 0 ≤ R * (s ^ 2 * f) := by positivity
    linarith
  · have hsr : s ≤ R := le_of_lt (lt_of_not_ge h)
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsr (sq_nonneg s)) hf
    nlinarith

theorem third_moment_decomposition {r₀ R s f : ℝ} (horder : r₀ ≤ R) :
    s ^ 3 * f = thirdMomentCore r₀ s f + thirdMomentMiddle r₀ R s f +
      thirdMomentTail R s f := by
  by_cases hc : s < r₀
  · have ht : ¬R ≤ s := not_le.mpr (lt_of_lt_of_le hc horder)
    simp [thirdMomentCore, thirdMomentMiddle, thirdMomentTail, hc,
      not_le.mpr hc, ht]
  · have hc' : r₀ ≤ s := le_of_not_gt hc
    by_cases ht : s < R
    · simp [thirdMomentCore, thirdMomentMiddle, thirdMomentTail, hc, hc', ht,
        not_le.mpr ht]
    · simp [thirdMomentCore, thirdMomentMiddle, thirdMomentTail, hc, hc', ht,
        le_of_not_gt ht]

theorem middle_moment_bound {r₀ R s f : ℝ}
    (hR : 0 ≤ R) (_hs : 0 ≤ s) (hf : 0 ≤ f) :
    thirdMomentMiddle r₀ R s f ≤ R * secondMomentOutside r₀ s f := by
  by_cases hlo : r₀ ≤ s
  · by_cases hhi : s < R
    · simp only [thirdMomentMiddle, secondMomentOutside, hlo, hhi, and_self, ite_true]
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hhi.le (sq_nonneg s)) hf
      nlinarith
    · simp only [thirdMomentMiddle, secondMomentOutside, hlo, hhi, and_false,
        ite_false, ite_true]
      positivity
  · simp [thirdMomentMiddle, secondMomentOutside, hlo]

theorem integral_third_moment_cutoff {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (s f : α → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hs : ∀ᵐ x ∂μ, 0 ≤ s x) (hf : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hsecond : Integrable (fun x => s x ^ 2 * f x) μ)
    (hthird : Integrable (fun x => s x ^ 3 * f x) μ)
    (htail : Integrable (fun x => thirdMomentTail R (s x) (f x)) μ) :
    (∫ x, s x ^ 3 * f x ∂μ) ≤
      R * (∫ x, s x ^ 2 * f x ∂μ) + ∫ x, thirdMomentTail R (s x) (f x) ∂μ := by
  have hbound := integral_mono_ae hthird ((hsecond.const_mul R).add htail)
    (by
      filter_upwards [hs, hf] with x hsx hfx
      exact third_moment_cutoff hR hsx hfx)
  simpa only [Pi.add_apply, integral_add (hsecond.const_mul R) htail,
    integral_const_mul] using hbound

theorem integral_middle_moment_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (s f : α → ℝ) {r₀ R : ℝ} (hR : 0 ≤ R)
    (hs : ∀ᵐ x ∂μ, 0 ≤ s x) (hf : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hmiddle : Integrable (fun x => thirdMomentMiddle r₀ R (s x) (f x)) μ)
    (houtside : Integrable (fun x => secondMomentOutside r₀ (s x) (f x)) μ) :
    (∫ x, thirdMomentMiddle r₀ R (s x) (f x) ∂μ) ≤
      R * ∫ x, secondMomentOutside r₀ (s x) (f x) ∂μ := by
  have hbound := integral_mono_ae hmiddle (houtside.const_mul R)
    (by
      filter_upwards [hs, hf] with x hsx hfx
      exact middle_moment_bound hR hsx hfx)
  simpa only [integral_const_mul] using hbound

end BGK

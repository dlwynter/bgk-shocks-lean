module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Integrating the cost of a persistent density peak -/

@[expose] public noncomputable section

namespace BGK

open MeasureTheory Set

/-- A peak interval of length `κ / √H`, with dissipation at least `c H / K`,
costs at least `κ c √H / K` of the entropy budget. The manuscript uses
`K = √(log (e + H))`. Neither the peak nor its dissipation is assumed to
exist without an explicit hypothesis. -/
theorem entropy_budget_of_peak {H κ c K σ x₀ : ℝ} (D : ℝ → ℝ)
    (hH : 0 < H) (hκ : 0 ≤ κ) (_hK : 0 < K)
    (hD : IntervalIntegrable D volume x₀ (x₀ + κ / Real.sqrt H))
    (hpeak : ∀ x ∈ Icc x₀ (x₀ + κ / Real.sqrt H), c * H / K ≤ D x)
    (hbudget : (∫ x in x₀..(x₀ + κ / Real.sqrt H), D x) ≤ σ) :
    κ * c * Real.sqrt H / K ≤ σ := by
  have hs : 0 < Real.sqrt H := Real.sqrt_pos.2 hH
  have hab : x₀ ≤ x₀ + κ / Real.sqrt H :=
    le_add_of_nonneg_right (div_nonneg hκ (Real.sqrt_nonneg H))
  have hlow := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => c * H / K) volume
      x₀ (x₀ + κ / Real.sqrt H)) hD hpeak
  rw [intervalIntegral.integral_const] at hlow
  have hdiv : H / Real.sqrt H = Real.sqrt H := by
    apply (div_eq_iff (ne_of_gt hs)).mpr
    nlinarith [Real.sq_sqrt hH.le]
  have hid : (x₀ + κ / Real.sqrt H - x₀) * (c * H / K) =
      κ * c * Real.sqrt H / K := by
    calc
      _ = κ * c * (H / Real.sqrt H) / K := by ring
      _ = _ := by rw [hdiv]
  change (x₀ + κ / Real.sqrt H - x₀) * (c * H / K) ≤ _ at hlow
  rw [hid] at hlow
  exact hlow.trans hbudget

/-- Squaring the peak budget yields the density/logarithm inequality once
the value of `K` has been chosen. -/
theorem density_bound_of_peak_budget {H κ c K σ : ℝ}
    (hH : 0 ≤ H) (hκ : 0 < κ) (hc : 0 < c) (hK : 0 < K) (hσ : 0 ≤ σ)
    (hbudget : κ * c * Real.sqrt H / K ≤ σ) :
    H ≤ (σ * K / (κ * c)) ^ 2 := by
  have hscaled : Real.sqrt H ≤ σ * K / (κ * c) := by
    apply (le_div_iff₀ (mul_pos hκ hc)).mpr
    have h := (div_le_iff₀ hK).mp hbudget
    nlinarith
  have hrhs : 0 ≤ σ * K / (κ * c) := by positivity
  have hsq := mul_self_le_mul_self (Real.sqrt_nonneg H) hscaled
  nlinarith [Real.sq_sqrt hH]

end BGK

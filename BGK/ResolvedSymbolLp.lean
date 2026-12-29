module

public import BGK.SymbolDecay
public import BGK.FourierDecayLp

/-! # Square integrability of every resolved Gaussian symbol derivative -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology

theorem grazingMomentBound_nonneg {n : ℕ} (η : NaturalState n) (s : ℝ) (r : ℕ) :
    0 ≤ grazingMomentBound η s r := by
  apply integral_nonneg
  intro ξ
  exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith [squaredSpeed_nonneg ξ]) r))

theorem resolvedMomentSymbol_memLp_two {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (r q : ℕ) (a : CollisionCoefficients n) (i : CollisionIndex n) :
    MemLp (fun k => resolvedMomentSymbol η r q k a i) 2 volume := by
  cases q with
  | zero =>
    apply memLp_two_of_fractional_decay (continuous_resolvedMomentSymbol hc r 0 a i)
      (C := collisionCoefficientBound a * grazingMomentBound η (-(3 / 4 : ℝ)) (r + 2))
      (α := 3 / 4)
      (mul_nonneg (collisionCoefficientBound_nonneg _) (grazingMomentBound_nonneg _ _ _)) (by norm_num)
    intro k hk
    have hk0 : k ≠ 0 := by intro hz; subst k; norm_num at hk
    exact resolvedMomentSymbol_fractional_bound hc (by norm_num) (by norm_num) r hk0 a i
  | succ q =>
    let I := ∫ ξ, ‖velocityMomentIntegrand η r a i ξ‖ ∂velocityMeasure n
    have hI : 0 ≤ I := integral_nonneg (fun _ => norm_nonneg _)
    apply memLp_two_of_fractional_decay (continuous_resolvedMomentSymbol hc r (q + 1) a i)
      (C := ((q + 1).factorial : ℝ) * I) (α := 1) (mul_nonneg (by positivity) hI) (by norm_num)
    intro k hk
    have hkpos : 0 < |k| := lt_of_lt_of_le zero_lt_one hk
    have hk0 : k ≠ 0 := abs_pos.mp hkpos
    have hp : |k| ≤ |k| ^ (q + 1) := by
      rw [pow_succ]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hk) hkpos.le
    calc
      _ ≤ (((q + 1).factorial : ℝ) / |k| ^ (q + 1)) * I :=
        resolvedMomentSymbol_frequency_bound hc r (q + 1) hk0 a i
      _ ≤ (((q + 1).factorial : ℝ) / |k|) * I :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hkpos hp) hI
      _ = _ := by rw [Real.rpow_neg_one]; ring

end BGK

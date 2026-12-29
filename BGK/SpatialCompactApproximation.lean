module

public import BGK.LocalizedOperatorCompactness

/-! # Compact approximation in the global uniform operator norm -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter
open scoped Topology BoundedContinuousFunction

def spatialCutoff (R : ℝ) : ScalarPath :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => max 0 (min 1 (R + 1 - |x|)))
    (by fun_prop) 1 (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _))

@[simp] theorem spatialCutoff_apply (R x : ℝ) :
    spatialCutoff R x = max 0 (min 1 (R + 1 - |x|)) := rfl

theorem spatialCutoff_nonneg (R x : ℝ) : 0 ≤ spatialCutoff R x := le_max_left _ _

theorem spatialCutoff_le_one (R x : ℝ) : spatialCutoff R x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem spatialCutoff_eq_one {R x : ℝ} (hx : |x| ≤ R) : spatialCutoff R x = 1 := by
  rw [spatialCutoff_apply, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem spatialCutoff_eq_zero {R x : ℝ} (hx : R + 1 ≤ |x|) : spatialCutoff R x = 0 := by
  apply max_eq_left
  exact (min_le_right _ _).trans (by linarith)

theorem spatialCutoff_hasCompactSupport (R : ℝ) : HasCompactSupport (spatialCutoff R) := by
  apply isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (s := Icc (-(R + 1)) (R + 1))
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have ha : |x| < R + 1 := by
    by_contra hh
    exact hx (spatialCutoff_eq_zero (le_of_not_gt hh))
  exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩

theorem abs_spatialCutoff_sub_one_le (R x : ℝ) : |spatialCutoff R x - 1| ≤ 1 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (spatialCutoff_le_one R x))]
  linarith [spatialCutoff_nonneg R x]

/-- Local compactness plus a proved uniform operator tail estimate gives
compactness in the global supremum norm. -/
theorem isCompactOperator_of_localized_and_uniform_tails {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (T : E →L[ℝ] ScalarPath)
    (hlocal : ∀ χ : ScalarPath, HasCompactSupport χ →
      IsCompactOperator ((ContinuousLinearMap.mul ℝ ScalarPath χ).comp T))
    (htail : ∀ ε > 0, ∃ R : ℝ, ∀ u x, R ≤ |x| → |T u x| ≤ ε * ‖u‖) :
    IsCompactOperator T := by
  change T ∈ {f : E →L[ℝ] ScalarPath | IsCompactOperator f}
  rw [← (isClosed_setOfPred_isCompactOperator (𝕜₁ := ℝ) (𝕜₂ := ℝ)).closure_eq]
  apply (Metric.mem_closure_iff (s := {f : E →L[ℝ] ScalarPath | IsCompactOperator f}) (a := T)).mpr
  intro ε hε
  obtain ⟨R, hR⟩ := htail (ε / 2) (half_pos hε)
  let S := (ContinuousLinearMap.mul ℝ ScalarPath (spatialCutoff R)).comp T
  refine ⟨S, hlocal _ (spatialCutoff_hasCompactSupport R), ?_⟩
  have hbound : ‖S - T‖ ≤ ε / 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le
    intro u
    apply (BoundedContinuousFunction.norm_le (mul_nonneg (half_pos hε).le (norm_nonneg u))).mpr
    intro x
    change |spatialCutoff R x * T u x - T u x| ≤ ε / 2 * ‖u‖
    by_cases hx : |x| ≤ R
    · rw [spatialCutoff_eq_one hx, one_mul, sub_self, abs_zero]
      positivity
    · calc
        _ = |spatialCutoff R x - 1| * |T u x| := by rw [← abs_mul]; congr 1; ring
        _ ≤ 1 * (ε / 2 * ‖u‖) := mul_le_mul (abs_spatialCutoff_sub_one_le R x)
          (hR u x (le_of_not_ge hx)) (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
  rw [dist_comm, dist_eq_norm S T]
  exact hbound.trans_lt (half_lt_self hε)

end BGK

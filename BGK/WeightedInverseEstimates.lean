module

public import BGK.SonicSymbolInverse
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # Estimates for the actual sonic inverse symbol

The resolvent identities below transfer quantitative frequency estimates from
the already constructed BGK symbol to its already constructed inverse. In
particular the inverse correction has the same `Lᵖ` integrability as the
forward correction. This file does not assume or assert Wiener inversion.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology ENNReal

abbrev CollisionOperator (n : ℕ) := CollisionCoefficients n →L[ℂ] CollisionCoefficients n

def sonicSymbolRemainder {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (k : ℝ) : CollisionOperator n :=
  sonicSymbolCLM η hc k - (sonicInfinityEquiv η hc : CollisionOperator n)

def sonicInverseRemainder {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (k : ℝ) : CollisionOperator n :=
  sonicSymbolInverseCLM η hc k - ((sonicInfinityEquiv η hc).symm : CollisionOperator n)

theorem continuous_sonicSymbolRemainder {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :
    Continuous (sonicSymbolRemainder η hc) := (continuous_sonicSymbolCLM η hc).sub continuous_const

theorem continuous_sonicInverseRemainder {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :
    Continuous (sonicInverseRemainder η hc) := (continuous_sonicSymbolInverseCLM η hc).sub continuous_const

theorem sonicInverse_resolvent_identity {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (k l : ℝ) :
    sonicSymbolInverseCLM η hc k - sonicSymbolInverseCLM η hc l =
      sonicSymbolInverseCLM η hc k * (sonicSymbolCLM η hc l - sonicSymbolCLM η hc k) *
        sonicSymbolInverseCLM η hc l := by
  ext a : 1
  change sonicSymbolInverseCLM η hc k a - sonicSymbolInverseCLM η hc l a =
    sonicSymbolInverseCLM η hc k
      (sonicSymbolCLM η hc l (sonicSymbolInverseCLM η hc l a) -
        sonicSymbolCLM η hc k (sonicSymbolInverseCLM η hc l a))
  rw [map_sub, sonicSymbolInverse_right, sonicSymbolInverse_left]

theorem sonicInverseRemainder_identity {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (k : ℝ) :
    sonicInverseRemainder η hc k =
      -(sonicSymbolInverseCLM η hc k * sonicSymbolRemainder η hc k *
        ((sonicInfinityEquiv η hc).symm : CollisionOperator n)) := by
  ext a : 1
  change sonicSymbolInverseCLM η hc k a - (sonicInfinityEquiv η hc).symm a =
    -(sonicSymbolInverseCLM η hc k
      (sonicSymbolCLM η hc k ((sonicInfinityEquiv η hc).symm a) -
        sonicInfinityEquiv η hc ((sonicInfinityEquiv η hc).symm a)))
  rw [map_sub, sonicSymbolInverse_left, (sonicInfinityEquiv η hc).apply_symm_apply]
  abel

theorem sonicInverse_difference_bound {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (k l : ℝ) :
    ‖sonicSymbolInverseCLM η hc k - sonicSymbolInverseCLM η hc l‖ ≤
      ‖sonicSymbolInverseCLM η hc k‖ * ‖sonicSymbolCLM η hc k - sonicSymbolCLM η hc l‖ *
        ‖sonicSymbolInverseCLM η hc l‖ := by
  rw [sonicInverse_resolvent_identity]
  calc
    _ ≤ ‖sonicSymbolInverseCLM η hc k * (sonicSymbolCLM η hc l - sonicSymbolCLM η hc k)‖ *
        ‖sonicSymbolInverseCLM η hc l‖ := norm_mul_le _ _
    _ ≤ (‖sonicSymbolInverseCLM η hc k‖ * ‖sonicSymbolCLM η hc l - sonicSymbolCLM η hc k‖) *
        ‖sonicSymbolInverseCLM η hc l‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = _ := by rw [norm_sub_rev]

theorem sonicInverseRemainder_bound {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (k : ℝ) :
    ‖sonicInverseRemainder η hc k‖ ≤
      ‖sonicSymbolInverseCLM η hc k‖ * ‖sonicSymbolRemainder η hc k‖ *
        ‖((sonicInfinityEquiv η hc).symm : CollisionOperator n)‖ := by
  rw [sonicInverseRemainder_identity, norm_neg]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

/-- The constant is uniform over both frequencies at a fixed state. -/
theorem sonicInverse_uniform_difference_bound {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :
    ∃ C : ℝ, 0 < C ∧ ∀ k l,
      ‖sonicSymbolInverseCLM η hc k - sonicSymbolInverseCLM η hc l‖ ≤
        C * ‖sonicSymbolCLM η hc k - sonicSymbolCLM η hc l‖ := by
  obtain ⟨B, hB, hb⟩ := sonicSymbolInverse_uniform_bound η hc
  refine ⟨B * B, mul_pos hB hB, fun k l => ?_⟩
  calc
    _ ≤ ‖sonicSymbolInverseCLM η hc k‖ * ‖sonicSymbolCLM η hc k - sonicSymbolCLM η hc l‖ *
        ‖sonicSymbolInverseCLM η hc l‖ := sonicInverse_difference_bound η hc k l
    _ ≤ (B * ‖sonicSymbolCLM η hc k - sonicSymbolCLM η hc l‖) * B :=
      mul_le_mul (mul_le_mul_of_nonneg_right (hb k) (norm_nonneg _)) (hb l)
        (norm_nonneg _) (mul_nonneg hB.le (norm_nonneg _))
    _ = _ := by ring

/-- The high-frequency inverse correction inherits every pointwise decay
bound for the forward correction, with an actual finite state-dependent
constant obtained from the proved inverse bound. -/
theorem sonicInverseRemainder_uniform_bound {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, ‖sonicInverseRemainder η hc k‖ ≤ C * ‖sonicSymbolRemainder η hc k‖ := by
  obtain ⟨B, hB, hb⟩ := sonicSymbolInverse_uniform_bound η hc
  let D := ‖((sonicInfinityEquiv η hc).symm : CollisionOperator n)‖
  refine ⟨B * (D + 1), mul_pos hB (by dsimp [D]; positivity), fun k => ?_⟩
  calc
    _ ≤ ‖sonicSymbolInverseCLM η hc k‖ * ‖sonicSymbolRemainder η hc k‖ * D :=
      sonicInverseRemainder_bound η hc k
    _ ≤ (B * ‖sonicSymbolRemainder η hc k‖) * (D + 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (hb k) (norm_nonneg _)) (by linarith)
        (by dsimp [D]; positivity) (mul_nonneg hB.le (norm_nonneg _))
    _ = _ := by ring

theorem sonicInverseRemainder_memLp {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    {p : ℝ≥0∞} (hH : MemLp (sonicSymbolRemainder η hc) p volume) :
    MemLp (sonicInverseRemainder η hc) p volume := by
  obtain ⟨C, _, hC⟩ := sonicInverseRemainder_uniform_bound η hc
  apply (hH.norm.const_mul C).mono' (continuous_sonicInverseRemainder η hc).aestronglyMeasurable
  exact Eventually.of_forall hC

theorem sonicInverseRemainder_weighted_memLp {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    {p : ℝ≥0∞} {w : ℝ → ℝ} (hw : Continuous w)
    (hH : MemLp (fun k => w k • sonicSymbolRemainder η hc k) p volume) :
    MemLp (fun k => w k • sonicInverseRemainder η hc k) p volume := by
  obtain ⟨C, _, hC⟩ := sonicInverseRemainder_uniform_bound η hc
  apply (hH.norm.const_mul C).mono'
    ((hw.smul (continuous_sonicInverseRemainder η hc)).aestronglyMeasurable)
  exact Eventually.of_forall fun k => by
    change ‖w k • sonicInverseRemainder η hc k‖ ≤ C * ‖w k • sonicSymbolRemainder η hc k‖
    rw [norm_smul, norm_smul]
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (hC k) (norm_nonneg (w k))

end BGK

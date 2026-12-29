module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Fractional frequency decay implies square integrability

The tails are integrated explicitly against real powers; continuity supplies
integrability on the compact middle interval. This criterion is suitable for
the BGK resolvent symbols, whose grazing-velocity estimates give powers
strictly between one half and one.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology ENNReal

theorem integrableOn_sq_norm_Ioi_of_fractional_decay {f : ℝ → ℂ} (hf : Continuous f)
    {C α : ℝ} (_hC : 0 ≤ C) (hα : 1 / 2 < α)
    (hdec : ∀ x, 1 ≤ x → ‖f x‖ ≤ C * x ^ (-α)) :
    IntegrableOn (fun x => ‖f x‖ ^ 2) (Ioi (1 : ℝ)) := by
  have hi := (integrableOn_Ioi_rpow_of_lt (by linarith : -2 * α < -1)
    (by norm_num : (0 : ℝ) < 1)).const_mul (C ^ 2)
  apply hi.mono' (hf.norm.pow 2).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := lt_trans (by norm_num) hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    ‖f x‖ ^ 2 ≤ (C * x ^ (-α)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hdec x hx.le) 2
    _ = C ^ 2 * x ^ (-2 * α) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hx0.le]
      congr 2
      norm_num
      ring

/-- A continuous complex function with decay exponent greater than one half
on both tails lies in `L²(ℝ)`. The constant and the tail estimate are explicit. -/
theorem memLp_two_of_fractional_decay {f : ℝ → ℂ} (hf : Continuous f)
    {C α : ℝ} (hC : 0 ≤ C) (hα : 1 / 2 < α)
    (hdec : ∀ x, 1 ≤ |x| → ‖f x‖ ≤ C * |x| ^ (-α)) : MemLp f 2 volume := by
  have hpos : IntegrableOn (fun x => ‖f x‖ ^ 2) (Ioi (1 : ℝ)) :=
    integrableOn_sq_norm_Ioi_of_fractional_decay hf hC hα (fun x hx => by
      simpa only [abs_of_nonneg (show 0 ≤ x by linarith)] using hdec x (by rwa [abs_of_nonneg (show 0 ≤ x by linarith)]))
  have hneg' : IntegrableOn (fun x => ‖f (-x)‖ ^ 2) (Ioi (1 : ℝ)) :=
    integrableOn_sq_norm_Ioi_of_fractional_decay (hf.comp continuous_neg) hC hα (fun x hx => by
      simpa only [abs_neg, abs_of_nonneg (show 0 ≤ x by linarith)] using
        hdec (-x) (by simpa only [abs_neg, abs_of_nonneg (show 0 ≤ x by linarith)] using hx))
  have hneg : IntegrableOn (fun x => ‖f x‖ ^ 2) (Iio (-1 : ℝ)) := by
    have hn := IntegrableOn.comp_neg_Iio (c := (-1 : ℝ))
      (f := fun x : ℝ => ‖f (-x)‖ ^ 2) (by simpa only [neg_neg] using hneg')
    simpa only [neg_neg] using hn
  have hmid : IntegrableOn (fun x => ‖f x‖ ^ 2) (Icc (-1 : ℝ) 1) :=
    (hf.norm.pow 2).integrableOn_Icc
  have hwhole := (hneg.union hmid).union hpos
  have hs : Iio (-1 : ℝ) ∪ Icc (-1 : ℝ) 1 ∪ Ioi (1 : ℝ) = univ := by
    ext x
    simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
    by_cases h1 : x < -1
    · exact Or.inl (Or.inl h1)
    by_cases h2 : 1 < x
    · exact Or.inr h2
    exact Or.inl (Or.inr ⟨le_of_not_gt h1, le_of_not_gt h2⟩)
  rw [hs, integrableOn_univ] at hwhole
  apply (integrable_norm_rpow_iff hf.aestronglyMeasurable
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).mp
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hwhole

end BGK

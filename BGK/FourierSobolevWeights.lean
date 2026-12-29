module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # From weighted square integrability to integrable convolution kernels

On the real line, one extra square-integrable spatial moment supplies every
desired absolute integrable moment. This is the Cauchy--Schwarz step in the
Fourier/Sobolev route to weighted convolution inversion. No assertion about
the BGK inverse having these square-integrable moments is assumed or made.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology ENNReal

def inverseLinearWeight (x : ℝ) : ℝ := (1 + |x|)⁻¹

theorem inverseLinearWeight_pos (x : ℝ) : 0 < inverseLinearWeight x := by
  unfold inverseLinearWeight
  positivity

theorem continuous_inverseLinearWeight : Continuous inverseLinearWeight :=
  (continuous_const.add continuous_abs).inv₀ (fun x => ne_of_gt (by positivity : 0 < 1 + |x|))

theorem inverseLinearWeight_sq_le (x : ℝ) :
    inverseLinearWeight x ^ 2 ≤ (1 + x ^ 2)⁻¹ := by
  rw [inverseLinearWeight, inv_pow]
  apply inv_anti₀ (by positivity)
  nlinarith [abs_nonneg x, sq_abs x]

theorem inverseLinearWeight_memLp_two : MemLp inverseLinearWeight 2 (volume : Measure ℝ) := by
  apply (integrable_norm_rpow_iff continuous_inverseLinearWeight.aestronglyMeasurable
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).mp
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  apply integrable_inv_one_add_sq.mono_nonneg
    (continuous_inverseLinearWeight.pow 2).aestronglyMeasurable
  · exact Eventually.of_forall fun x => sq_nonneg _
  · exact Eventually.of_forall inverseLinearWeight_sq_le

theorem inverseLinearWeight_cancel (r : ℕ) (x : ℝ) :
    inverseLinearWeight x * (1 + |x|) ^ (r + 1) = (1 + |x|) ^ r := by
  unfold inverseLinearWeight
  rw [pow_succ]
  field_simp

theorem inverseLinearWeight_sq_integral_le :
    (∫ x : ℝ, inverseLinearWeight x ^ 2) ≤ Real.pi := by
  have hi : Integrable (fun x : ℝ => inverseLinearWeight x ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      inverseLinearWeight_memLp_two.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  calc
    _ ≤ ∫ x : ℝ, (1 + x ^ 2)⁻¹ := integral_mono hi integrable_inv_one_add_sq inverseLinearWeight_sq_le
    _ = _ := integral_univ_inv_one_add_sq

theorem weighted_norm_memLp_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : MemLp f 2 volume) (m : ℕ)
    (hm : MemLp (fun x => (x ^ m) • f x) 2 volume) :
    MemLp (fun x => (1 + |x|) ^ m * ‖f x‖) 2 volume := by
  have hsum := (hf.norm.add hm.norm).const_mul ((2 : ℝ) ^ (m - 1))
  apply hsum.mono'
    (((continuous_const.add continuous_abs).pow m).aestronglyMeasurable.mul hf.aestronglyMeasurable.norm)
  exact Eventually.of_forall fun x => by
    change ‖(1 + |x|) ^ m * ‖f x‖‖ ≤ (2 : ℝ) ^ (m - 1) * (‖f x‖ + ‖(x ^ m) • f x‖)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)), norm_smul,
      Real.norm_eq_abs, abs_pow]
    have hp := add_pow_le (show (0 : ℝ) ≤ 1 by norm_num) (abs_nonneg x) m
    simp only [one_pow] at hp
    calc
      (1 + |x|) ^ m * ‖f x‖ ≤ ((2 : ℝ) ^ (m - 1) * (1 + |x| ^ m)) * ‖f x‖ :=
        mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      _ = _ := by ring

/-- One additional polynomial square-integrable moment gives the requested
weighted integrability, for any real normed target space. -/
theorem integrable_weighted_of_memLp_two_moment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : MemLp f 2 volume) (r : ℕ)
    (hm : MemLp (fun x => (x ^ (r + 1)) • f x) 2 volume) :
    Integrable (fun x => (1 + |x|) ^ r • f x) volume := by
  have hg := weighted_norm_memLp_two hf (r + 1) hm
  have hprod : MemLp (fun x => inverseLinearWeight x * ((1 + |x|) ^ (r + 1) * ‖f x‖)) 1 volume :=
    inverseLinearWeight_memLp_two.fun_mul hg
  have hi : Integrable (fun x => (1 + |x|) ^ r * ‖f x‖) volume := by
    apply (memLp_one_iff_integrable.mp hprod).congr
    exact Eventually.of_forall fun x => by
      dsimp only
      rw [← mul_assoc, inverseLinearWeight_cancel]
  have hmeas : AEStronglyMeasurable (fun x => (1 + |x|) ^ r • f x) volume :=
    (((continuous_const.add continuous_abs).pow r).aestronglyMeasurable.smul hf.aestronglyMeasurable)
  apply (integrable_norm_iff hmeas).mp
  have he : (fun x => ‖(1 + |x|) ^ r • f x‖) = fun x => (1 + |x|) ^ r * ‖f x‖ := by
    funext x
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [he]
  exact hi

theorem weighted_l1_bound_of_memLp_two_moment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : MemLp f 2 volume) (r : ℕ)
    (hm : MemLp (fun x => (x ^ (r + 1)) • f x) 2 volume) :
    (∫ x : ℝ, (1 + |x|) ^ r * ‖f x‖) ≤ Real.sqrt Real.pi *
      Real.sqrt (∫ x : ℝ, ((1 + |x|) ^ (r + 1) * ‖f x‖) ^ 2) := by
  have hg := weighted_norm_memLp_two hf (r + 1) hm
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg
    (by norm_num [Real.holderConjugate_iff] : (2 : ℝ).HolderConjugate 2)
    (Eventually.of_forall fun x => (inverseLinearWeight_pos x).le)
    (Eventually.of_forall fun x => show 0 ≤ (1 + |x|) ^ (r + 1) * ‖f x‖ by positivity)
    (by simpa only [ENNReal.ofReal_ofNat] using inverseLinearWeight_memLp_two)
    (by simpa only [ENNReal.ofReal_ofNat] using hg)
  have he : (fun x : ℝ => inverseLinearWeight x * ((1 + |x|) ^ (r + 1) * ‖f x‖)) =
      fun x => (1 + |x|) ^ r * ‖f x‖ := by
    funext x
    rw [← mul_assoc, inverseLinearWeight_cancel]
  rw [he] at hh
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt inverseLinearWeight_sq_integral_le)
    (Real.sqrt_nonneg _))

/-- If every monomial-weighted version of a kernel is in `L²`, then it has
every polynomial absolute `L¹` moment required by the Wiener algebra. -/
theorem all_weighted_integrable_of_all_memLp_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (h : ∀ r : ℕ, MemLp (fun x => (x ^ r) • f x) 2 volume) :
    ∀ r : ℕ, Integrable (fun x => (1 + |x|) ^ r • f x) volume := by
  have hf : MemLp f 2 volume := by simpa only [pow_zero, one_smul] using h 0
  exact fun r => integrable_weighted_of_memLp_two_moment hf r (h (r + 1))

end BGK

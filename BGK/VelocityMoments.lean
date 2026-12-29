module

public import BGK.Maxwellian
public import BGK.Transport

/-! # Velocity moment consequences of the actual weighted-mass hypothesis -/

@[expose] public noncomputable section

namespace BGK

open MeasureTheory

theorem coordinate_square_le_squaredSpeed {n : ℕ} (ξ : Velocity n) (i : Fin (n + 1)) :
    (ξ i) ^ 2 ≤ squaredSpeed ξ := by
  exact Finset.single_le_sum (fun j _ => sq_nonneg (ξ j)) (Finset.mem_univ i)

theorem squaredSpeed_le_velocityWeight {n : ℕ} (ξ : Velocity n) :
    squaredSpeed ξ ≤ velocityWeight ξ := by
  unfold velocityWeight
  nlinarith [Real.sqrt_nonneg (squaredSpeed ξ), Real.sq_sqrt (squaredSpeed_nonneg ξ)]

theorem centered_coordinate_square_le_weight {n : ℕ} (ξ : Velocity n) (i : Fin (n + 1)) (u : ℝ) :
    (ξ i - u) ^ 2 ≤ 2 * (1 + u ^ 2) * velocityWeight ξ := by
  have hweight := squaredSpeed_le_velocityWeight ξ
  have hcoord := coordinate_square_le_squaredSpeed ξ i
  have hu := mul_le_mul_of_nonneg_left (velocityWeight_ge_one ξ) (sq_nonneg u)
  nlinarith [sq_nonneg (ξ i + u)]

theorem abs_coordinate_le_twice_velocityWeight {n : ℕ} (ξ : Velocity n) (i : Fin (n + 1)) :
    |ξ i| ≤ 2 * velocityWeight ξ := by
  have hsq := centered_coordinate_square_le_weight ξ i 0
  have hW := velocityWeight_ge_one ξ
  simp only [sub_zero, sq, zero_mul, add_zero, mul_one] at hsq
  nlinarith [sq_nonneg (|ξ i| - 1), sq_abs (ξ i)]

theorem finiteWeightedMass.coordinate_second_integrable {n : ℕ} {g : Velocity n → ℝ}
    (hg : finiteWeightedMass g) (i : Fin (n + 1)) (u : ℝ) :
    Integrable (fun ξ => (ξ i - u) ^ 2 * g ξ) (velocityMeasure n) := by
  have hm : Measurable (fun ξ : Velocity n => (ξ i - u) ^ 2 * g ξ) :=
    (((continuous_apply i).sub continuous_const).pow 2).measurable.mul hg.1
  apply (hg.2.const_mul (2 * (1 + u ^ 2))).mono' hm.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro ξ
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (2 * (1 + u ^ 2) * velocityWeight ξ) * |g ξ| :=
      mul_le_mul_of_nonneg_right (centered_coordinate_square_le_weight ξ i u) (abs_nonneg _)
    _ = _ := by ring

theorem finiteWeightedMass.coordinate_first_integrable {n : ℕ} {g : Velocity n → ℝ}
    (hg : finiteWeightedMass g) (i : Fin (n + 1)) :
    Integrable (fun ξ => ξ i * g ξ) (velocityMeasure n) := by
  have hm : Measurable (fun ξ : Velocity n => ξ i * g ξ) := by
    simpa only [Pi.mul_def] using (measurable_pi_apply i).mul hg.1
  apply (hg.2.const_mul 2).mono' hm.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro ξ
  rw [Real.norm_eq_abs, abs_mul]
  have hcoord := abs_coordinate_le_twice_velocityWeight ξ i
  calc
    _ ≤ (2 * velocityWeight ξ) * |g ξ| := mul_le_mul_of_nonneg_right hcoord (abs_nonneg _)
    _ = _ := by ring

theorem centered_coordinate_second_moment {n : ℕ} {g : Velocity n → ℝ}
    (hg : finiteWeightedMass g) (hρ : 0 < density g) (i : Fin (n + 1)) :
    (∫ ξ, (ξ i - meanVelocity g i) ^ 2 * g ξ ∂velocityMeasure n) =
      (∫ ξ, (ξ i) ^ 2 * g ξ ∂velocityMeasure n) - (meanVelocity g i) ^ 2 * density g := by
  have hsecond : Integrable (fun ξ => (ξ i) ^ 2 * g ξ) (velocityMeasure n) := by
    simpa only [sub_zero] using hg.coordinate_second_integrable i 0
  have hfirst := hg.coordinate_first_integrable i
  have heq : (fun ξ => (ξ i - meanVelocity g i) ^ 2 * g ξ) =
      (fun ξ => (ξ i) ^ 2 * g ξ - (2 * meanVelocity g i) * (ξ i * g ξ) +
        (meanVelocity g i) ^ 2 * g ξ) := by funext ξ; ring
  have hpartial : Integrable (fun ξ => (ξ i) ^ 2 * g ξ -
      (2 * meanVelocity g i) * (ξ i * g ξ)) (velocityMeasure n) := by
    simpa only [Pi.sub_def] using hsecond.sub (hfirst.const_mul (2 * meanVelocity g i))
  rw [heq, integral_add hpartial (hg.integrable.const_mul _),
    integral_sub hsecond (hfirst.const_mul _), integral_const_mul, integral_const_mul]
  have hmean : meanVelocity g i * density g = ∫ ξ, ξ i * g ξ ∂velocityMeasure n := by
    exact div_mul_cancel₀ _ hρ.ne'
  change _ = _ - meanVelocity g i ^ 2 * (∫ ξ, g ξ ∂velocityMeasure n)
  dsimp [density] at hmean
  rw [← hmean]
  ring

theorem centered_coordinate_second_moment_le {n : ℕ} {g : Velocity n → ℝ}
    (hg : finiteWeightedMass g) (hρ : 0 < density g) (i : Fin (n + 1)) :
    (∫ ξ, (ξ i - meanVelocity g i) ^ 2 * g ξ ∂velocityMeasure n) ≤
      ∫ ξ, (ξ i) ^ 2 * g ξ ∂velocityMeasure n := by
  rw [centered_coordinate_second_moment hg hρ]
  exact sub_le_self _ (mul_nonneg (sq_nonneg _) hρ.le)

end BGK

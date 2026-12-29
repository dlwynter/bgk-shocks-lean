module

public import BGK.GaussianTails
public import BGK.Transport
public import BGK.VelocityMoments

/-! # Gaussian weighted mass and continuity of density in weighted L1 -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter
open scoped Topology

theorem continuous_velocityWeight {n : ℕ} : Continuous (@velocityWeight n) :=
  (continuous_const.add continuous_squaredSpeed.sqrt).pow 2

theorem quadratic_weight_gaussian_bound {c : ℝ} (hc : 0 < c) (s : ℝ) :
    (1 + s) ^ 2 * Real.exp (-c * s ^ 2) ≤
      (2 * (1 + 2 / c)) * Real.exp (-(c / 2) * s ^ 2) := by
  have hweight : (1 + s) ^ 2 ≤ 2 * (1 + s ^ 2) := by nlinarith [sq_nonneg (s - 1)]
  have hbase := one_add_square_le_exp (show 0 < c / 2 by positivity) s
  rw [show 1 + 1 / (c / 2) = 1 + 2 / c by ring] at hbase
  calc
    _ ≤ (2 * ((1 + 2 / c) * Real.exp ((c / 2) * s ^ 2))) * Real.exp (-c * s ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      linarith
    _ = _ := by
      rw [mul_assoc, mul_assoc, ← Real.exp_add,
        show c / 2 * s ^ 2 + -c * s ^ 2 = -(c / 2) * s ^ 2 by ring]
      ring

theorem weighted_gaussian_integrable {n : ℕ} {c : ℝ} (hc : 0 < c) :
    Integrable (fun ξ : Velocity n => velocityWeight ξ * Real.exp (-c * squaredSpeed ξ))
      (velocityMeasure n) := by
  have hG : Integrable (fun ξ : Velocity n => Real.exp (-(c / 2) * squaredSpeed ξ))
      (velocityMeasure n) := by
    simpa only [sub_zero] using gaussian_integrable (show 0 < c / 2 by positivity) (0 : Velocity n)
  have hmeas : Measurable (fun ξ : Velocity n => velocityWeight ξ * Real.exp (-c * squaredSpeed ξ)) :=
    continuous_velocityWeight.measurable.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_squaredSpeed)).measurable
  apply (hG.const_mul (2 * (1 + 2 / c))).mono_nonneg hmeas.aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun ξ =>
      mul_nonneg (le_trans (by norm_num) (velocityWeight_ge_one ξ)) (Real.exp_pos _).le)
  · apply Filter.Eventually.of_forall
    intro ξ
    have h := quadratic_weight_gaussian_bound hc (Real.sqrt (squaredSpeed ξ))
    simpa only [velocityWeight, Real.sq_sqrt (squaredSpeed_nonneg ξ)] using h

theorem maxwellian_global_gaussian_bound {n : ℕ} {ρ T : ℝ}
    (hρ : 0 ≤ ρ) (hT : 0 < T) (u ξ : Velocity n) :
    maxwellian ρ u T ξ ≤
      (ρ / Real.sqrt (2 * Real.pi * T) ^ (n + 1) * Real.exp (squaredSpeed u / (2 * T))) *
        Real.exp (-(1 / (4 * T)) * squaredSpeed ξ) := by
  have hshift := squaredSpeed_shift_lower ξ u
  have hexp : Real.exp (-squaredSpeed (ξ - u) / (2 * T)) ≤
      Real.exp (squaredSpeed u / (2 * T)) * Real.exp (-(1 / (4 * T)) * squaredSpeed ξ) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := div_le_div_of_nonneg_right (neg_le_neg hshift) (show 0 ≤ 2 * T by positivity)
    convert h using 1
    ring
  unfold maxwellian
  have h := mul_le_mul_of_nonneg_left hexp
    (show 0 ≤ ρ / Real.sqrt (2 * Real.pi * T) ^ (n + 1) by positivity)
  simpa only [mul_assoc] using h

theorem maxwellian_finiteWeightedMass {n : ℕ} {ρ T : ℝ}
    (hρ : 0 < ρ) (hT : 0 < T) (u : Velocity n) : finiteWeightedMass (maxwellian ρ u T) := by
  refine ⟨(continuous_maxwellian ρ u T).measurable, ?_⟩
  have hmeas : Measurable (fun ξ : Velocity n => velocityWeight ξ * |maxwellian ρ u T ξ|) :=
    continuous_velocityWeight.measurable.mul (continuous_maxwellian ρ u T).abs.measurable
  have hdom := (weighted_gaussian_integrable (n := n) (show 0 < 1 / (4 * T) by positivity)).const_mul
    (ρ / Real.sqrt (2 * Real.pi * T) ^ (n + 1) * Real.exp (squaredSpeed u / (2 * T)))
  apply hdom.mono_nonneg hmeas.aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun ξ => mul_nonneg
      (le_trans (by norm_num) (velocityWeight_ge_one ξ)) (abs_nonneg _))
  · apply Filter.Eventually.of_forall
    intro ξ
    rw [abs_of_pos (maxwellian_pos hρ hT u ξ)]
    have h := mul_le_mul_of_nonneg_left (maxwellian_global_gaussian_bound hρ.le hT u ξ)
      (le_trans (by norm_num) (velocityWeight_ge_one ξ))
    convert h using 1
    ring

theorem finiteWeightedMass.sub {n : ℕ} {f g : Velocity n → ℝ}
    (hf : finiteWeightedMass f) (hg : finiteWeightedMass g) :
    finiteWeightedMass (fun ξ => f ξ - g ξ) := by
  have hm : Measurable (fun ξ => f ξ - g ξ) := by
    simpa only [Pi.sub_def] using hf.1.sub hg.1
  refine ⟨hm, ?_⟩
  have habs : Measurable (fun ξ => |f ξ - g ξ|) := hm.norm
  have hmeas : Measurable (fun ξ => velocityWeight ξ * |f ξ - g ξ|) :=
    continuous_velocityWeight.measurable.mul habs
  apply (hf.2.add hg.2).mono_nonneg hmeas.aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun ξ => mul_nonneg
      (le_trans (by norm_num) (velocityWeight_ge_one ξ)) (abs_nonneg _))
  · apply Filter.Eventually.of_forall
    intro ξ
    have h := mul_le_mul_of_nonneg_left (abs_sub (f ξ) (g ξ))
      (le_trans (by norm_num) (velocityWeight_ge_one ξ))
    simpa only [Pi.add_apply, mul_add] using h

theorem density_difference_le_weightedL1Distance {n : ℕ} {f g : Velocity n → ℝ}
    (hf : finiteWeightedMass f) (hg : finiteWeightedMass g) :
    |density f - density g| ≤ weightedL1Distance f g := by
  have hd := hf.sub hg
  calc
    _ = |∫ ξ, f ξ - g ξ ∂velocityMeasure n| := by
      rw [integral_sub hf.integrable hg.integrable]
      rfl
    _ ≤ ∫ ξ, |f ξ - g ξ| ∂velocityMeasure n := abs_integral_le_integral_abs
    _ ≤ weightedL1Distance f g := by
      apply integral_mono_ae hd.integrable.abs hd.2
      apply Filter.Eventually.of_forall
      intro ξ
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (velocityWeight_ge_one ξ) (abs_nonneg (f ξ - g ξ))

theorem tendsto_density_of_weightedL1Distance {α : Type*} {n : ℕ}
    {f : α → Velocity n → ℝ} {g : Velocity n → ℝ} {l : Filter α}
    (hf : ∀ x, finiteWeightedMass (f x)) (hg : finiteWeightedMass g)
    (hlim : Tendsto (fun x => weightedL1Distance (f x) g) l (𝓝 0)) :
    Tendsto (fun x => density (f x)) l (𝓝 (density g)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.norm_eq_abs] using squeeze_zero (fun x => abs_nonneg (density (f x) - density g))
    (fun x => density_difference_le_weightedL1Distance (hf x) hg) hlim

def weightedMass {n : ℕ} (f : Velocity n → ℝ) : ℝ :=
  ∫ ξ, velocityWeight ξ * |f ξ| ∂velocityMeasure n

theorem weightedMass_difference_le_weightedL1Distance {n : ℕ} {f g : Velocity n → ℝ}
    (hf : finiteWeightedMass f) (hg : finiteWeightedMass g) :
    |weightedMass f - weightedMass g| ≤ weightedL1Distance f g := by
  have hint : Integrable (fun ξ => velocityWeight ξ * |f ξ| - velocityWeight ξ * |g ξ|)
      (velocityMeasure n) := by simpa only [Pi.sub_def] using hf.2.sub hg.2
  calc
    _ = |∫ ξ, velocityWeight ξ * |f ξ| - velocityWeight ξ * |g ξ| ∂velocityMeasure n| := by
      rw [integral_sub hf.2 hg.2]
      rfl
    _ ≤ ∫ ξ, abs (velocityWeight ξ * |f ξ| - velocityWeight ξ * |g ξ|) ∂velocityMeasure n :=
      abs_integral_le_integral_abs
    _ ≤ weightedL1Distance f g := by
      apply integral_mono_ae hint.abs (hf.sub hg).2
      apply Filter.Eventually.of_forall
      intro ξ
      change abs (velocityWeight ξ * |f ξ| - velocityWeight ξ * |g ξ|) ≤
        velocityWeight ξ * |f ξ - g ξ|
      have hw : 0 ≤ velocityWeight ξ := (by norm_num : (0 : ℝ) ≤ 1).trans (velocityWeight_ge_one ξ)
      rw [← mul_sub, abs_mul, abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub (f ξ) (g ξ)) hw

theorem tendsto_weightedMass_of_weightedL1Distance {α : Type*} {n : ℕ}
    {f : α → Velocity n → ℝ} {g : Velocity n → ℝ} {l : Filter α}
    (hf : ∀ x, finiteWeightedMass (f x)) (hg : finiteWeightedMass g)
    (hlim : Tendsto (fun x => weightedL1Distance (f x) g) l (𝓝 0)) :
    Tendsto (fun x => weightedMass (f x)) l (𝓝 (weightedMass g)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.norm_eq_abs] using squeeze_zero
    (fun x => abs_nonneg (weightedMass (f x) - weightedMass g))
    (fun x => weightedMass_difference_le_weightedL1Distance (hf x) hg) hlim

theorem finiteWeightedMass.coordinate_moment_bound {n : ℕ} {f : Velocity n → ℝ}
    (hf : finiteWeightedMass f) (i : Fin (n + 1)) :
    |∫ ξ, ξ i * f ξ ∂velocityMeasure n| ≤ 2 * weightedMass f := by
  calc
    _ ≤ ∫ ξ, |ξ i * f ξ| ∂velocityMeasure n := abs_integral_le_integral_abs
    _ ≤ ∫ ξ, 2 * (velocityWeight ξ * |f ξ|) ∂velocityMeasure n := by
      apply integral_mono_ae (hf.coordinate_first_integrable i).abs (hf.2.const_mul 2)
      apply Filter.Eventually.of_forall
      intro ξ
      change |ξ i * f ξ| ≤ 2 * (velocityWeight ξ * |f ξ|)
      rw [abs_mul]
      have h := mul_le_mul_of_nonneg_right (abs_coordinate_le_twice_velocityWeight ξ i) (abs_nonneg (f ξ))
      simpa only [mul_assoc] using h
    _ = _ := integral_const_mul _ _

theorem finiteWeightedMass.raw_energy_integrable {n : ℕ} {f : Velocity n → ℝ}
    (hf : finiteWeightedMass f) :
    Integrable (fun ξ => squaredSpeed ξ * f ξ) (velocityMeasure n) := by
  have hm : Measurable (fun ξ => squaredSpeed ξ * f ξ) := continuous_squaredSpeed.measurable.mul hf.1
  apply hf.2.mono' hm.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro ξ
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (squaredSpeed_nonneg ξ)]
  exact mul_le_mul_of_nonneg_right (squaredSpeed_le_velocityWeight ξ) (abs_nonneg _)

theorem finiteWeightedMass.raw_energy_bound {n : ℕ} {f : Velocity n → ℝ}
    (hf : finiteWeightedMass f) :
    (∫ ξ, squaredSpeed ξ * f ξ ∂velocityMeasure n) ≤ weightedMass f := by
  apply integral_mono_ae hf.raw_energy_integrable hf.2
  apply Filter.Eventually.of_forall
  intro ξ
  exact (mul_le_mul_of_nonneg_left (le_abs_self (f ξ)) (squaredSpeed_nonneg ξ)).trans
    (mul_le_mul_of_nonneg_right (squaredSpeed_le_velocityWeight ξ) (abs_nonneg _))

end BGK

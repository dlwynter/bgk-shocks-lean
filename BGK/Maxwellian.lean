module

public import BGK.Model
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Maxwellian normalization

These results concern the actual product-Lebesgue Maxwellian in `BGK.Model`,
in every positive integer dimension. Integrability is proved separately from
the integral formula, so normalization does not rely on the convention for
nonintegrable Bochner integrals.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory

theorem squaredSpeed_nonneg {n : ℕ} (ξ : Velocity n) : 0 ≤ squaredSpeed ξ := by
  exact Finset.sum_nonneg (fun i _ => sq_nonneg (ξ i))

theorem continuous_squaredSpeed {n : ℕ} : Continuous (@squaredSpeed n) := by
  unfold squaredSpeed
  fun_prop

theorem continuous_maxwellian {n : ℕ} (ρ : ℝ) (u : Velocity n) (T : ℝ) :
    Continuous (maxwellian ρ u T) := by
  unfold maxwellian
  exact continuous_const.mul (Real.continuous_exp.comp
    ((continuous_squaredSpeed.comp (continuous_id.sub continuous_const)).neg.div_const _))

theorem shifted_gaussian_integrable {T : ℝ} (hT : 0 < T) (u : ℝ) :
    Integrable (fun x : ℝ => Real.exp (-(x - u) ^ 2 / (2 * T))) := by
  have h := (integrable_exp_neg_mul_sq (show 0 < 1 / (2 * T) by positivity)).comp_sub_right u
  convert h using 1
  ext x
  congr 1
  ring

theorem shifted_gaussian_integral (T u : ℝ) :
    (∫ x : ℝ, Real.exp (-(x - u) ^ 2 / (2 * T))) = Real.sqrt (2 * Real.pi * T) := by
  calc
    _ = ∫ x : ℝ, Real.exp (-(1 / (2 * T)) * (x - u) ^ 2) := by
      congr 1; ext x; congr 1; ring
    _ = ∫ x : ℝ, Real.exp (-(1 / (2 * T)) * x ^ 2) :=
      integral_sub_right_eq_self (fun x : ℝ => Real.exp (-(1 / (2 * T)) * x ^ 2)) u
    _ = _ := by
      rw [integral_gaussian]
      congr 1
      simp [div_eq_mul_inv, mul_comm, mul_left_comm]

theorem maxwellian_eq_product {n : ℕ} (ρ : ℝ) (u : Velocity n) (T : ℝ)
    (ξ : Velocity n) :
    maxwellian ρ u T ξ = ρ / (Real.sqrt (2 * Real.pi * T)) ^ (n + 1) *
      ∏ i, Real.exp (-(ξ i - u i) ^ 2 / (2 * T)) := by
  unfold maxwellian squaredSpeed
  rw [← Real.exp_sum]
  congr 2
  simp only [Pi.sub_apply]
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

theorem maxwellian_integrable {n : ℕ} (ρ : ℝ) (u : Velocity n) {T : ℝ}
    (hT : 0 < T) : Integrable (maxwellian ρ u T) (velocityMeasure n) := by
  have h := Integrable.fintype_prod (fun i : Fin (n + 1) => shifted_gaussian_integrable hT (u i))
  simpa only [show maxwellian ρ u T = fun ξ => ρ / (Real.sqrt (2 * Real.pi * T)) ^ (n + 1) *
      ∏ i, Real.exp (-(ξ i - u i) ^ 2 / (2 * T)) from funext (maxwellian_eq_product ρ u T),
    velocityMeasure] using
    h.const_mul (ρ / (Real.sqrt (2 * Real.pi * T)) ^ (n + 1))

theorem maxwellian_mass {n : ℕ} (ρ : ℝ) (u : Velocity n) {T : ℝ} (hT : 0 < T) :
    density (maxwellian ρ u T) = ρ := by
  have hs : Real.sqrt (2 * Real.pi * T) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  have hprod := integral_fintype_prod_eq_prod
    (μ := fun _ : Fin (n + 1) => (volume : Measure ℝ))
    (fun (i : Fin (n + 1)) (x : ℝ) => Real.exp (-(x - u i) ^ 2 / (2 * T)))
  simp only [shifted_gaussian_integral, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  simp only [density, maxwellian_eq_product, velocityMeasure, integral_const_mul]
  rw [hprod]
  exact div_mul_cancel₀ ρ (pow_ne_zero _ hs)

end BGK

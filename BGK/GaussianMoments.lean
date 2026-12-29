module

public import BGK.Maxwellian
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Exact Gaussian moments for the kinetic weak-shock reduction

Polynomial integrability and the Gaussian moment recurrence are proved by
integration by parts over the real line. The multidimensional formula uses
the actual product Lebesgue velocity measure of the BGK model.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory

def gaussianKernel (T x : ℝ) : ℝ := Real.exp (-(1 / (2 * T)) * x ^ 2)

def gaussianMoment (T : ℝ) (k : ℕ) : ℝ := ∫ x : ℝ, x ^ k * gaussianKernel T x

theorem gaussianKernel_eq (T x : ℝ) :
    gaussianKernel T x = Real.exp (-x ^ 2 / (2 * T)) := by
  unfold gaussianKernel
  congr 1
  ring

theorem gaussian_polynomial_integrable {T : ℝ} (hT : 0 < T) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * gaussianKernel T x) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq
    (show 0 < 1 / (2 * T) by positivity)
    (show (-1 : ℝ) < (k : ℝ) from lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg k))
  simpa only [Real.rpow_natCast, gaussianKernel] using h

theorem gaussianMoment_zero (T : ℝ) :
    gaussianMoment T 0 = Real.sqrt (2 * Real.pi * T) := by
  unfold gaussianMoment
  simp only [pow_zero, one_mul, gaussianKernel_eq]
  simpa only [sub_zero] using shifted_gaussian_integral T 0

theorem hasDerivAt_gaussianKernel (T x : ℝ) :
    HasDerivAt (gaussianKernel T) (-x / T * gaussianKernel T x) x := by
  have h := (((hasDerivAt_id x).pow 2).const_mul (-(1 / (2 * T)))).exp
  convert h using 1
  · rfl
  · simp only [gaussianKernel, Pi.pow_apply, id_eq, Nat.cast_ofNat, mul_one]
    ring

theorem gaussianMoment_one {T : ℝ} (hT : 0 < T) : gaussianMoment T 1 = 0 := by
  have hD : ∀ x, HasDerivAt (gaussianKernel T)
      ((-1 / T) * (x ^ 1 * gaussianKernel T x)) x := by
    intro x
    convert hasDerivAt_gaussianKernel T x using 1 ; ring
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hD
    ((gaussian_polynomial_integrable hT 1).const_mul (-1 / T))
    (by simpa only [pow_zero, one_mul] using gaussian_polynomial_integrable hT 0)
  rw [integral_const_mul] at h
  change (-1 / T) * gaussianMoment T 1 = 0 at h
  exact (mul_eq_zero.mp h).resolve_left (div_ne_zero (by norm_num) hT.ne')

/-- Gaussian moments satisfy the exact integration-by-parts recurrence. -/
theorem gaussianMoment_recurrence {T : ℝ} (hT : 0 < T) (k : ℕ) :
    gaussianMoment T (k + 2) = (k + 1 : ℕ) * T * gaussianMoment T k := by
  have hD : ∀ x : ℝ, HasDerivAt (fun x => x ^ (k + 1) * gaussianKernel T x)
      ((k + 1 : ℕ) * (x ^ k * gaussianKernel T x) -
        (1 / T) * (x ^ (k + 2) * gaussianKernel T x)) x := by
    intro x
    have h := ((hasDerivAt_id x).pow (k + 1)).mul (hasDerivAt_gaussianKernel T x)
    convert h using 1
    · rfl
    · simp only [Nat.add_sub_cancel, Pi.pow_apply, id_eq, mul_one, pow_succ]
      ring
  have hI := integral_eq_zero_of_hasDerivAt_of_integrable hD
    (((gaussian_polynomial_integrable hT k).const_mul (k + 1 : ℕ)).sub
      ((gaussian_polynomial_integrable hT (k + 2)).const_mul (1 / T)))
    (gaussian_polynomial_integrable hT (k + 1))
  rw [integral_sub
    ((gaussian_polynomial_integrable hT k).const_mul (k + 1 : ℕ))
    ((gaussian_polynomial_integrable hT (k + 2)).const_mul (1 / T)),
    integral_const_mul, integral_const_mul] at hI
  change (k + 1 : ℕ) * gaussianMoment T k - (1 / T) * gaussianMoment T (k + 2) = 0 at hI
  field_simp at hI
  nlinarith

theorem gaussianMoment_two {T : ℝ} (hT : 0 < T) :
    gaussianMoment T 2 = T * Real.sqrt (2 * Real.pi * T) := by
  simpa only [Nat.zero_add, Nat.cast_one, one_mul, gaussianMoment_zero] using
    gaussianMoment_recurrence hT 0

theorem gaussianMoment_three {T : ℝ} (hT : 0 < T) : gaussianMoment T 3 = 0 := by
  simpa only [gaussianMoment_one hT, mul_zero] using gaussianMoment_recurrence hT 1

theorem gaussianMoment_four {T : ℝ} (hT : 0 < T) :
    gaussianMoment T 4 = 3 * T ^ 2 * Real.sqrt (2 * Real.pi * T) := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, gaussianMoment_recurrence hT 2, gaussianMoment_two hT]
  norm_num
  ring

theorem shifted_gaussian_polynomial_integrable {T : ℝ} (hT : 0 < T) (k : ℕ) (u : ℝ) :
    Integrable (fun x : ℝ => (x - u) ^ k * gaussianKernel T (x - u)) :=
  (gaussian_polynomial_integrable hT k).comp_sub_right u

theorem shifted_gaussian_moment (T : ℝ) (k : ℕ) (u : ℝ) :
    (∫ x : ℝ, (x - u) ^ k * gaussianKernel T (x - u)) = gaussianMoment T k :=
  integral_sub_right_eq_self (fun x : ℝ => x ^ k * gaussianKernel T x) u

theorem maxwellian_eq_gaussian_product {n : ℕ} (ρ : ℝ) (u : Velocity n) (T : ℝ)
    (ξ : Velocity n) :
    maxwellian ρ u T ξ = ρ / Real.sqrt (2 * Real.pi * T) ^ (n + 1) *
      ∏ i, gaussianKernel T (ξ i - u i) := by
  simp only [gaussianKernel_eq, maxwellian_eq_product]

/-- All centered polynomial velocity moments are integrable. -/
theorem maxwellian_monomial_integrable {n : ℕ} (ρ : ℝ) (u : Velocity n) {T : ℝ}
    (hT : 0 < T) (k : Fin (n + 1) → ℕ) :
    Integrable (fun ξ : Velocity n => (∏ i, (ξ i - u i) ^ k i) * maxwellian ρ u T ξ)
      (velocityMeasure n) := by
  have h := (Integrable.fintype_prod (fun i => shifted_gaussian_polynomial_integrable hT (k i) (u i))).const_mul
    (ρ / Real.sqrt (2 * Real.pi * T) ^ (n + 1))
  convert h using 1
  · ext ξ
    rw [maxwellian_eq_gaussian_product, Finset.prod_mul_distrib]
    ring
  · rfl

/-- The actual BGK Maxwellian has the product Gaussian moment formula. -/
theorem maxwellian_monomial_integral {n : ℕ} (ρ : ℝ) (u : Velocity n) (T : ℝ)
    (k : Fin (n + 1) → ℕ) :
    (∫ ξ : Velocity n, (∏ i, (ξ i - u i) ^ k i) * maxwellian ρ u T ξ ∂velocityMeasure n) =
      ρ / Real.sqrt (2 * Real.pi * T) ^ (n + 1) * ∏ i, gaussianMoment T (k i) := by
  have he : (fun ξ : Velocity n => (∏ i, (ξ i - u i) ^ k i) * maxwellian ρ u T ξ) =
      fun ξ => ρ / Real.sqrt (2 * Real.pi * T) ^ (n + 1) *
        ∏ i, ((ξ i - u i) ^ k i * gaussianKernel T (ξ i - u i)) := by
    funext ξ
    rw [maxwellian_eq_gaussian_product, Finset.prod_mul_distrib]
    ring
  have hprod := integral_fintype_prod_eq_prod
    (μ := fun _ : Fin (n + 1) => (volume : Measure ℝ))
    (fun (i : Fin (n + 1)) (x : ℝ) => (x - u i) ^ k i * gaussianKernel T (x - u i))
  simp only [shifted_gaussian_moment] at hprod
  rw [he, integral_const_mul, velocityMeasure, hprod]

theorem product_single_power {n : ℕ} (ξ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (k : ℕ) :
    (∏ j, ξ j ^ (if j = i then k else 0)) = ξ i ^ k := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [ite_true]
  have h : (∏ j ∈ Finset.univ.erase i, ξ j ^ (if j = i then k else 0)) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    rw [ite_eq_right (Finset.mem_erase.mp hj).1, pow_zero]
  rw [h, mul_one]

theorem product_single_constant {n : ℕ} (i : Fin (n + 1)) (A B : ℝ) :
    (∏ j : Fin (n + 1), if j = i then A else B) = A * B ^ n := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [ite_true]
  congr 1
  calc
    (∏ j ∈ Finset.univ.erase i, if j = i then A else B) =
        ∏ _j ∈ Finset.univ.erase i, B := by
      apply Finset.prod_congr rfl
      intro j hj
      exact ite_eq_right (Finset.mem_erase.mp hj).1
    _ = B ^ n := by simp

theorem maxwellian_centered_power_integrable {n : ℕ} (ρ : ℝ) (u : Velocity n) {T : ℝ}
    (hT : 0 < T) (i : Fin (n + 1)) (k : ℕ) :
    Integrable (fun ξ : Velocity n => (ξ i - u i) ^ k * maxwellian ρ u T ξ)
      (velocityMeasure n) := by
  simpa only [product_single_power] using
    maxwellian_monomial_integrable ρ u hT (fun j => if j = i then k else 0)

theorem maxwellian_centered_power_integral {n : ℕ} (ρ : ℝ) (u : Velocity n) {T : ℝ}
    (hT : 0 < T) (i : Fin (n + 1)) (k : ℕ) :
    (∫ ξ : Velocity n, (ξ i - u i) ^ k * maxwellian ρ u T ξ ∂velocityMeasure n) =
      ρ * gaussianMoment T k / Real.sqrt (2 * Real.pi * T) := by
  have h := maxwellian_monomial_integral ρ u T (fun j => if j = i then k else 0)
  simp only [product_single_power] at h
  have hp : (∏ j : Fin (n + 1), gaussianMoment T (if j = i then k else 0)) =
      gaussianMoment T k * Real.sqrt (2 * Real.pi * T) ^ n := by
    convert product_single_constant i (gaussianMoment T k) (Real.sqrt (2 * Real.pi * T)) using 1
    apply Finset.prod_congr rfl
    intro j _
    split_ifs <;> simp only [gaussianMoment_zero]
  rw [h, hp, pow_succ]
  have hs : Real.sqrt (2 * Real.pi * T) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  field_simp

theorem maxwellian_centered_first {n : ℕ} (ρ : ℝ) (u : Velocity n) {T : ℝ}
    (hT : 0 < T) (i : Fin (n + 1)) :
    (∫ ξ : Velocity n, (ξ i - u i) * maxwellian ρ u T ξ ∂velocityMeasure n) = 0 := by
  simpa only [pow_one, gaussianMoment_one hT, mul_zero, zero_div] using
    maxwellian_centered_power_integral ρ u hT i 1

theorem maxwellian_centered_second {n : ℕ} (ρ : ℝ) (u : Velocity n) {T : ℝ}
    (hT : 0 < T) (i : Fin (n + 1)) :
    (∫ ξ : Velocity n, (ξ i - u i) ^ 2 * maxwellian ρ u T ξ ∂velocityMeasure n) = ρ * T := by
  rw [maxwellian_centered_power_integral ρ u hT i 2, gaussianMoment_two hT]
  have hs : Real.sqrt (2 * Real.pi * T) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  field_simp

theorem maxwellian_centered_third {n : ℕ} (ρ : ℝ) (u : Velocity n) {T : ℝ}
    (hT : 0 < T) (i : Fin (n + 1)) :
    (∫ ξ : Velocity n, (ξ i - u i) ^ 3 * maxwellian ρ u T ξ ∂velocityMeasure n) = 0 := by
  rw [maxwellian_centered_power_integral ρ u hT i 3, gaussianMoment_three hT, mul_zero, zero_div]

theorem maxwellian_centered_fourth {n : ℕ} (ρ : ℝ) (u : Velocity n) {T : ℝ}
    (hT : 0 < T) (i : Fin (n + 1)) :
    (∫ ξ : Velocity n, (ξ i - u i) ^ 4 * maxwellian ρ u T ξ ∂velocityMeasure n) = 3 * ρ * T ^ 2 := by
  rw [maxwellian_centered_power_integral ρ u hT i 4, gaussianMoment_four hT]
  have hs : Real.sqrt (2 * Real.pi * T) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  field_simp

theorem product_two_powers {n : ℕ} (ξ : Fin (n + 1) → ℝ)
    (i j : Fin (n + 1)) (k l : ℕ) :
    (∏ t, ξ t ^ ((if t = i then k else 0) + (if t = j then l else 0))) =
      ξ i ^ k * ξ j ^ l := by
  simp_rw [pow_add]
  rw [Finset.prod_mul_distrib, product_single_power, product_single_power]

theorem maxwellian_centered_mixed_integrable {n : ℕ} (ρ : ℝ) (u : Velocity n) {T : ℝ}
    (hT : 0 < T) (i j : Fin (n + 1)) (k l : ℕ) :
    Integrable (fun ξ : Velocity n => ((ξ i - u i) ^ k * (ξ j - u j) ^ l) * maxwellian ρ u T ξ)
      (velocityMeasure n) := by
  simpa only [product_two_powers] using maxwellian_monomial_integrable ρ u hT
    (fun t => (if t = i then k else 0) + (if t = j then l else 0))

theorem maxwellian_centered_mixed_odd_zero {n : ℕ} (ρ : ℝ) (u : Velocity n) {T : ℝ}
    (hT : 0 < T) {i j : Fin (n + 1)} (hij : i ≠ j) (l : ℕ) :
    (∫ ξ : Velocity n, ((ξ i - u i) * (ξ j - u j) ^ l) * maxwellian ρ u T ξ ∂velocityMeasure n) = 0 := by
  have h := maxwellian_monomial_integral ρ u T
    (fun t => (if t = i then 1 else 0) + (if t = j then l else 0))
  simp only [product_two_powers, pow_one] at h
  rw [h]
  have hp : (∏ t : Fin (n + 1), gaussianMoment T
      ((if t = i then 1 else 0) + (if t = j then l else 0))) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simpa only [ite_true, ite_eq_right hij, add_zero] using gaussianMoment_one hT
  rw [hp, mul_zero]

/-- Every component of the centered Maxwellian heat flux vanishes. -/
theorem maxwellian_centered_heat_component {n : ℕ} (ρ : ℝ) (u : Velocity n) {T : ℝ}
    (hT : 0 < T) (i j : Fin (n + 1)) :
    (∫ ξ : Velocity n, ((ξ i - u i) * (ξ j - u j) ^ 2) * maxwellian ρ u T ξ ∂velocityMeasure n) = 0 := by
  by_cases hij : i = j
  · subst j
    convert maxwellian_centered_third ρ u hT i using 1
    congr 1
    ext ξ
    ring
  · exact maxwellian_centered_mixed_odd_zero ρ u hT hij 2

end BGK

module

public import BGK.GaussianBounds
public import BGK.MaxwellianEntropy

/-!
# Integrated Gaussian third-moment tails

All constants are explicit. Polynomial factors are absorbed into part of
the Gaussian exponent, and the remainder is integrated using the proved
Maxwellian normalization. Neither a third-moment integrability assumption nor
a positive lower temperature bound is used in the final tail theorem.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory

theorem gaussian_as_maxwellian {n : ℕ} {c : ℝ} (hc : 0 < c) (u ξ : Velocity n) :
    Real.exp (-c * squaredSpeed (ξ - u)) =
      maxwellian (Real.sqrt (Real.pi / c) ^ (n + 1)) u (1 / (2 * c)) ξ := by
  have hroot : Real.sqrt (Real.pi / c) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hscale : 2 * Real.pi * (1 / (2 * c)) = Real.pi / c := by ring
  unfold maxwellian
  rw [hscale, div_self (pow_ne_zero _ hroot), one_mul]
  congr 1
  field_simp

theorem gaussian_integrable {n : ℕ} {c : ℝ} (hc : 0 < c) (u : Velocity n) :
    Integrable (fun ξ => Real.exp (-c * squaredSpeed (ξ - u))) (velocityMeasure n) := by
  have heq := funext (gaussian_as_maxwellian hc u)
  rw [heq]
  exact maxwellian_integrable _ u (by positivity)

theorem gaussian_integral {n : ℕ} {c : ℝ} (hc : 0 < c) (u : Velocity n) :
    (∫ ξ, Real.exp (-c * squaredSpeed (ξ - u)) ∂velocityMeasure n) =
      Real.sqrt (Real.pi / c) ^ (n + 1) := by
  simp_rw [gaussian_as_maxwellian hc u]
  exact maxwellian_mass _ u (by positivity)

theorem one_add_square_le_exp {c : ℝ} (hc : 0 < c) (s : ℝ) :
    1 + s ^ 2 ≤ (1 + 1 / c) * Real.exp (c * s ^ 2) := by
  have hexp : 1 ≤ Real.exp (c * s ^ 2) := Real.one_le_exp_iff.mpr (by positivity)
  have hlinear := Real.add_one_le_exp (c * s ^ 2)
  have hs : s ^ 2 ≤ Real.exp (c * s ^ 2) / c := by
    apply (le_div_iff₀ hc).mpr
    nlinarith
  calc
    _ ≤ Real.exp (c * s ^ 2) + Real.exp (c * s ^ 2) / c := add_le_add hexp hs
    _ = _ := by ring

theorem cubic_gaussian_bound {c : ℝ} (hc : 0 < c) (s : ℝ) :
    s ^ 3 * Real.exp (-c * s ^ 2) ≤ (1 + 2 / c) ^ 2 := by
  have hsimple : s ≤ 1 + s ^ 2 := by nlinarith [sq_nonneg (s - 1)]
  have hpoly : s ^ 3 ≤ (1 + s ^ 2) ^ 2 := by
    have h := mul_le_mul hsimple (show s ^ 2 ≤ 1 + s ^ 2 by linarith)
      (sq_nonneg s) (by positivity : 0 ≤ 1 + s ^ 2)
    nlinarith
  have hbase := one_add_square_le_exp (show 0 < c / 2 by positivity) s
  have heq : (1 + 1 / (c / 2)) = 1 + 2 / c := by ring
  rw [heq] at hbase
  have hsq := mul_self_le_mul_self (show 0 ≤ 1 + s ^ 2 by positivity) hbase
  have hexp : Real.exp (c / 2 * s ^ 2) * Real.exp (c / 2 * s ^ 2) = Real.exp (c * s ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hdom : (1 + s ^ 2) ^ 2 ≤ (1 + 2 / c) ^ 2 * Real.exp (c * s ^ 2) := by
    calc
      _ ≤ ((1 + 2 / c) * Real.exp (c / 2 * s ^ 2)) ^ 2 := by nlinarith [hsq]
      _ = _ := by
        rw [mul_pow, show Real.exp (c / 2 * s ^ 2) ^ 2 = Real.exp (c * s ^ 2) from
          by simpa only [pow_two] using hexp]
  calc
    _ ≤ ((1 + 2 / c) ^ 2 * Real.exp (c * s ^ 2)) * Real.exp (-c * s ^ 2) :=
      mul_le_mul_of_nonneg_right (hpoly.trans hdom) (Real.exp_pos _).le
    _ = (1 + 2 / c) ^ 2 := by
      rw [mul_assoc, ← Real.exp_add, show c * s ^ 2 + -c * s ^ 2 = 0 by ring, Real.exp_zero, mul_one]

theorem squaredSpeed_sub_upper {n : ℕ} (ξ u : Velocity n) :
    squaredSpeed (ξ - u) ≤ 2 * squaredSpeed ξ + 2 * squaredSpeed u := by
  unfold squaredSpeed
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg (ξ i + u i)]

theorem third_tail_gaussian_pointwise {n : ℕ} {C c Q R : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (hR : 0 ≤ R) (u ξ : Velocity n)
    (hshift : 4 * squaredSpeed u ≤ R ^ 2) (hcutoff : 4 * Q ≤ R ^ 2)
    {g : ℝ} (hgaussian : Q ≤ squaredSpeed ξ → g ≤ C * Real.exp (-c * squaredSpeed ξ)) :
    thirdMomentTail R (centeredSpeed u ξ) g ≤
      (C * Real.exp (-c * R ^ 2 / 16) * (1 + 32 / c) ^ 2) *
        Real.exp (-(c / 8) * squaredSpeed (ξ - u)) := by
  unfold thirdMomentTail
  split_ifs with htail
  · have hs := centeredSpeed_nonneg u ξ
    have hs2 := centeredSpeed_sq u ξ
    have hR2 : R ^ 2 ≤ squaredSpeed (ξ - u) := by nlinarith
    have hcompare : squaredSpeed (ξ - u) / 4 ≤ squaredSpeed ξ := by
      linarith [squaredSpeed_sub_upper ξ u]
    have hQ : Q ≤ squaredSpeed ξ := by linarith
    have hG := hgaussian hQ
    have hsplit : Real.exp (-c * squaredSpeed ξ) ≤
        Real.exp (-c * R ^ 2 / 16) * Real.exp (-(c / 16) * centeredSpeed u ξ ^ 2) *
          Real.exp (-(c / 8) * squaredSpeed (ξ - u)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left hcompare hc.le
      have hmulR := mul_le_mul_of_nonneg_left hR2 hc.le
      nlinarith
    have hpoly := cubic_gaussian_bound (show 0 < c / 16 by positivity) (centeredSpeed u ξ)
    rw [show 1 + 2 / (c / 16) = 1 + 32 / c by ring] at hpoly
    calc
      _ ≤ centeredSpeed u ξ ^ 3 * (C * Real.exp (-c * squaredSpeed ξ)) :=
        mul_le_mul_of_nonneg_left hG (by positivity)
      _ ≤ centeredSpeed u ξ ^ 3 * (C *
          (Real.exp (-c * R ^ 2 / 16) * Real.exp (-(c / 16) * centeredSpeed u ξ ^ 2) *
            Real.exp (-(c / 8) * squaredSpeed (ξ - u)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsplit hC) (by positivity)
      _ = (C * Real.exp (-c * R ^ 2 / 16) * Real.exp (-(c / 8) * squaredSpeed (ξ - u))) *
          (centeredSpeed u ξ ^ 3 * Real.exp (-(c / 16) * centeredSpeed u ξ ^ 2)) := by ring
      _ ≤ (C * Real.exp (-c * R ^ 2 / 16) * Real.exp (-(c / 8) * squaredSpeed (ξ - u))) *
          (1 + 32 / c) ^ 2 := mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = _ := by ring
  · positivity

def gaussianThirdTailConstant (n : ℕ) (c : ℝ) : ℝ :=
  (1 + 32 / c) ^ 2 * Real.sqrt (8 * Real.pi / c) ^ (n + 1)

/-- A Gaussian envelope only outside a fixed velocity radius already gives
an integrable centered third-moment tail, with an explicit exponential bound. -/
theorem third_moment_tail_of_gaussian_envelope {n : ℕ} (g : Velocity n → ℝ)
    (hgm : Measurable g) (hg : ∀ᵐ ξ ∂velocityMeasure n, 0 ≤ g ξ)
    {C c Q R : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hR : 0 ≤ R) (u : Velocity n)
    (hshift : 4 * squaredSpeed u ≤ R ^ 2) (hcutoff : 4 * Q ≤ R ^ 2)
    (hgaussian : ∀ᵐ ξ ∂velocityMeasure n, Q ≤ squaredSpeed ξ →
      g ξ ≤ C * Real.exp (-c * squaredSpeed ξ)) :
    Integrable (fun ξ => thirdMomentTail R (centeredSpeed u ξ) (g ξ)) (velocityMeasure n) ∧
      (∫ ξ, thirdMomentTail R (centeredSpeed u ξ) (g ξ) ∂velocityMeasure n) ≤
        C * gaussianThirdTailConstant n c * Real.exp (-c * R ^ 2 / 16) := by
  let K := C * Real.exp (-c * R ^ 2 / 16) * (1 + 32 / c) ^ 2
  have hmajor := (gaussian_integrable (show 0 < c / 8 by positivity) u).const_mul K
  have hbound : ∀ᵐ ξ ∂velocityMeasure n, thirdMomentTail R (centeredSpeed u ξ) (g ξ) ≤
      K * Real.exp (-(c / 8) * squaredSpeed (ξ - u)) := by
    filter_upwards [hgaussian] with ξ hξ
    exact third_tail_gaussian_pointwise hC hc hR u ξ hshift hcutoff hξ
  have hnonneg : ∀ᵐ ξ ∂velocityMeasure n, 0 ≤ thirdMomentTail R (centeredSpeed u ξ) (g ξ) := by
    filter_upwards [hg] with ξ hξ
    unfold thirdMomentTail
    have hs := centeredSpeed_nonneg u ξ
    split_ifs <;> positivity
  have hmeas : Measurable (fun ξ => thirdMomentTail R (centeredSpeed u ξ) (g ξ)) :=
    Measurable.ite (measurableSet_le measurable_const (continuous_centeredSpeed u).measurable)
      (((continuous_centeredSpeed u).measurable.pow_const 3).mul hgm) measurable_const
  have hInt := hmajor.mono_nonneg hmeas.aestronglyMeasurable hnonneg hbound
  refine ⟨hInt, ?_⟩
  have h := integral_mono_ae hInt hmajor hbound
  rw [integral_const_mul, gaussian_integral (show 0 < c / 8 by positivity) u] at h
  have hscale : Real.pi / (c / 8) = 8 * Real.pi / c := by ring
  rw [hscale] at h
  unfold gaussianThirdTailConstant
  dsimp [K] at h
  nlinarith [h]

end BGK

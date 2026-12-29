module

public import BGK.WeakShockChart

/-! # Fourth kinetic moments needed by the sonic diffusion calculation -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory

theorem maxwellian_centered_mixed_second {n : ℕ} (ρ : ℝ) (u : Velocity n) {T : ℝ}
    (hT : 0 < T) {i j : Fin (n + 1)} (hij : i ≠ j) :
    (∫ ξ : Velocity n, ((ξ i - u i) ^ 2 * (ξ j - u j) ^ 2) * maxwellian ρ u T ξ
      ∂velocityMeasure n) = ρ * T ^ 2 := by
  have h := maxwellian_monomial_integral ρ u T
    (fun t => (if t = i then 2 else 0) + (if t = j then 2 else 0))
  simp only [product_two_powers] at h
  have hp (t : Fin (n + 1)) :
      gaussianMoment T ((if t = i then 2 else 0) + (if t = j then 2 else 0)) =
      (Real.sqrt (2 * Real.pi * T) * (if t = i then T else 1)) * (if t = j then T else 1) := by
    by_cases hi : t = i
    · subst t
      simp only [ite_true, ite_eq_right hij, add_zero, gaussianMoment_two hT, mul_one]
      ring
    · by_cases hj : t = j
      · subst t
        simp only [ite_eq_right hij.symm, ite_true, zero_add, gaussianMoment_two hT, mul_one]
        ring
      · simp only [ite_eq_right hi, ite_eq_right hj, zero_add, gaussianMoment_zero, mul_one]
  simp_rw [hp] at h
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at h
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_ite_eq', Finset.mem_univ, ite_true] at h
  rw [h]
  have hr : Real.sqrt (2 * Real.pi * T) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

theorem maxwellian_fourth_integrable_and_integral {n : ℕ} (ρ : ℝ) (u : Velocity n)
    {T : ℝ} (hT : 0 < T) (i : Fin (n + 1)) :
    Integrable (fun ξ => ξ i ^ 4 * maxwellian ρ u T ξ) (velocityMeasure n) ∧
    (∫ ξ : Velocity n, ξ i ^ 4 * maxwellian ρ u T ξ ∂velocityMeasure n) =
      ρ * (u i ^ 4 + 6 * u i ^ 2 * T + 3 * T ^ 2) := by
  let M := maxwellian ρ u T
  let g (k : ℕ) := fun ξ : Velocity n => (ξ i - u i) ^ k * M ξ
  have hg (k : ℕ) : Integrable (g k) (velocityMeasure n) := maxwellian_centered_power_integrable ρ u hT i k
  have h1 := (hg 4).add ((hg 3).const_mul (4 * u i))
  have h2 := h1.add ((hg 2).const_mul (6 * u i ^ 2))
  have h3 := h2.add ((hg 1).const_mul (4 * u i ^ 3))
  have h4 := h3.add ((hg 0).const_mul (u i ^ 4))
  simp only [Pi.add_def] at h1 h2 h3 h4
  have he : (fun ξ => ξ i ^ 4 * M ξ) =
      (fun ξ => (((g 4 ξ + (4 * u i) * g 3 ξ) + (6 * u i ^ 2) * g 2 ξ) +
        (4 * u i ^ 3) * g 1 ξ) + u i ^ 4 * g 0 ξ) := by
    funext ξ
    dsimp [g]
    ring
  constructor
  · rw [show maxwellian ρ u T = M from rfl, he]
    exact h4
  · change (∫ ξ, ξ i ^ 4 * M ξ ∂velocityMeasure n) = _
    rw [he, integral_add h3 ((hg 0).const_mul _), integral_add h2 ((hg 1).const_mul _),
      integral_add h1 ((hg 2).const_mul _), integral_add (hg 4) ((hg 3).const_mul _)]
    simp only [integral_const_mul, g, M, pow_one, pow_zero, one_mul,
      maxwellian_centered_fourth ρ u hT, maxwellian_centered_third ρ u hT,
      maxwellian_centered_second ρ u hT, maxwellian_centered_first ρ u hT]
    change _ + u i ^ 4 * density (maxwellian ρ u T) = _
    rw [maxwellian_mass ρ u hT]
    ring

theorem maxwellian_normal_transverse_fourth {n : ℕ} (ρ u : ℝ) {T : ℝ}
    (hT : 0 < T) {j : Fin (n + 1)} (hj : j ≠ 0) :
    Integrable (fun ξ => ξ 0 ^ 2 * ξ j ^ 2 * maxwellian ρ (normalMean n u) T ξ) (velocityMeasure n) ∧
    (∫ ξ : Velocity n, ξ 0 ^ 2 * ξ j ^ 2 * maxwellian ρ (normalMean n u) T ξ ∂velocityMeasure n) =
      ρ * (u ^ 2 * T + T ^ 2) := by
  let U := normalMean n u
  let M := maxwellian ρ U T
  let a := fun ξ : Velocity n => ((ξ 0 - U 0) ^ 2 * (ξ j - U j) ^ 2) * M ξ
  let b := fun ξ : Velocity n => ((ξ 0 - U 0) * (ξ j - U j) ^ 2) * M ξ
  let c := fun ξ : Velocity n => (ξ j - U j) ^ 2 * M ξ
  have ha : Integrable a (velocityMeasure n) := maxwellian_centered_mixed_integrable ρ U hT 0 j 2 2
  have hb : Integrable b (velocityMeasure n) := by
    simpa only [pow_one] using maxwellian_centered_mixed_integrable ρ U hT 0 j 1 2
  have hc : Integrable c (velocityMeasure n) := maxwellian_centered_power_integrable ρ U hT j 2
  have hpart := ha.add (hb.const_mul (2 * u))
  have hall := hpart.add (hc.const_mul (u ^ 2))
  simp only [Pi.add_def] at hpart hall
  have he : (fun ξ => ξ 0 ^ 2 * ξ j ^ 2 * M ξ) =
      (fun ξ => (a ξ + (2 * u) * b ξ) + u ^ 2 * c ξ) := by
    funext ξ
    simp only [a, b, c, U, normalMean, ite_true, ite_eq_right hj]
    ring
  constructor
  · change Integrable (fun ξ => ξ 0 ^ 2 * ξ j ^ 2 * M ξ) _
    rw [he]
    exact hall
  · change (∫ ξ, ξ 0 ^ 2 * ξ j ^ 2 * M ξ ∂velocityMeasure n) = _
    rw [he, integral_add hpart (hc.const_mul _), integral_add ha (hb.const_mul _)]
    simp only [integral_const_mul, a, b, c, M,
      maxwellian_centered_mixed_second ρ U hT hj.symm,
      maxwellian_centered_mixed_odd_zero ρ U hT hj.symm 2,
      maxwellian_centered_second ρ U hT]
    ring

theorem maxwellian_second_energy_flux {n : ℕ} (ρ u : ℝ) {T : ℝ} (hT : 0 < T) :
    Integrable (fun ξ => ξ 0 ^ 2 * squaredSpeed ξ * maxwellian ρ (normalMean n u) T ξ) (velocityMeasure n) ∧
    (∫ ξ : Velocity n, ξ 0 ^ 2 * squaredSpeed ξ * maxwellian ρ (normalMean n u) T ξ ∂velocityMeasure n) =
      ρ * (u ^ 4 + (gasDimension n + 5) * u ^ 2 * T + (gasDimension n + 2) * T ^ 2) := by
  let M := maxwellian ρ (normalMean n u) T
  have hi (j : Fin (n + 1)) :
      Integrable (fun ξ => ξ 0 ^ 2 * ξ j ^ 2 * M ξ) (velocityMeasure n) ∧
      (∫ ξ, ξ 0 ^ 2 * ξ j ^ 2 * M ξ ∂velocityMeasure n) =
        ρ * (u ^ 2 * T + T ^ 2) + if j = 0 then ρ * (u ^ 4 + 5 * u ^ 2 * T + 2 * T ^ 2) else 0 := by
    by_cases hj : j = 0
    · subst j
      have h := maxwellian_fourth_integrable_and_integral ρ (normalMean n u) hT 0
      have he : (fun ξ : Velocity n => ξ 0 ^ 2 * ξ 0 ^ 2 * M ξ) = (fun ξ => ξ 0 ^ 4 * M ξ) := by
        funext ξ
        ring
      rw [he]
      refine ⟨h.1, ?_⟩
      simp only [M, h.2, normalMean, ite_true]
      ring
    · have h := maxwellian_normal_transverse_fourth ρ u hT hj
      exact ⟨h.1, by simpa only [ite_eq_right hj, add_zero] using h.2⟩
  have hsum := integrable_finsetSum Finset.univ (fun j _ => (hi j).1)
  constructor
  · simpa only [squaredSpeed, Finset.mul_sum, Finset.sum_mul] using hsum
  · simp only [squaredSpeed, Finset.mul_sum, Finset.sum_mul]
    rw [integral_finsetSum Finset.univ (fun j _ => (hi j).1)]
    simp_rw [(hi _).2]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, gasDimension]
    ring

/-- The third component of the second kinetic flux in the manuscript's chart.
The fourth Gaussian integration is part of the proof, not a supplied identity. -/
theorem fluxChartMaxwellian_second_energy_flux {n : ℕ} {y m P : ℝ}
    (hy : 0 < y) (hP : m ^ 2 * y < P) :
    (∫ ξ : Velocity n, ξ 0 ^ 2 * squaredSpeed ξ / 2 * fluxChartMaxwellian n y m P ξ ∂velocityMeasure n) =
      (gasDimension n + 2) * P ^ 2 * y / 2 -
        (gasDimension n - 1) * P * m ^ 2 * y ^ 2 / 2 - m ^ 4 * y ^ 3 := by
  have hT := fluxChartTemperature_pos hy hP
  have he : (fun ξ : Velocity n => ξ 0 ^ 2 * squaredSpeed ξ / 2 * fluxChartMaxwellian n y m P ξ) =
      (fun ξ => (ξ 0 ^ 2 * squaredSpeed ξ * fluxChartMaxwellian n y m P ξ) / 2) := by
    funext ξ
    ring
  rw [he, integral_div, fluxChartMaxwellian, (maxwellian_second_energy_flux (1 / y) (m * y) hT).2]
  unfold fluxChartTemperature
  field_simp
  ring

end BGK

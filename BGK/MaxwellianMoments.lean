module

public import BGK.GaussianMoments
public import BGK.WeightedMass

/-!
# The actual Maxwellian reproduces its hydrodynamic parameters

This connects the Gaussian integral calculation to `density`, `meanVelocity`
and `temperature` in the BGK model. These identities are needed when the
weak-shock moment equation is reconstructed into a kinetic profile.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory

theorem maxwellian_coordinate_first_integrable {n : ℕ} (ρ : ℝ) (u : Velocity n) {T : ℝ}
    (hT : 0 < T) (i : Fin (n + 1)) :
    Integrable (fun ξ : Velocity n => ξ i * maxwellian ρ u T ξ) (velocityMeasure n) := by
  have h := (maxwellian_centered_power_integrable ρ u hT i 1).add
    ((maxwellian_integrable ρ u hT).const_mul (u i))
  convert h using 1
  ext ξ
  simp only [Pi.add_apply, pow_one]
  ring

theorem maxwellian_first_moment {n : ℕ} (ρ : ℝ) (u : Velocity n) {T : ℝ}
    (hT : 0 < T) (i : Fin (n + 1)) :
    (∫ ξ : Velocity n, ξ i * maxwellian ρ u T ξ ∂velocityMeasure n) = ρ * u i := by
  have hc : Integrable (fun ξ => (ξ i - u i) * maxwellian ρ u T ξ) (velocityMeasure n) := by
    simpa only [pow_one] using maxwellian_centered_power_integrable ρ u hT i 1
  have he : (fun ξ : Velocity n => ξ i * maxwellian ρ u T ξ) =
      fun ξ => (ξ i - u i) * maxwellian ρ u T ξ + u i * maxwellian ρ u T ξ := by
    funext ξ
    ring
  rw [he, integral_add hc ((maxwellian_integrable ρ u hT).const_mul (u i)),
    maxwellian_centered_first ρ u hT i, integral_const_mul, zero_add]
  change u i * density (maxwellian ρ u T) = _
  rw [maxwellian_mass ρ u hT, mul_comm]

theorem maxwellian_meanVelocity {n : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0) (u : Velocity n) {T : ℝ}
    (hT : 0 < T) : meanVelocity (maxwellian ρ u T) = u := by
  funext i
  rw [meanVelocity, maxwellian_first_moment ρ u hT i, maxwellian_mass ρ u hT]
  field_simp

theorem maxwellian_centered_energy_integrable {n : ℕ} (ρ : ℝ) (u : Velocity n) {T : ℝ}
    (hT : 0 < T) :
    Integrable (fun ξ : Velocity n => squaredSpeed (ξ - u) * maxwellian ρ u T ξ)
      (velocityMeasure n) := by
  have h := integrable_finsetSum Finset.univ
    (fun i _ => maxwellian_centered_power_integrable ρ u hT i 2)
  simpa only [squaredSpeed, Pi.sub_apply, Finset.sum_mul] using h

theorem maxwellian_centered_energy {n : ℕ} (ρ : ℝ) (u : Velocity n) {T : ℝ}
    (hT : 0 < T) :
    (∫ ξ : Velocity n, squaredSpeed (ξ - u) * maxwellian ρ u T ξ ∂velocityMeasure n) =
      gasDimension n * ρ * T := by
  simp only [squaredSpeed, Pi.sub_apply, Finset.sum_mul]
  rw [integral_finsetSum Finset.univ
    (fun i _ => maxwellian_centered_power_integrable ρ u hT i 2)]
  simp only [maxwellian_centered_second ρ u hT, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, gasDimension]
  ring

theorem maxwellian_temperature {n : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0) (u : Velocity n) {T : ℝ}
    (hT : 0 < T) : temperature (maxwellian ρ u T) = T := by
  rw [temperature, maxwellian_meanVelocity hρ u hT, maxwellian_centered_energy ρ u hT,
    maxwellian_mass ρ u hT]
  have hd : gasDimension n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (gasDimension_ge_one n))
  field_simp

theorem maxwellian_second_moment {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (u : Velocity n) {T : ℝ}
    (hT : 0 < T) (i : Fin (n + 1)) :
    (∫ ξ : Velocity n, (ξ i) ^ 2 * maxwellian ρ u T ξ ∂velocityMeasure n) =
      ρ * ((u i) ^ 2 + T) := by
  have h := centered_coordinate_second_moment (maxwellian_finiteWeightedMass hρ hT u)
    (by rw [maxwellian_mass ρ u hT]; exact hρ) i
  rw [maxwellian_meanVelocity hρ.ne' u hT, maxwellian_mass ρ u hT,
    maxwellian_centered_second ρ u hT i] at h
  nlinarith

theorem maxwellian_raw_energy {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (u : Velocity n) {T : ℝ}
    (hT : 0 < T) :
    (∫ ξ : Velocity n, squaredSpeed ξ * maxwellian ρ u T ξ ∂velocityMeasure n) =
      ρ * (squaredSpeed u + gasDimension n * T) := by
  simp only [squaredSpeed, Finset.sum_mul]
  rw [integral_finsetSum Finset.univ (fun i _ =>
    (by simpa only [sub_zero] using
      (maxwellian_finiteWeightedMass hρ hT u).coordinate_second_integrable i 0))]
  simp_rw [maxwellian_second_moment hρ u hT]
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, gasDimension]

/-- Maxwellian reconstruction is self-consistent for positive physical parameters. -/
theorem maxwellianSource_constant {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (u : Velocity n) {T : ℝ}
    (hT : 0 < T) (x : ℝ) (ξ : Velocity n) :
    maxwellianSource (fun _ => maxwellian ρ u T) x ξ = maxwellian ρ u T ξ := by
  unfold maxwellianSource
  rw [maxwellian_mass ρ u hT, maxwellian_meanVelocity hρ.ne' u hT,
    maxwellian_temperature hρ.ne' u hT]

theorem maxwellian_centered_covariance {n : ℕ} (ρ : ℝ) (u : Velocity n) {T : ℝ}
    (hT : 0 < T) (i j : Fin (n + 1)) :
    (∫ ξ : Velocity n, ((ξ i - u i) * (ξ j - u j)) * maxwellian ρ u T ξ ∂velocityMeasure n) =
      if i = j then ρ * T else 0 := by
  by_cases hij : i = j
  · subst j
    simpa only [ite_true, pow_two] using maxwellian_centered_second ρ u hT i
  · simpa only [pow_one, ite_eq_right hij] using maxwellian_centered_mixed_odd_zero ρ u hT hij 1

theorem maxwellian_mixed_third_integrable {n : ℕ} (ρ : ℝ) (u : Velocity n) {T : ℝ}
    (hT : 0 < T) (i j : Fin (n + 1)) :
    Integrable (fun ξ : Velocity n => ξ i * (ξ j) ^ 2 * maxwellian ρ u T ξ)
      (velocityMeasure n) := by
  have h12 := maxwellian_centered_mixed_integrable ρ u hT i j 1 2
  have h11 := maxwellian_centered_mixed_integrable ρ u hT i j 1 1
  have hi := maxwellian_centered_power_integrable ρ u hT i 1
  have hj2 := maxwellian_centered_power_integrable ρ u hT j 2
  have hj := maxwellian_centered_power_integrable ρ u hT j 1
  have h0 := maxwellian_integrable ρ u hT
  have h := ((((h12.add (h11.const_mul (2 * u j))).add (hi.const_mul (u j ^ 2))).add
    (hj2.const_mul (u i))).add (hj.const_mul (2 * u i * u j))).add (h0.const_mul (u i * u j ^ 2))
  convert h using 1
  ext ξ
  simp only [Pi.add_apply, pow_one]
  ring

theorem maxwellian_mixed_third_moment {n : ℕ} (ρ : ℝ) (u : Velocity n) {T : ℝ}
    (hT : 0 < T) (i j : Fin (n + 1)) :
    (∫ ξ : Velocity n, ξ i * (ξ j) ^ 2 * maxwellian ρ u T ξ ∂velocityMeasure n) =
      ρ * u i * ((u j) ^ 2 + T) + if i = j then 2 * ρ * u i * T else 0 := by
  let M := maxwellian ρ u T
  let a := fun ξ : Velocity n => ((ξ i - u i) * (ξ j - u j) ^ 2) * M ξ
  let b := fun ξ : Velocity n => ((ξ i - u i) * (ξ j - u j)) * M ξ
  let p := fun ξ : Velocity n => (ξ i - u i) * M ξ
  let q := fun ξ : Velocity n => (ξ j - u j) ^ 2 * M ξ
  let s := fun ξ : Velocity n => (ξ j - u j) * M ξ
  have ha : Integrable a (velocityMeasure n) := by
    simpa only [pow_one] using maxwellian_centered_mixed_integrable ρ u hT i j 1 2
  have hb : Integrable b (velocityMeasure n) := by
    simpa only [pow_one] using maxwellian_centered_mixed_integrable ρ u hT i j 1 1
  have hp : Integrable p (velocityMeasure n) := by
    simpa only [pow_one] using maxwellian_centered_power_integrable ρ u hT i 1
  have hq : Integrable q (velocityMeasure n) := maxwellian_centered_power_integrable ρ u hT j 2
  have hs : Integrable s (velocityMeasure n) := by
    simpa only [pow_one] using maxwellian_centered_power_integrable ρ u hT j 1
  have hM : Integrable M (velocityMeasure n) := maxwellian_integrable ρ u hT
  have he : (fun ξ : Velocity n => ξ i * (ξ j) ^ 2 * M ξ) =
      ((((a + (fun ξ => (2 * u j) * b ξ)) + (fun ξ => u j ^ 2 * p ξ)) +
        (fun ξ => u i * q ξ)) + (fun ξ => (2 * u i * u j) * s ξ)) +
        (fun ξ => (u i * u j ^ 2) * M ξ) := by
    funext ξ
    simp only [Pi.add_apply, a, b, p, q, s]
    ring
  change (∫ ξ, ξ i * (ξ j) ^ 2 * M ξ ∂velocityMeasure n) = _
  have h1 := ha.add (hb.const_mul (2 * u j))
  have h2 := h1.add (hp.const_mul (u j ^ 2))
  have h3 := h2.add (hq.const_mul (u i))
  have h4 := h3.add (hs.const_mul (2 * u i * u j))
  have I1 := integral_add ha (hb.const_mul (2 * u j))
  have I2 := integral_add h1 (hp.const_mul (u j ^ 2))
  have I3 := integral_add h2 (hq.const_mul (u i))
  have I4 := integral_add h3 (hs.const_mul (2 * u i * u j))
  have I5 := integral_add h4 (hM.const_mul (u i * u j ^ 2))
  simp only [Pi.add_def] at I1 I2 I3 I4 I5 he
  rw [he, I5, I4, I3, I2, I1]
  simp only [integral_const_mul, a, b, p, q, s, M,
    maxwellian_centered_heat_component ρ u hT i j, maxwellian_centered_covariance ρ u hT i j,
    maxwellian_centered_first ρ u hT, maxwellian_centered_second ρ u hT]
  change 0 + (2 * u j) * (if i = j then ρ * T else 0) + u j ^ 2 * 0 +
    u i * (ρ * T) + (2 * u i * u j) * 0 + (u i * u j ^ 2) * density (maxwellian ρ u T) = _
  rw [maxwellian_mass ρ u hT]
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    ring
  · simp only [ite_eq_right hij]
    ring

theorem maxwellian_energy_flux_integrable {n : ℕ} (ρ : ℝ) (u : Velocity n) {T : ℝ}
    (hT : 0 < T) (i : Fin (n + 1)) :
    Integrable (fun ξ : Velocity n => ξ i * squaredSpeed ξ * maxwellian ρ u T ξ)
      (velocityMeasure n) := by
  have h := integrable_finsetSum Finset.univ
    (fun j _ => maxwellian_mixed_third_integrable ρ u hT i j)
  simpa only [squaredSpeed, Finset.mul_sum, Finset.sum_mul] using h

/-- The Euler energy flux is obtained by integrating the actual Maxwellian. -/
theorem maxwellian_energy_flux {n : ℕ} (ρ : ℝ) (u : Velocity n) {T : ℝ}
    (hT : 0 < T) (i : Fin (n + 1)) :
    (∫ ξ : Velocity n, ξ i * squaredSpeed ξ * maxwellian ρ u T ξ ∂velocityMeasure n) =
      ρ * u i * (squaredSpeed u + (gasDimension n + 2) * T) := by
  simp only [squaredSpeed, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum Finset.univ
    (fun j _ => maxwellian_mixed_third_integrable ρ u hT i j)]
  simp_rw [maxwellian_mixed_third_moment ρ u hT i]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, gasDimension]
  ring

end BGK

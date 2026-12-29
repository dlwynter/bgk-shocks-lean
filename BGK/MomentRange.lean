module

public import BGK.DensityRange
public import BGK.ProfileDissipation

/-!
# Individual-profile bounds for weighted mass, mean and temperature

The constants here can depend on the entire profile. Their purpose is to
justify velocity integrability and transport manipulations before using the
conserved fluxes to obtain the sharper, uniform a priori bounds.
-/

@[expose] public noncomputable section

namespace BGK

open MeasureTheory Filter
open scoped Topology

theorem AdmissibleProfile.weightedMass_bounded
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma) :
    ∃ K : ℝ, 0 < K ∧ ∀ x, weightedMass (f x) ≤ K := by
  have hcont : Continuous (fun x => weightedMass (f x)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact tendsto_weightedMass_of_weightedL1Distance hf.finite_mass (hf.finite_mass x)
      (hf.continuous_weighted x)
  have hfinite := prescribed_endstates_finiteWeightedMass n hMa
  have hm := tendsto_weightedMass_of_weightedL1Distance hf.finite_mass hfinite.1 hf.upstream_limit
  have hp := tendsto_weightedMass_of_weightedL1Distance hf.finite_mass hfinite.2 hf.downstream_limit
  obtain ⟨K, hK⟩ := bounded_above_of_two_limits hcont hm hp
  exact ⟨max K 1, lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    fun x => (hK x).trans (le_max_left _ _)⟩

theorem finiteWeightedMass.mean_coordinate_bound {n : ℕ} {g : Velocity n → ℝ}
    (hg : finiteWeightedMass g) {r K : ℝ} (hr : 0 < r) (hρ : r ≤ density g)
    (hK : weightedMass g ≤ K) (i : Fin (n + 1)) : |meanVelocity g i| ≤ 2 * K / r := by
  have hρ0 : 0 < density g := hr.trans_le hρ
  have hmean : meanVelocity g i * density g = ∫ ξ, ξ i * g ξ ∂velocityMeasure n :=
    div_mul_cancel₀ _ hρ0.ne'
  have habs : |meanVelocity g i| * density g = |∫ ξ, ξ i * g ξ ∂velocityMeasure n| := by
    rw [← hmean, abs_mul, abs_of_pos hρ0]
  have hsmall := mul_le_mul_of_nonneg_left hρ (abs_nonneg (meanVelocity g i))
  have hm := hg.coordinate_moment_bound i
  apply (le_div_iff₀ hr).mpr
  linarith

theorem finiteWeightedMass.mean_squaredSpeed_bound {n : ℕ} {g : Velocity n → ℝ}
    (hg : finiteWeightedMass g) {r K : ℝ} (hr : 0 < r) (hρ : r ≤ density g)
    (hK : weightedMass g ≤ K) :
    squaredSpeed (meanVelocity g) ≤ gasDimension n * (2 * K / r) ^ 2 := by
  have hcoord : ∀ i : Fin (n + 1), meanVelocity g i ^ 2 ≤ (2 * K / r) ^ 2 := by
    intro i
    have h := mul_self_le_mul_self (abs_nonneg (meanVelocity g i)) (hg.mean_coordinate_bound hr hρ hK i)
    nlinarith [sq_abs (meanVelocity g i)]
  calc
    _ ≤ ∑ _ : Fin (n + 1), (2 * K / r) ^ 2 := Finset.sum_le_sum (fun i _ => hcoord i)
    _ = _ := by simp [gasDimension]

theorem finiteWeightedMass.centered_energy_bound {n : ℕ} {g : Velocity n → ℝ}
    (hg : finiteWeightedMass g) (hpos : ∀ᵐ ξ ∂velocityMeasure n, 0 ≤ g ξ) (u : Velocity n) :
    (∫ ξ, centeredSpeed u ξ ^ 2 * g ξ ∂velocityMeasure n) ≤
      2 * weightedMass g + 2 * squaredSpeed u * density g := by
  have hraw := hg.raw_energy_integrable
  have hdom : Integrable (fun ξ => 2 * (squaredSpeed ξ * g ξ) + (2 * squaredSpeed u) * g ξ)
      (velocityMeasure n) := by
    simpa only [Pi.add_def] using (hraw.const_mul 2).add (hg.integrable.const_mul (2 * squaredSpeed u))
  have hmono := integral_mono_ae (hg.centered_energy_integrable u) hdom (by
    filter_upwards [hpos] with ξ hξ
    rw [centeredSpeed_sq]
    have h := mul_le_mul_of_nonneg_right (squaredSpeed_sub_upper ξ u) hξ
    convert h using 1
    ring)
  rw [integral_add (hraw.const_mul 2) (hg.integrable.const_mul (2 * squaredSpeed u)),
    integral_const_mul, integral_const_mul] at hmono
  change _ ≤ 2 * (∫ ξ, squaredSpeed ξ * g ξ ∂velocityMeasure n) +
    (2 * squaredSpeed u) * density g at hmono
  linarith [hg.raw_energy_bound]

theorem finiteWeightedMass.temperature_bound {n : ℕ} {g : Velocity n → ℝ}
    (hg : finiteWeightedMass g) (hpos : ∀ᵐ ξ ∂velocityMeasure n, 0 ≤ g ξ)
    {r K U : ℝ} (hr : 0 < r) (hρ : r ≤ density g) (hK0 : 0 ≤ K)
    (hK : weightedMass g ≤ K) (hu : squaredSpeed (meanVelocity g) ≤ U)
    (hT : 0 ≤ temperature g) : temperature g ≤ 2 * K / r + 2 * U := by
  have hρ0 : 0 < density g := hr.trans_le hρ
  have henergy := hg.centered_energy_bound hpos (meanVelocity g)
  rw [centered_energy_eq_temperature hρ0] at henergy
  have hmean := mul_le_mul_of_nonneg_right hu hρ0.le
  have hdim := mul_le_mul_of_nonneg_right (gasDimension_ge_one n) (mul_nonneg hρ0.le hT)
  have hdiv : temperature g - 2 * U ≤ 2 * K / density g := by
    apply (le_div_iff₀ hρ0).mpr
    nlinarith
  have hfrac := div_le_div_of_nonneg_left (show 0 ≤ 2 * K by positivity) hr hρ
  linarith

/-- The mean and temperature have finite upper bounds on every admissible
profile. These constants are not asserted to be uniform over profiles. -/
theorem AdmissibleProfile.moment_ceilings
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma) :
    ∃ U A : ℝ, 0 ≤ U ∧ 0 < A ∧
      (∀ x, squaredSpeed (meanVelocity (f x)) ≤ U) ∧ (∀ x, temperature (f x) ≤ A) := by
  obtain ⟨r, hr, hρ⟩ := hf.density_positive_lower_bound hMa
  obtain ⟨K, hK0, hK⟩ := hf.weightedMass_bounded hMa
  let U := gasDimension n * (2 * K / r) ^ 2
  have hU : 0 ≤ U := mul_nonneg (le_trans (by norm_num) (gasDimension_ge_one n)) (sq_nonneg _)
  have hu : ∀ x, squaredSpeed (meanVelocity (f x)) ≤ U := fun x =>
    (hf.finite_mass x).mean_squaredSpeed_bound hr (hρ x) (hK x)
  refine ⟨U, 2 * K / r + 2 * U + 1, hU, by positivity, hu, ?_⟩
  intro x
  have h := (hf.finite_mass x).temperature_bound (hf.nonnegative x) hr (hρ x) hK0.le
    (hK x) (hu x) (hf.positive_temperature x).le
  linarith

end BGK

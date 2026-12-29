module

public import BGK.CharacteristicBounds
public import BGK.GaussianTails
public import BGK.ProfileDissipation
public import BGK.DensityRange
public import BGK.MomentRange

/-!
# Gaussian velocity and centered third-moment bounds for admissible profiles

Uniform bounds on density, mean speed and temperature give a Gaussian source
bound without a temperature floor. The actual mild identity transfers it to
the profile; Gaussian integration then proves the third-moment tail estimate.
The state ceilings are explicit hypotheses, to be obtained from conserved
fluxes in the a priori argument.
-/

@[expose] public noncomputable section

namespace BGK

open MeasureTheory Set

theorem AdmissibleProfile.gaussian_velocity_bound
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f)
    (a : ℝ) {H U A : ℝ} (hA : 0 < A)
    (hρ : ∀ x, density (f x) ≤ H)
    (hu : ∀ x, squaredSpeed (meanVelocity (f x)) ≤ U)
    (hT : ∀ x, temperature (f x) ≤ A) :
    ∀ᵐ ξ ∂velocityMeasure n, 4 * U ≤ squaredSpeed ξ →
      4 * (n + 1 : ℕ) * A ≤ squaredSpeed ξ →
      f a ξ ≤ H / Real.sqrt (2 * Real.pi * A) ^ (n + 1) *
        Real.exp (-squaredSpeed ξ / (8 * A)) := by
  have hH : 0 ≤ H := (hf.positive_density 0).le.trans (hρ 0)
  let S : Set (Velocity n) := {ξ | max (4 * U) (4 * (n + 1 : ℕ) * A) ≤ squaredSpeed ξ}
  let E : Velocity n → ℝ := fun ξ => H / Real.sqrt (2 * Real.pi * A) ^ (n + 1) *
    Real.exp (-squaredSpeed ξ / (8 * A))
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_squaredSpeed.measurable
  have hEm : Measurable E := continuous_const.measurable.mul
    (Real.continuous_exp.comp (continuous_squaredSpeed.neg.div_const _)).measurable
  have hE : ∀ ξ, 0 ≤ E ξ := by intro ξ; dsimp [E]; positivity
  have hsource : ∀ t ξ, ξ ∈ S → maxwellianSource f t ξ ≤ E ξ := by
    intro t ξ hξ
    change max (4 * U) (4 * (n + 1 : ℕ) * A) ≤ squaredSpeed ξ at hξ
    have hbounds := max_le_iff.mp hξ
    exact maxwellian_gaussian_envelope (hf.positive_density t).le (hρ t)
      (hf.positive_temperature t) (hT t) (meanVelocity (f t)) ξ
      (by linarith [hu t]) hbounds.2
  have hbound := hf.source_bound a hρ S hS E hEm hE hsource
  filter_upwards [hbound] with ξ hξ
  intro hU hdim
  exact hξ (max_le hU hdim)

def profileThirdTailConstant (n : ℕ) (A : ℝ) : ℝ :=
  gaussianThirdTailConstant n (1 / (8 * A)) / Real.sqrt (2 * Real.pi * A) ^ (n + 1)

theorem profileThirdTailConstant_pos (n : ℕ) {A : ℝ} (hA : 0 < A) :
    0 < profileThirdTailConstant n A := by
  unfold profileThirdTailConstant gaussianThirdTailConstant
  positivity

def thirdTailRadius (n : ℕ) (H U A q : ℝ) : ℝ :=
  Real.sqrt (16 * U + 16 * (n + 1 : ℕ) * A +
    128 * A * Real.log (1 + 4 * H * profileThirdTailConstant n A / q))

/-- An explicit cutoff of square-root logarithmic size makes the Gaussian
third-moment bound at most one quarter of the required heat flux. -/
theorem thirdTailRadius_spec (n : ℕ) {H U A q : ℝ}
    (hH : 0 < H) (hU : 0 ≤ U) (hA : 0 < A) (hq : 0 < q) :
    0 < thirdTailRadius n H U A q ∧
    16 * U ≤ thirdTailRadius n H U A q ^ 2 ∧
    16 * (n + 1 : ℕ) * A ≤ thirdTailRadius n H U A q ^ 2 ∧
    H * profileThirdTailConstant n A *
      Real.exp (-(thirdTailRadius n H U A q) ^ 2 / (128 * A)) ≤ q / 4 := by
  have hK := profileThirdTailConstant_pos n hA
  have hz : 0 < 4 * H * profileThirdTailConstant n A / q := by positivity
  have hlog : 0 ≤ Real.log (1 + 4 * H * profileThirdTailConstant n A / q) :=
    Real.log_nonneg (by linarith)
  have hdim : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hrad : 0 < 16 * U + 16 * (n + 1 : ℕ) * A +
      128 * A * Real.log (1 + 4 * H * profileThirdTailConstant n A / q) := by positivity
  have hsq : thirdTailRadius n H U A q ^ 2 = 16 * U + 16 * (n + 1 : ℕ) * A +
      128 * A * Real.log (1 + 4 * H * profileThirdTailConstant n A / q) := Real.sq_sqrt hrad.le
  refine ⟨Real.sqrt_pos.mpr hrad, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have hlogbound : -(thirdTailRadius n H U A q) ^ 2 / (128 * A) ≤
        -Real.log (1 + 4 * H * profileThirdTailConstant n A / q) := by
      apply (div_le_iff₀ (show 0 < 128 * A by positivity)).mpr
      nlinarith
    have hexp := Real.exp_le_exp.mpr hlogbound
    rw [Real.exp_neg, Real.exp_log (show 0 < 1 + 4 * H * profileThirdTailConstant n A / q by positivity)] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp (show 0 ≤ H * profileThirdTailConstant n A by positivity)
    apply hmul.trans
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (show 0 < 1 + 4 * H * profileThirdTailConstant n A / q by positivity)).mpr
    field_simp
    nlinarith

/-- The centered third-moment tail is now derived for actual profiles. The
radius restrictions depend only on the mean and temperature ceilings. -/
theorem AdmissibleProfile.gaussian_third_moment_tail
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f)
    (a : ℝ) {H U A R : ℝ} (hA : 0 < A)
    (hρ : ∀ x, density (f x) ≤ H)
    (hu : ∀ x, squaredSpeed (meanVelocity (f x)) ≤ U)
    (hT : ∀ x, temperature (f x) ≤ A)
    (hR : 0 ≤ R) (hRU : 16 * U ≤ R ^ 2) (hRA : 16 * (n + 1 : ℕ) * A ≤ R ^ 2) :
    Integrable (fun ξ => thirdMomentTail R (centeredSpeed (meanVelocity (f a)) ξ) (f a ξ))
      (velocityMeasure n) ∧
    (∫ ξ, thirdMomentTail R (centeredSpeed (meanVelocity (f a)) ξ) (f a ξ) ∂velocityMeasure n) ≤
      H * profileThirdTailConstant n A * Real.exp (-R ^ 2 / (128 * A)) := by
  have hH : 0 ≤ H := (hf.positive_density 0).le.trans (hρ 0)
  have hU : 0 ≤ U := (squaredSpeed_nonneg _).trans (hu 0)
  have hQ : 4 * max (4 * U) (4 * (n + 1 : ℕ) * A) ≤ R ^ 2 := by
    have hm : max (4 * U) (4 * (n + 1 : ℕ) * A) ≤ R ^ 2 / 4 :=
      max_le (by linarith) (by linarith)
    linarith
  have hshift : 4 * squaredSpeed (meanVelocity (f a)) ≤ R ^ 2 := by linarith [hu a]
  have hgaussian : ∀ᵐ ξ ∂velocityMeasure n,
      max (4 * U) (4 * (n + 1 : ℕ) * A) ≤ squaredSpeed ξ →
      f a ξ ≤ (H / Real.sqrt (2 * Real.pi * A) ^ (n + 1)) *
        Real.exp (-(1 / (8 * A)) * squaredSpeed ξ) := by
    filter_upwards [hf.gaussian_velocity_bound a hA hρ hu hT] with ξ hξ
    intro hcut
    have h := hξ (max_le_iff.mp hcut).1 (max_le_iff.mp hcut).2
    convert h using 2
    congr 1
    ring
  have htail := third_moment_tail_of_gaussian_envelope (f a) (hf.finite_mass a).1 (hf.nonnegative a)
    (show 0 ≤ H / Real.sqrt (2 * Real.pi * A) ^ (n + 1) by positivity)
    (show 0 < 1 / (8 * A) by positivity) hR (meanVelocity (f a)) hshift hQ hgaussian
  refine ⟨htail.1, htail.2.trans_eq ?_⟩
  rw [show -(1 / (8 * A)) * R ^ 2 / 16 = -R ^ 2 / (128 * A) by ring]
  unfold profileThirdTailConstant
  ring

/-- A small third-moment tail for every actual profile, with `H` taken to be
its proved finite density supremum. Only mean and upper-temperature ceilings
remain as analytic inputs; both the cutoff and its tail estimate are supplied. -/
theorem AdmissibleProfile.small_third_moment_tail
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma)
    (a : ℝ) {U A q : ℝ} (hA : 0 < A) (hq : 0 < q)
    (hu : ∀ x, squaredSpeed (meanVelocity (f x)) ≤ U)
    (hT : ∀ x, temperature (f x) ≤ A) :
    let R := thirdTailRadius n (peakDensity f) U A q
    0 < R ∧
    Integrable (fun ξ => thirdMomentTail R (centeredSpeed (meanVelocity (f a)) ξ) (f a ξ))
      (velocityMeasure n) ∧
    (∫ ξ, thirdMomentTail R (centeredSpeed (meanVelocity (f a)) ξ) (f a ξ) ∂velocityMeasure n) ≤ q / 4 := by
  have hU : 0 ≤ U := (squaredSpeed_nonneg _).trans (hu 0)
  have hR := thirdTailRadius_spec n (hf.peakDensity_pos hMa) hU hA hq
  have htail := hf.gaussian_third_moment_tail a hA (hf.density_le_peak hMa) hu hT
    hR.1.le hR.2.1 hR.2.2.1
  exact ⟨hR.1, htail.1, htail.2.trans hR.2.2.2⟩

/-- Every admissible profile has spatially uniform centered third-moment
tails. The cutoff may depend on the profile; no external state bounds or
third-moment assumptions are required. -/
theorem AdmissibleProfile.exists_small_third_moment_tail
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma)
    {q : ℝ} (hq : 0 < q) :
    ∃ R : ℝ, 0 < R ∧ ∀ a : ℝ,
      Integrable (fun ξ => thirdMomentTail R (centeredSpeed (meanVelocity (f a)) ξ) (f a ξ))
        (velocityMeasure n) ∧
      (∫ ξ, thirdMomentTail R (centeredSpeed (meanVelocity (f a)) ξ) (f a ξ) ∂velocityMeasure n) ≤ q / 4 := by
  obtain ⟨U, A, hU, hA, hu, hT⟩ := hf.moment_ceilings hMa
  refine ⟨thirdTailRadius n (peakDensity f) U A q,
    (thirdTailRadius_spec n (hf.peakDensity_pos hMa) hU hA hq).1, ?_⟩
  intro a
  exact (hf.small_third_moment_tail hMa a hA hq hu hT).2

theorem AdmissibleProfile.centered_third_moment_integrable
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma)
    (a : ℝ) :
    Integrable (fun ξ => centeredSpeed (meanVelocity (f a)) ξ ^ 3 * f a ξ) (velocityMeasure n) := by
  obtain ⟨R, hR, htail⟩ := hf.exists_small_third_moment_tail hMa (q := 1) (by norm_num)
  exact (hf.finite_mass a).centered_third_integrable_of_tail (hf.nonnegative a)
    (meanVelocity (f a)) hR.le (htail a).1

/-- The cold-case dissipation theorem with the far-tail integrability and
estimate discharged by the actual profile's Gaussian bound. All remaining
cutoff choices are finite scalar inequalities. -/
theorem AdmissibleProfile.dissipation_of_gaussian_heat_tail
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f)
    (a : ℝ) {H U A r₀ R q B : ℝ} (hA : 0 < A)
    (hρ : ∀ x, density (f x) ≤ H)
    (hu : ∀ x, squaredSpeed (meanVelocity (f x)) ≤ U)
    (hT : ∀ x, temperature (f x) ≤ A)
    (hr₀ : 0 ≤ r₀) (hR : 0 < R) (horder : r₀ ≤ R) (hq : 0 ≤ q) (hB : 0 < B)
    (hRU : 16 * U ≤ R ^ 2) (hRA : 16 * (n + 1 : ℕ) * A ≤ R ^ 2)
    (htailBudget : H * profileThirdTailConstant n A * Real.exp (-R ^ 2 / (128 * A)) ≤ q / 4)
    (htemperature : density (f a) * temperature (f a) ≤ B)
    (hcoreRadius : r₀ * gasDimension n * B ≤ q / 4)
    (habsorb : (2 : ℝ) ^ (n + 1) * Real.exp (-r₀ ^ 2 / (8 * temperature (f a))) ≤
      q / (16 * B * R))
    (hDInt : Integrable (fun ξ => entropyDissipationDensity (f a ξ) (maxwellianSource f a ξ))
      (velocityMeasure n))
    (hheat : q ≤ ∫ ξ, centeredSpeed (meanVelocity (f a)) ξ ^ 3 * f a ξ ∂velocityMeasure n) :
    q * density (f a) / (16 * B * R) ≤
      ∫ ξ, entropyDissipationDensity (f a ξ) (maxwellianSource f a ξ) ∂velocityMeasure n := by
  have htail := hf.gaussian_third_moment_tail a hA hρ hu hT hR.le hRU hRA
  exact hf.dissipation_of_heat_tail a hr₀ hR horder hq hB htemperature hcoreRadius habsorb
    htail.1 hDInt hheat (htail.2.trans htailBudget)

end BGK

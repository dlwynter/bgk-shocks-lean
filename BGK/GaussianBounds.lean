module

public import BGK.Maxwellian

/-!
# Gaussian source envelopes without a temperature floor

Far from the mean, the Gaussian factor increases with temperature as long
as the squared radius is at least dimension times the temperature ceiling.
Thus an upper temperature bound suffices for the large-velocity estimate.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace BGK

def gaussianFactor (d : ℕ) (T S : ℝ) : ℝ :=
  1 / Real.sqrt (2 * Real.pi * T) ^ d * Real.exp (-S / (2 * T))

theorem gaussianFactor_pos (d : ℕ) {T : ℝ} (hT : 0 < T) (S : ℝ) :
    0 < gaussianFactor d T S := by
  unfold gaussianFactor
  positivity

theorem log_gaussianFactor (d : ℕ) {T : ℝ} (hT : 0 < T) (S : ℝ) :
    Real.log (gaussianFactor d T S) = -(d : ℝ) / 2 * Real.log (2 * Real.pi * T) - S / (2 * T) := by
  have hc : 0 < 2 * Real.pi * T := by positivity
  have hs : Real.sqrt (2 * Real.pi * T) ≠ 0 := (Real.sqrt_pos.2 hc).ne'
  unfold gaussianFactor
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _),
    Real.log_div one_ne_zero (pow_ne_zero _ hs), Real.log_one, Real.log_pow,
    Real.log_sqrt hc.le, Real.log_exp]
  ring

theorem gaussianFactor_temperature_mono (d : ℕ) {T A S : ℝ}
    (hT : 0 < T) (hTA : T ≤ A) (hS : (d : ℝ) * A ≤ S) :
    gaussianFactor d T S ≤ gaussianFactor d A S := by
  have hA : 0 < A := lt_of_lt_of_le hT hTA
  have hc : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have hr : 1 ≤ A / T := (le_div_iff₀ hT).mpr (by simpa using hTA)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hA hT)
  have hlogmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (d : ℝ) / 2 by positivity)
  have hcoef : (d : ℝ) / 2 ≤ S / (2 * A) := by
    apply (le_div_iff₀ (show 0 < 2 * A by positivity)).mpr
    nlinarith
  have hcoeffmul := mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hr)
  have hlogs : Real.log (2 * Real.pi * A) - Real.log (2 * Real.pi * T) = Real.log (A / T) := by
    rw [Real.log_mul hc hA.ne', Real.log_mul hc hT.ne', Real.log_div hA.ne' hT.ne']
    ring
  have hid : S / (2 * A) * (A / T - 1) = S / (2 * T) - S / (2 * A) := by
    field_simp
  apply (Real.log_le_log_iff (gaussianFactor_pos d hT S) (gaussianFactor_pos d hA S)).mp
  rw [log_gaussianFactor d hT, log_gaussianFactor d hA]
  rw [← hlogs] at hlogmul
  rw [hid] at hcoeffmul
  nlinarith

theorem squaredSpeed_shift_lower {n : ℕ} (ξ u : Velocity n) :
    squaredSpeed ξ / 2 - squaredSpeed u ≤ squaredSpeed (ξ - u) := by
  unfold squaredSpeed
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg (ξ i - 2 * u i)]

/-- An explicit source envelope, valid with arbitrarily small positive `T`.
The two radius conditions ensure separation from the mean and monotonicity
of the Gaussian factor up to the temperature ceiling `A`. -/
theorem maxwellian_gaussian_envelope {n : ℕ} {ρ H T A : ℝ}
    (hρ : 0 ≤ ρ) (hρH : ρ ≤ H) (hT : 0 < T) (hTA : T ≤ A)
    (u ξ : Velocity n)
    (hfar : 4 * squaredSpeed u ≤ squaredSpeed ξ)
    (hdim : 4 * (n + 1 : ℕ) * A ≤ squaredSpeed ξ) :
    maxwellian ρ u T ξ ≤ H / Real.sqrt (2 * Real.pi * A) ^ (n + 1) *
      Real.exp (-squaredSpeed ξ / (8 * A)) := by
  have hA : 0 < A := lt_of_lt_of_le hT hTA
  have hshift : squaredSpeed ξ / 4 ≤ squaredSpeed (ξ - u) := by
    linarith [squaredSpeed_shift_lower ξ u]
  have htail : ((n + 1 : ℕ) : ℝ) * A ≤ squaredSpeed ξ / 4 := by linarith
  have hexp : Real.exp (-squaredSpeed (ξ - u) / (2 * T)) ≤
      Real.exp (-(squaredSpeed ξ / 4) / (2 * T)) := by
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hshift) (by positivity))
  calc
    _ ≤ ρ * gaussianFactor (n + 1) T (squaredSpeed ξ / 4) := by
      unfold maxwellian gaussianFactor
      calc
        _ ≤ ρ / Real.sqrt (2 * Real.pi * T) ^ (n + 1) *
            Real.exp (-(squaredSpeed ξ / 4) / (2 * T)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = _ := by ring
    _ ≤ ρ * gaussianFactor (n + 1) A (squaredSpeed ξ / 4) :=
      mul_le_mul_of_nonneg_left (gaussianFactor_temperature_mono (n + 1) hT hTA htail) hρ
    _ ≤ H * gaussianFactor (n + 1) A (squaredSpeed ξ / 4) :=
      mul_le_mul_of_nonneg_right hρH (gaussianFactor_pos (n + 1) hA _).le
    _ = _ := by
      unfold gaussianFactor
      rw [show -(squaredSpeed ξ / 4) / (2 * A) = -squaredSpeed ξ / (8 * A) by ring]
      ring

end BGK

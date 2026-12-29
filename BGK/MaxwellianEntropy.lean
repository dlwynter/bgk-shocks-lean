module

public import BGK.Maxwellian
public import BGK.DensityMechanism

/-!
# The actual Maxwellian correction in the heat-tail entropy test

The correction is dominated by a normalized Maxwellian at temperature `4*T`.
Consequently its integral is at most `2^(n+1) * ρ * exp(-r₀²/(8*T))`,
without a lower bound on the temperature. The final theorem supplies this
estimate and its integrability to the previously conditional density mechanism.
-/

@[expose] public noncomputable section

namespace BGK

open MeasureTheory

def centeredSpeed {n : ℕ} (u ξ : Velocity n) : ℝ :=
  Real.sqrt (squaredSpeed (ξ - u))

theorem centeredSpeed_nonneg {n : ℕ} (u ξ : Velocity n) : 0 ≤ centeredSpeed u ξ :=
  Real.sqrt_nonneg _

theorem centeredSpeed_sq {n : ℕ} (u ξ : Velocity n) :
    centeredSpeed u ξ ^ 2 = squaredSpeed (ξ - u) :=
  Real.sq_sqrt (squaredSpeed_nonneg _)

theorem continuous_centeredSpeed {n : ℕ} (u : Velocity n) : Continuous (centeredSpeed u) :=
  (continuous_squaredSpeed.comp (continuous_id.sub continuous_const)).sqrt

theorem sqrt_four_temperature (T : ℝ) :
    Real.sqrt (2 * Real.pi * (4 * T)) = 2 * Real.sqrt (2 * Real.pi * T) := by
  rw [show 2 * Real.pi * (4 * T) = (2 : ℝ) ^ 2 * (2 * Real.pi * T) by ring,
    Real.sqrt_mul (sq_nonneg (2 : ℝ)), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

theorem maxwellian_heat_tilt {n : ℕ} (ρ : ℝ) (u : Velocity n) {T : ℝ}
    (hT : 0 < T) (ξ : Velocity n) :
    Real.exp (squaredSpeed (ξ - u) / (4 * T)) * maxwellian ρ u T ξ =
      (2 : ℝ) ^ (n + 1) * Real.exp (-squaredSpeed (ξ - u) / (8 * T)) *
        maxwellian ρ u (4 * T) ξ := by
  have hc : (2 : ℝ) ^ (n + 1) * (ρ / Real.sqrt (2 * Real.pi * (4 * T)) ^ (n + 1)) =
      ρ / Real.sqrt (2 * Real.pi * T) ^ (n + 1) := by
    rw [sqrt_four_temperature T, mul_pow]
    field_simp
  have he : squaredSpeed (ξ - u) / (4 * T) + (-squaredSpeed (ξ - u) / (2 * T)) =
      -squaredSpeed (ξ - u) / (8 * T) + (-squaredSpeed (ξ - u) / (2 * (4 * T))) := by ring
  calc
    _ = (ρ / Real.sqrt (2 * Real.pi * T) ^ (n + 1)) *
        Real.exp (squaredSpeed (ξ - u) / (4 * T) + (-squaredSpeed (ξ - u) / (2 * T))) := by
      rw [Real.exp_add]
      unfold maxwellian
      ring
    _ = _ := by
      rw [he, Real.exp_add, ← hc]
      unfold maxwellian
      ring

def maxwellianHeatCorrection {n : ℕ} (ρ : ℝ) (u : Velocity n) (T r₀ : ℝ)
    (ξ : Velocity n) : ℝ :=
  (Real.exp (heatEntropyTest r₀ T (centeredSpeed u ξ)) - 1) * maxwellian ρ u T ξ

theorem maxwellianHeatCorrection_nonneg {n : ℕ} {ρ T : ℝ}
    (hρ : 0 < ρ) (hT : 0 < T) (u : Velocity n) (r₀ : ℝ) (ξ : Velocity n) :
    0 ≤ maxwellianHeatCorrection ρ u T r₀ ξ := by
  apply mul_nonneg _ (maxwellian_pos hρ hT u ξ).le
  apply sub_nonneg.mpr
  apply Real.one_le_exp_iff.mpr
  unfold heatEntropyTest
  split_ifs <;> positivity

theorem maxwellianHeatCorrection_measurable {n : ℕ} (ρ : ℝ) (u : Velocity n) (T r₀ : ℝ) :
    Measurable (maxwellianHeatCorrection ρ u T r₀) := by
  have hs := (continuous_centeredSpeed u).measurable
  have hφ : Measurable (fun ξ => heatEntropyTest r₀ T (centeredSpeed u ξ)) := by
    exact Measurable.ite (measurableSet_le measurable_const hs)
      (hs.pow_const 2 |>.div_const (4 * T)) measurable_const
  exact (Real.continuous_exp.measurable.comp hφ |>.sub measurable_const).mul
    (continuous_maxwellian ρ u T).measurable

theorem maxwellianHeatCorrection_le {n : ℕ} {ρ T r₀ : ℝ}
    (hρ : 0 < ρ) (hT : 0 < T) (hr₀ : 0 ≤ r₀) (u ξ : Velocity n) :
    maxwellianHeatCorrection ρ u T r₀ ξ ≤
      ((2 : ℝ) ^ (n + 1) * Real.exp (-r₀ ^ 2 / (8 * T))) * maxwellian ρ u (4 * T) ξ := by
  unfold maxwellianHeatCorrection heatEntropyTest
  split_ifs with hcut
  · have hsq : r₀ ^ 2 ≤ squaredSpeed (ξ - u) := by
      nlinarith [centeredSpeed_sq u ξ, centeredSpeed_nonneg u ξ]
    calc
      _ ≤ Real.exp (centeredSpeed u ξ ^ 2 / (4 * T)) * maxwellian ρ u T ξ := by
        exact mul_le_mul_of_nonneg_right (by linarith) (maxwellian_pos hρ hT u ξ).le
      _ = (2 : ℝ) ^ (n + 1) * Real.exp (-squaredSpeed (ξ - u) / (8 * T)) *
          maxwellian ρ u (4 * T) ξ := by
        rw [centeredSpeed_sq, maxwellian_heat_tilt ρ u hT ξ]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (maxwellian_pos hρ (by positivity) u ξ).le
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity))
  · simp only [Real.exp_zero, sub_self, zero_mul]
    exact mul_nonneg (by positivity) (maxwellian_pos hρ (by positivity) u ξ).le

theorem maxwellianHeatCorrection_integrable {n : ℕ} {ρ T r₀ : ℝ}
    (hρ : 0 < ρ) (hT : 0 < T) (hr₀ : 0 ≤ r₀) (u : Velocity n) :
    Integrable (maxwellianHeatCorrection ρ u T r₀) (velocityMeasure n) := by
  apply ((maxwellian_integrable ρ u (show 0 < 4 * T by positivity)).const_mul
    ((2 : ℝ) ^ (n + 1) * Real.exp (-r₀ ^ 2 / (8 * T)))).mono_nonneg
    (maxwellianHeatCorrection_measurable ρ u T r₀).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (maxwellianHeatCorrection_nonneg hρ hT u r₀)
  · exact Filter.Eventually.of_forall (maxwellianHeatCorrection_le hρ hT hr₀ u)

theorem maxwellianHeatCorrection_integral_le {n : ℕ} {ρ T r₀ : ℝ}
    (hρ : 0 < ρ) (hT : 0 < T) (hr₀ : 0 ≤ r₀) (u : Velocity n) :
    (∫ ξ, maxwellianHeatCorrection ρ u T r₀ ξ ∂velocityMeasure n) ≤
      (2 : ℝ) ^ (n + 1) * ρ * Real.exp (-r₀ ^ 2 / (8 * T)) := by
  have h := integral_mono_ae (maxwellianHeatCorrection_integrable hρ hT hr₀ u)
    ((maxwellian_integrable ρ u (show 0 < 4 * T by positivity)).const_mul
      ((2 : ℝ) ^ (n + 1) * Real.exp (-r₀ ^ 2 / (8 * T))))
    (Filter.Eventually.of_forall (maxwellianHeatCorrection_le hρ hT hr₀ u))
  rw [integral_const_mul, show (∫ ξ, maxwellian ρ u (4 * T) ξ ∂velocityMeasure n) = ρ from
    maxwellian_mass ρ u (by positivity)] at h
  nlinarith [h]

/-- The heat-tail mechanism for the actual Maxwellian. The correction integral
and its integrability are now conclusions of Gaussian analysis. Only the
explicit scalar absorption inequality remains as an input for this step. -/
theorem dissipation_from_maxwellian_heat_tail
    {n : ℕ} (f : Velocity n → ℝ) (u : Velocity n)
    {r₀ R q ρ T B : ℝ} (hR : 0 < R) (hr₀ : 0 ≤ r₀) (horder : r₀ ≤ R)
    (hT : 0 < T) (hB : 0 < B) (hρ : 0 < ρ) (hq : 0 ≤ q)
    (hf : ∀ᵐ ξ ∂velocityMeasure n, 0 < f ξ)
    (hcoreInt : Integrable (fun ξ => thirdMomentCore r₀ (centeredSpeed u ξ) (f ξ)) (velocityMeasure n))
    (hmiddleInt : Integrable (fun ξ => thirdMomentMiddle r₀ R (centeredSpeed u ξ) (f ξ))
      (velocityMeasure n))
    (htailInt : Integrable (fun ξ => thirdMomentTail R (centeredSpeed u ξ) (f ξ)) (velocityMeasure n))
    (houtsideInt : Integrable (fun ξ => secondMomentOutside r₀ (centeredSpeed u ξ) (f ξ))
      (velocityMeasure n))
    (hDInt : Integrable (fun ξ => entropyDissipationDensity (f ξ) (maxwellian ρ u T ξ))
      (velocityMeasure n))
    (hheat : q ≤ ∫ ξ, centeredSpeed u ξ ^ 3 * f ξ ∂velocityMeasure n)
    (hcore : (∫ ξ, thirdMomentCore r₀ (centeredSpeed u ξ) (f ξ) ∂velocityMeasure n) ≤ q / 4)
    (htail : (∫ ξ, thirdMomentTail R (centeredSpeed u ξ) (f ξ) ∂velocityMeasure n) ≤ q / 4)
    (htemperature : ρ * T ≤ B)
    (habsorb : (2 : ℝ) ^ (n + 1) * Real.exp (-r₀ ^ 2 / (8 * T)) ≤ q / (16 * B * R)) :
    q * ρ / (16 * B * R) ≤
      ∫ ξ, entropyDissipationDensity (f ξ) (maxwellian ρ u T ξ) ∂velocityMeasure n := by
  apply dissipation_from_heat_tail (velocityMeasure n) (centeredSpeed u) f (maxwellian ρ u T)
    hR horder hT hB hρ.le hq
    (Filter.Eventually.of_forall (centeredSpeed_nonneg u)) hf
    (Filter.Eventually.of_forall (maxwellian_pos hρ hT u))
    hcoreInt hmiddleInt htailInt houtsideInt hDInt
    (maxwellianHeatCorrection_integrable hρ hT hr₀ u)
    hheat hcore htail htemperature
  have hb := mul_le_mul_of_nonneg_right habsorb hρ.le
  have hc := maxwellianHeatCorrection_integral_le hρ hT hr₀ u
  dsimp [maxwellianHeatCorrection] at hc
  calc
    _ ≤ (2 : ℝ) ^ (n + 1) * ρ * Real.exp (-r₀ ^ 2 / (8 * T)) := hc
    _ ≤ q * ρ / (16 * B * R) := by convert hb using 1 <;> ring

end BGK

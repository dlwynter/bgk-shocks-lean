module

public import BGK.NaturalKernelMoments
public import BGK.KineticFourierModes
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # The spatial characteristic kernel and all its absolute moments

The grazing velocity is assigned the zero density; its transport operator
is the identity and must be treated separately. Every nonzero velocity has
the actual integrable spatial density constructed here.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology

def flightDensity (s : ℝ) : ℝ := (Ioi (0 : ℝ)).indicator (fun t => Real.exp (-t)) s

def characteristicKernel (v r : ℝ) : ℝ := |v|⁻¹ * flightDensity (r / v)

theorem flightDensity_nonneg (s : ℝ) : 0 ≤ flightDensity s := by
  unfold flightDensity
  exact indicator_nonneg (fun _ _ => (Real.exp_pos _).le) s

theorem characteristicKernel_nonneg (v r : ℝ) : 0 ≤ characteristicKernel v r :=
  mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (flightDensity_nonneg _)

theorem characteristicKernel_zero (r : ℝ) : characteristicKernel 0 r = 0 := by
  simp [characteristicKernel]

theorem characteristicKernel_formula (v r : ℝ) :
    characteristicKernel v r = if 0 < r / v then Real.exp (-r / v) / |v| else 0 := by
  unfold characteristicKernel flightDensity
  simp only [indicator, mem_Ioi]
  split_ifs <;> simp [div_eq_mul_inv, mul_comm]

section ChangeVariables

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem characteristicKernel_smul_pullback {v : ℝ} (hv : v ≠ 0) (f : ℝ → E) :
    (fun r => characteristicKernel v r • f r) =
      fun r => |v|⁻¹ • (Ioi (0 : ℝ)).indicator (fun s => Real.exp (-s) • f (v * s)) (r / v) := by
  funext r
  unfold characteristicKernel flightDensity
  by_cases h : r / v ∈ Ioi (0 : ℝ)
  · simp only [indicator_of_mem h, smul_smul]
    rw [mul_div_cancel₀ _ hv]
  · simp only [indicator_of_notMem h, mul_zero, zero_smul, smul_zero]

/-- Exact integrability equivalence under the spatial/flight dilation. -/
theorem characteristicKernel_smul_integrable_iff {v : ℝ} (hv : v ≠ 0) (f : ℝ → E) :
    Integrable (fun r => characteristicKernel v r • f r) ↔
      IntegrableOn (fun s => Real.exp (-s) • f (v * s)) (Ioi (0 : ℝ)) := by
  rw [characteristicKernel_smul_pullback hv]
  change Integrable (|v|⁻¹ • (fun r => (Ioi (0 : ℝ)).indicator (fun s => Real.exp (-s) • f (v * s)) (r / v))) ↔ _
  rw [integrable_smul_iff (inv_ne_zero (abs_ne_zero.mpr hv))]
  rw [integrable_comp_div_iff _ hv, integrable_indicator_iff measurableSet_Ioi]

/-- The actual spatial kernel integral is the actual flight-time integral. -/
theorem characteristicKernel_smul_integral {v : ℝ} (hv : v ≠ 0) (f : ℝ → E) :
    (∫ r, characteristicKernel v r • f r) =
      ∫ s in Ioi (0 : ℝ), Real.exp (-s) • f (v * s) := by
  rw [characteristicKernel_smul_pullback hv, integral_smul, Measure.integral_comp_div,
    smul_smul, inv_mul_cancel₀ (abs_ne_zero.mpr hv), one_smul, integral_indicator measurableSet_Ioi]

end ChangeVariables

theorem characteristicKernel_moment_integrable {v : ℝ} (hv : v ≠ 0) (m : ℕ) :
    Integrable (fun r => characteristicKernel v r * |r| ^ m) := by
  change Integrable (fun r => characteristicKernel v r • |r| ^ m)
  rw [characteristicKernel_smul_integrable_iff hv]
  have hi := (exponential_flight_moment_integrable m).const_mul (|v| ^ m)
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  simp only [mem_Ioi] at hs
  simp only [smul_eq_mul, abs_mul, abs_of_pos hs, mul_pow]
  ring

theorem characteristicKernel_moment {v : ℝ} (hv : v ≠ 0) (m : ℕ) :
    (∫ r, characteristicKernel v r * |r| ^ m) = |v| ^ m * (m.factorial : ℝ) := by
  change (∫ r, characteristicKernel v r • |r| ^ m) = _
  rw [characteristicKernel_smul_integral hv]
  have he : (∫ s in Ioi (0 : ℝ), Real.exp (-s) • |v * s| ^ m) =
      ∫ s in Ioi (0 : ℝ), |v| ^ m * (Real.exp (-s) * s ^ m) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simp only [mem_Ioi] at hs
    simp only [smul_eq_mul, abs_mul, abs_of_pos hs, mul_pow]
    ring
  rw [he, integral_const_mul, exponential_flight_moment]

theorem characteristicKernel_integrable {v : ℝ} (hv : v ≠ 0) : Integrable (characteristicKernel v) := by
  simpa only [pow_zero, mul_one] using characteristicKernel_moment_integrable hv 0

theorem characteristicKernel_mass {v : ℝ} (hv : v ≠ 0) : (∫ r, characteristicKernel v r) = 1 := by
  simpa only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one] using characteristicKernel_moment hv 0

theorem measurable_flightDensity : Measurable flightDensity :=
  (Real.continuous_exp.comp continuous_neg).measurable.indicator measurableSet_Ioi

theorem measurable_characteristicKernel : Measurable (fun z : ℝ × ℝ => characteristicKernel z.1 z.2) := by
  have hAbs : Measurable (fun z : ℝ × ℝ => |z.1|) := continuous_fst.abs.measurable
  exact hAbs.inv.mul (measurable_flightDensity.comp (measurable_snd.div measurable_fst))

theorem characteristicKernel_moment_integrable_all (v : ℝ) (m : ℕ) :
    Integrable (fun r => characteristicKernel v r * |r| ^ m) := by
  by_cases hv : v = 0
  · subst v
    simp only [characteristicKernel_zero, zero_mul]
    exact integrable_zero _ _ _
  · exact characteristicKernel_moment_integrable hv m

theorem characteristicKernel_transport {v : ℝ} (hv : v ≠ 0) (q : ℝ → ℝ) (x : ℝ) :
    (∫ r, characteristicKernel v r * q (x - r)) = transportAverage v q x := by
  exact characteristicKernel_smul_integral hv (fun r => q (x - r))

theorem characteristicKernel_transport_integrable {v : ℝ} (hv : v ≠ 0) {q : ℝ → ℝ} {C : ℝ}
    (hq : Continuous q) (hC : ∀ y, |q y| ≤ C) (x : ℝ) :
    Integrable (fun r => characteristicKernel v r * q (x - r)) := by
  exact (characteristicKernel_smul_integrable_iff hv (fun r => q (x - r))).mpr
    (transportAverage_integrable v x hq hC)

end BGK

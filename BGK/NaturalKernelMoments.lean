module

public import BGK.GaussianOperators
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Every polynomial displacement moment of the Maxwellian derivative kernels

The displacement along a characteristic is `s * ξ₀`, with `s > 0`.
Gaussian domination controls every velocity power, and the flight-time
integral contributes exactly a factorial. The majorants are uniform over
the stated band of natural states and over all spatial positions.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology

theorem polynomial_gaussian_integrable {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (r : ℕ) :
    Integrable (fun ξ : Velocity n => (1 + squaredSpeed ξ) ^ r * Real.exp (-κ * squaredSpeed ξ))
      (velocityMeasure n) := by
  have hG : Integrable (fun ξ : Velocity n => Real.exp (-(κ / 2) * squaredSpeed ξ))
      (velocityMeasure n) := by
    simpa only [sub_zero] using gaussian_integrable (show 0 < κ / 2 by positivity) (0 : Velocity n)
  let C : ℝ := (r.factorial : ℝ) * Real.exp (κ / 2) / (κ / 2) ^ r
  apply (hG.const_mul C).mono_nonneg
    (((continuous_const.add continuous_squaredSpeed).pow r).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_squaredSpeed))).aestronglyMeasurable
  · exact Eventually.of_forall fun ξ => by
      change 0 ≤ (1 + squaredSpeed ξ) ^ r * Real.exp (-κ * squaredSpeed ξ)
      have := squaredSpeed_nonneg ξ
      positivity
  · exact Eventually.of_forall fun ξ => by
      have hp := polynomial_exp_bound (show 0 < κ / 2 by positivity) (squaredSpeed_nonneg ξ) r
      have he : Real.exp (-κ * squaredSpeed ξ) =
          Real.exp (-(κ / 2) * squaredSpeed ξ) * Real.exp (-(κ / 2) * squaredSpeed ξ) := by
        rw [← Real.exp_add]
        congr 1
        ring
      change (1 + squaredSpeed ξ) ^ r * Real.exp (-κ * squaredSpeed ξ) ≤ _
      rw [he, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le

theorem abs_coordinate_le_one_add_squaredSpeed {n : ℕ} (ξ : Velocity n) (i : Fin (n + 1)) :
    |ξ i| ≤ 1 + squaredSpeed ξ :=
  (abs_coordinate_le_one_add_sq ξ i).trans (add_le_add le_rfl (coordinate_square_le_squaredSpeed ξ i))

theorem abs_momentWeight_le_one_add_squaredSpeed {n : ℕ} (i : MomentIndex n) (ξ : Velocity n) :
    |momentWeight i ξ| ≤ 1 + squaredSpeed ξ := by
  cases i with
  | mass => simp only [momentWeight, abs_one]; linarith [squaredSpeed_nonneg ξ]
  | momentum i => exact abs_coordinate_le_one_add_squaredSpeed ξ i
  | energy =>
    change |squaredSpeed ξ / 2| ≤ _
    rw [abs_of_nonneg (show 0 ≤ squaredSpeed ξ / 2 by positivity [squaredSpeed_nonneg ξ])]
    linarith [squaredSpeed_nonneg ξ]

theorem characteristic_polynomial_weight_bound {n : ℕ} (r : ℕ) (i : MomentIndex n) (ξ : Velocity n) :
    |ξ 0| ^ r * (1 + |ξ 0|) * |momentWeight i ξ| ≤ 2 * (1 + squaredSpeed ξ) ^ (r + 2) := by
  have hS := squaredSpeed_nonneg ξ
  have hv := abs_coordinate_le_one_add_squaredSpeed ξ 0
  have hm := abs_momentWeight_le_one_add_squaredSpeed i ξ
  calc
    _ ≤ (1 + squaredSpeed ξ) ^ r * (2 * (1 + squaredSpeed ξ)) * (1 + squaredSpeed ξ) := by
      exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hv r)
        (by linarith) (by positivity) (by positivity)) hm (abs_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; ring

theorem characteristic_polynomial_gaussian_integrable {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (r : ℕ) (i : MomentIndex n) :
    Integrable (fun ξ => |ξ 0| ^ r * (1 + |ξ 0|) * |momentWeight i ξ| *
      Real.exp (-κ * squaredSpeed ξ)) (velocityMeasure n) := by
  apply ((polynomial_gaussian_integrable hκ (r + 2)).const_mul 2).mono_nonneg
    (((((continuous_apply 0).abs.pow r).mul (continuous_const.add (continuous_apply 0).abs)).mul
      (continuous_momentWeight i).abs).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_squaredSpeed))).aestronglyMeasurable
  · exact Eventually.of_forall fun ξ => by
      change 0 ≤ |ξ 0| ^ r * (1 + |ξ 0|) * |momentWeight i ξ| * Real.exp (-κ * squaredSpeed ξ)
      positivity
  · exact Eventually.of_forall fun ξ => by
      change |ξ 0| ^ r * (1 + |ξ 0|) * |momentWeight i ξ| * Real.exp (-κ * squaredSpeed ξ) ≤ _
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (characteristic_polynomial_weight_bound r i ξ) (Real.exp_pos (-κ * squaredSpeed ξ)).le

def naturalDerivativeEnvelope (n : ℕ) (κ H : ℝ) (q : ℕ) (ξ : Velocity n) : ℝ :=
  naturalDerivativeBound n κ H q * Real.exp (-κ * squaredSpeed ξ)

theorem naturalDerivativeEnvelope_nonneg {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (H : ℝ)
    (q : ℕ) (ξ : Velocity n) : 0 ≤ naturalDerivativeEnvelope n κ H q ξ :=
  mul_nonneg (naturalDerivativeBound_pos n hκ H q).le (Real.exp_pos _).le

theorem naturalDifferential_le_envelope {n : ℕ} {κ H : ℝ} (hκ : 0 < κ) {a : NaturalState n}
    (ha : a ∈ naturalBand n κ H) (q : ℕ) (h : Fin q → NaturalState n) (ξ : Velocity n) :
    |naturalDifferential q a h ξ| ≤ naturalDerivativeEnvelope n κ H q ξ * ∏ j, ‖h j‖ := by
  have hb := naturalDifferential_gaussian_bound hκ ha.1 ha.2 q h ξ
  have hb' := mul_le_mul_of_nonneg_right hb (Real.exp_pos (-κ * squaredSpeed ξ)).le
  have he : Real.exp (κ * squaredSpeed ξ) * Real.exp (-κ * squaredSpeed ξ) = 1 := by
    rw [← Real.exp_add]
    simp only [neg_mul, add_neg_cancel, Real.exp_zero]
  rw [mul_assoc, he, mul_one] at hb'
  simpa only [naturalDerivativeEnvelope, mul_right_comm] using hb'

theorem naturalDerivativeEnvelope_kernel_integrable {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (H : ℝ) (q r : ℕ) (i : MomentIndex n) :
    Integrable (fun ξ => |ξ 0| ^ r * (1 + |ξ 0|) * |momentWeight i ξ| *
      naturalDerivativeEnvelope n κ H q ξ) (velocityMeasure n) := by
  convert (characteristic_polynomial_gaussian_integrable hκ r i).const_mul
    (naturalDerivativeBound n κ H q) using 1
  funext ξ
  unfold naturalDerivativeEnvelope
  ring

theorem exponential_flight_moment_integrable (r : ℕ) :
    IntegrableOn (fun s : ℝ => Real.exp (-s) * s ^ r) (Ioi 0) := by
  simpa only [add_sub_cancel_right, Real.rpow_natCast] using
    Real.GammaIntegral_convergent (show 0 < (r : ℝ) + 1 by positivity)

theorem exponential_flight_moment (r : ℕ) :
    (∫ s : ℝ in Ioi 0, Real.exp (-s) * s ^ r) = (r.factorial : ℝ) := by
  have hg := Real.Gamma_eq_integral (show 0 < (r : ℝ) + 1 by positivity)
  rw [Real.Gamma_nat_eq_factorial] at hg
  simpa only [add_sub_cancel_right, Real.rpow_natCast] using hg.symm

/-- A joint velocity/flight-time majorant for the order-`q` state
derivative with the order-`r` absolute displacement weight. -/
def naturalFlightMajorant (n : ℕ) (κ H : ℝ) (q r : ℕ) (i : MomentIndex n)
    (z : Velocity n × ℝ) : ℝ :=
  (|z.1 0| ^ r * (1 + |z.1 0|) * |momentWeight i z.1| * naturalDerivativeEnvelope n κ H q z.1) *
    (Real.exp (-z.2) * z.2 ^ r)

theorem naturalFlightMajorant_integrable {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (H : ℝ) (q r : ℕ) (i : MomentIndex n) :
    Integrable (naturalFlightMajorant n κ H q r i)
      ((velocityMeasure n).prod (volume.restrict (Ioi (0 : ℝ)))) :=
  (naturalDerivativeEnvelope_kernel_integrable hκ H q r i).mul_prod
    (exponential_flight_moment_integrable r)

theorem naturalFlightMajorant_integral {n : ℕ} {κ : ℝ}
    (H : ℝ) (q r : ℕ) (i : MomentIndex n) :
    (∫ z, naturalFlightMajorant n κ H q r i z
      ∂((velocityMeasure n).prod (volume.restrict (Ioi (0 : ℝ))))) =
      (r.factorial : ℝ) * ∫ ξ, |ξ 0| ^ r * (1 + |ξ 0|) * |momentWeight i ξ| *
        naturalDerivativeEnvelope n κ H q ξ ∂velocityMeasure n := by
  let : SFinite (velocityMeasure n) := by unfold velocityMeasure; infer_instance
  unfold naturalFlightMajorant
  rw [integral_prod_mul (fun ξ => |ξ 0| ^ r * (1 + |ξ 0|) * |momentWeight i ξ| *
    naturalDerivativeEnvelope n κ H q ξ) (fun s : ℝ => Real.exp (-s) * s ^ r),
    exponential_flight_moment, mul_comm]

theorem naturalFlightDerivative_bound {n : ℕ} {κ H : ℝ} (hκ : 0 < κ)
    (A : ℝ → NaturalState n) (hA : ∀ x, A x ∈ naturalBand n κ H)
    (q r : ℕ) (i : MomentIndex n) (h : Fin q → NaturalState n) (x : ℝ) (ξ : Velocity n)
    {s : ℝ} (hs : 0 ≤ s) :
    |ξ 0 * s| ^ r * (1 + |ξ 0|) * |momentWeight i ξ| * Real.exp (-s) *
      |naturalDifferential q (A (x - ξ 0 * s)) h ξ| ≤
      naturalFlightMajorant n κ H q r i (ξ, s) * ∏ j, ‖h j‖ := by
  have hd := naturalDifferential_le_envelope hκ (hA (x - ξ 0 * s)) q h ξ
  calc
    _ ≤ |ξ 0 * s| ^ r * (1 + |ξ 0|) * |momentWeight i ξ| * Real.exp (-s) *
      (naturalDerivativeEnvelope n κ H q ξ * ∏ j, ‖h j‖) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by
      rw [abs_mul, abs_of_nonneg hs, mul_pow]
      unfold naturalFlightMajorant
      ring

end BGK

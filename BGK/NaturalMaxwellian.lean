module

public import BGK.KineticReconstruction
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Natural Maxwellian coordinates and uniform Gaussian derivative bounds

The natural variables are `(a,b,c)` and the source is
`exp(a + b · ξ - c |ξ|²)`. The physical Maxwellian is identified with this
formula below. All state derivatives are explicit products of the affine
phase; no differentiability or Gaussian majorant is postulated.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology ContDiff

abbrev NaturalState (n : ℕ) := ℝ × (Velocity n × ℝ)

def naturalPhase {n : ℕ} (a : NaturalState n) (ξ : Velocity n) : ℝ :=
  a.1 + ∑ i, a.2.1 i * ξ i - a.2.2 * squaredSpeed ξ

def naturalMaxwellian {n : ℕ} (a : NaturalState n) (ξ : Velocity n) : ℝ :=
  Real.exp (naturalPhase a ξ)

def naturalPhaseWeight {n : ℕ} (ξ : Velocity n) : ℝ :=
  (gasDimension n + 2) * (1 + squaredSpeed ξ)

theorem naturalState_scalar_bound {n : ℕ} (a : NaturalState n) : |a.1| ≤ ‖a‖ := norm_fst_le a

theorem naturalState_vector_bound {n : ℕ} (a : NaturalState n) (i : Fin (n + 1)) :
    |a.2.1 i| ≤ ‖a‖ :=
  (norm_le_pi_norm a.2.1 i).trans ((norm_fst_le a.2).trans (norm_snd_le a))

theorem naturalState_temperature_bound {n : ℕ} (a : NaturalState n) : |a.2.2| ≤ ‖a‖ :=
  (norm_snd_le a.2).trans (norm_snd_le a)

theorem naturalPhaseWeight_pos {n : ℕ} (ξ : Velocity n) : 0 < naturalPhaseWeight ξ := by
  have := gasDimension_ge_one n
  have := squaredSpeed_nonneg ξ
  unfold naturalPhaseWeight
  positivity

theorem abs_coordinate_le_one_add_sq {n : ℕ} (ξ : Velocity n) (i : Fin (n + 1)) :
    |ξ i| ≤ 1 + ξ i ^ 2 := by nlinarith [sq_nonneg (|ξ i| - 1), sq_abs (ξ i)]

theorem abs_naturalPhase_le {n : ℕ} (a : NaturalState n) (ξ : Velocity n) :
    |naturalPhase a ξ| ≤ ‖a‖ * naturalPhaseWeight ξ := by
  have hs : |∑ i, a.2.1 i * ξ i| ≤ ‖a‖ * (gasDimension n + squaredSpeed ξ) := by
    calc
      _ ≤ ∑ i, |a.2.1 i * ξ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ‖a‖ * (1 + ξ i ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul (naturalState_vector_bound a i) (abs_coordinate_le_one_add_sq ξ i)
          (abs_nonneg _) (norm_nonneg _)
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        simp [gasDimension, squaredSpeed]
  have hc : |a.2.2 * squaredSpeed ξ| ≤ ‖a‖ * squaredSpeed ξ := by
    rw [abs_mul, abs_of_nonneg (squaredSpeed_nonneg ξ)]
    exact mul_le_mul_of_nonneg_right (naturalState_temperature_bound a) (squaredSpeed_nonneg ξ)
  unfold naturalPhase
  calc
    _ ≤ (|a.1| + |∑ i, a.2.1 i * ξ i|) + |a.2.2 * squaredSpeed ξ| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ ‖a‖ + ‖a‖ * (gasDimension n + squaredSpeed ξ) + ‖a‖ * squaredSpeed ξ :=
      add_le_add (add_le_add (naturalState_scalar_bound a) hs) hc
    _ ≤ _ := by
      unfold naturalPhaseWeight
      nlinarith [norm_nonneg a, mul_nonneg (norm_nonneg a) (squaredSpeed_nonneg ξ),
        mul_nonneg (norm_nonneg a) (show 0 ≤ gasDimension n * squaredSpeed ξ by
          exact mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans (gasDimension_ge_one n)) (squaredSpeed_nonneg ξ))]

def naturalPhaseL {n : ℕ} (ξ : Velocity n) : NaturalState n →L[ℝ] ℝ := by
  let L : NaturalState n →ₗ[ℝ] ℝ :=
    { toFun := fun a => naturalPhase a ξ
      map_add' := by
        intro a b
        simp only [naturalPhase, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := by
        intro r a
        simp only [naturalPhase, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          mul_assoc, ← Finset.mul_sum, RingHom.id_apply]
        ring }
  exact L.mkContinuous (naturalPhaseWeight ξ) (fun a => by
    change |naturalPhase a ξ| ≤ naturalPhaseWeight ξ * ‖a‖
    simpa only [Real.norm_eq_abs, mul_comm] using abs_naturalPhase_le a ξ)

theorem naturalPhaseL_apply {n : ℕ} (ξ : Velocity n) (a : NaturalState n) :
    naturalPhaseL ξ a = naturalPhase a ξ := rfl

theorem continuous_naturalPhase {n : ℕ} :
    Continuous (fun z : NaturalState n × Velocity n => naturalPhase z.1 z.2) := by
  unfold naturalPhase squaredSpeed
  fun_prop

theorem hasFDerivAt_naturalMaxwellian {n : ℕ} (a : NaturalState n) (ξ : Velocity n) :
    HasFDerivAt (fun b => naturalMaxwellian b ξ)
      (naturalMaxwellian a ξ • naturalPhaseL ξ) a := by
  exact (naturalPhaseL ξ).hasFDerivAt.exp

theorem contDiff_naturalMaxwellian {n : ℕ} (ξ : Velocity n) :
    ContDiff ℝ ∞ (fun a : NaturalState n => naturalMaxwellian a ξ) :=
  Real.contDiff_exp.comp (naturalPhaseL ξ).contDiff

def physicalToNatural {n : ℕ} (ρ : ℝ) (u : Velocity n) (T : ℝ) : NaturalState n :=
  (Real.log (ρ / Real.sqrt (2 * Real.pi * T) ^ (n + 1)) - squaredSpeed u / (2 * T),
    (fun i => u i / T, 1 / (2 * T)))

theorem naturalPhase_physicalToNatural {n : ℕ} (ρ : ℝ) (u ξ : Velocity n) (T : ℝ) :
    naturalPhase (physicalToNatural ρ u T) ξ =
      Real.log (ρ / Real.sqrt (2 * Real.pi * T) ^ (n + 1)) - squaredSpeed (ξ - u) / (2 * T) := by
  have hpoint (i : Fin (n + 1)) :
      u i / T * ξ i - u i ^ 2 / (2 * T) - (1 / (2 * T)) * ξ i ^ 2 =
        -(ξ i - u i) ^ 2 / (2 * T) := by ring
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ => hpoint i)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_neg_distrib, neg_div] at hsum
  simp only [naturalPhase, physicalToNatural, squaredSpeed, Pi.sub_apply]
  linarith

theorem naturalMaxwellian_physicalToNatural {n : ℕ} {ρ T : ℝ}
    (hρ : 0 < ρ) (hT : 0 < T) (u : Velocity n) (ξ : Velocity n) :
    naturalMaxwellian (physicalToNatural ρ u T) ξ = maxwellian ρ u T ξ := by
  have hcoef : 0 < ρ / Real.sqrt (2 * Real.pi * T) ^ (n + 1) := by positivity
  unfold naturalMaxwellian
  rw [naturalPhase_physicalToNatural, Real.exp_sub, Real.exp_log hcoef]
  unfold maxwellian
  rw [neg_div, Real.exp_neg]
  rfl

/-- A polynomial of any degree can be absorbed into a Gaussian, with an
explicit bound. This controls state derivatives of every finite order. -/
theorem polynomial_exp_bound {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (q : ℕ) :
    (1 + s) ^ q * Real.exp (-c * s) ≤ (q.factorial : ℝ) * Real.exp c / c ^ q := by
  have hf : 0 < (q.factorial : ℝ) := by exact_mod_cast q.factorial_pos
  have hp := Real.pow_div_factorial_le_exp (c * (1 + s)) (show 0 ≤ c * (1 + s) by positivity) q
  have h := mul_le_mul_of_nonneg_right hp
    (show 0 ≤ Real.exp (-c * s) * ((q.factorial : ℝ) / c ^ q) by positivity)
  have hl : ((c * (1 + s)) ^ q / (q.factorial : ℝ)) *
      (Real.exp (-c * s) * ((q.factorial : ℝ) / c ^ q)) = (1 + s) ^ q * Real.exp (-c * s) := by
    rw [mul_pow]
    field_simp
  have hr : Real.exp (c * (1 + s)) * (Real.exp (-c * s) * ((q.factorial : ℝ) / c ^ q)) =
      (q.factorial : ℝ) * Real.exp c / c ^ q := by
    rw [← mul_assoc, ← Real.exp_add, show c * (1 + s) + -c * s = c by ring]
    ring
  rwa [hl, hr] at h

def naturalGaussianConstant (n : ℕ) (κ H : ℝ) : ℝ :=
  Real.exp (H + gasDimension n * H ^ 2 / (2 * κ))

theorem naturalPhase_gaussian_bound {n : ℕ} {a : NaturalState n} {κ H : ℝ}
    (hκ : 0 < κ) (ha : ‖a‖ ≤ H) (hc : 2 * κ ≤ a.2.2) (ξ : Velocity n) :
    naturalPhase a ξ + κ * squaredSpeed ξ ≤
      H + gasDimension n * H ^ 2 / (2 * κ) - (κ / 2) * squaredSpeed ξ := by
  have hH : 0 ≤ H := (norm_nonneg a).trans ha
  have hb (i : Fin (n + 1)) : a.2.1 i * ξ i ≤ H ^ 2 / (2 * κ) + (κ / 2) * ξ i ^ 2 := by
    have hbi := (naturalState_vector_bound a i).trans ha
    have hbisq : (a.2.1 i) ^ 2 ≤ H ^ 2 := by
      nlinarith [mul_self_le_mul_self (abs_nonneg (a.2.1 i)) hbi, sq_abs (a.2.1 i)]
    have hd : (H ^ 2 / (2 * κ)) * (2 * κ) = H ^ 2 := div_mul_cancel₀ _ (by positivity)
    nlinarith [sq_nonneg (a.2.1 i - κ * ξ i)]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hb i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have h0 := (le_abs_self a.1).trans ((naturalState_scalar_bound a).trans ha)
  have hT := mul_le_mul_of_nonneg_right hc (squaredSpeed_nonneg ξ)
  unfold naturalPhase
  change a.1 + ∑ i, a.2.1 i * ξ i - a.2.2 * squaredSpeed ξ + κ * squaredSpeed ξ ≤ _
  change gasDimension n * (H ^ 2 / (2 * κ)) + (κ / 2) * squaredSpeed ξ ≥
    ∑ i, a.2.1 i * ξ i at hsum
  rw [mul_div_assoc]
  linarith

theorem naturalMaxwellian_gaussian_bound {n : ℕ} {a : NaturalState n} {κ H : ℝ}
    (hκ : 0 < κ) (ha : ‖a‖ ≤ H) (hc : 2 * κ ≤ a.2.2) (ξ : Velocity n) :
    naturalMaxwellian a ξ * Real.exp (κ * squaredSpeed ξ) ≤
      naturalGaussianConstant n κ H * Real.exp (-(κ / 2) * squaredSpeed ξ) := by
  unfold naturalMaxwellian naturalGaussianConstant
  rw [← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by simpa only [sub_eq_add_neg, neg_mul] using naturalPhase_gaussian_bound hκ ha hc ξ)

def naturalDifferential {n : ℕ} (q : ℕ) (a : NaturalState n) (h : Fin q → NaturalState n)
    (ξ : Velocity n) : ℝ := naturalMaxwellian a ξ * ∏ j, naturalPhase (h j) ξ

def naturalDerivativeBound (n : ℕ) (κ H : ℝ) (q : ℕ) : ℝ :=
  naturalGaussianConstant n κ H * (gasDimension n + 2) ^ q *
    ((q.factorial : ℝ) * Real.exp (κ / 2) / (κ / 2) ^ q)

theorem naturalDerivativeBound_pos (n : ℕ) {κ : ℝ} (hκ : 0 < κ) (H : ℝ) (q : ℕ) :
    0 < naturalDerivativeBound n κ H q := by
  unfold naturalDerivativeBound naturalGaussianConstant
  have := gasDimension_ge_one n
  have hf : 0 < (q.factorial : ℝ) := by exact_mod_cast q.factorial_pos
  positivity

theorem naturalPhase_product_gaussian_bound {n : ℕ} {κ H : ℝ}
    (hκ : 0 < κ) (q : ℕ) (h : Fin q → NaturalState n) (ξ : Velocity n) :
    (naturalGaussianConstant n κ H * Real.exp (-(κ / 2) * squaredSpeed ξ)) *
      (∏ j, |naturalPhase (h j) ξ|) ≤ naturalDerivativeBound n κ H q * ∏ j, ‖h j‖ := by
  have hp : (∏ j, |naturalPhase (h j) ξ|) ≤ (∏ j, ‖h j‖) * naturalPhaseWeight ξ ^ q := by
    calc
      _ ≤ ∏ j, ‖h j‖ * naturalPhaseWeight ξ :=
        Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => abs_naturalPhase_le _ _)
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  have hP := polynomial_exp_bound (show 0 < κ / 2 by positivity) (squaredSpeed_nonneg ξ) q
  have hprod : 0 ≤ ∏ j, ‖h j‖ := Finset.prod_nonneg (fun j _ => norm_nonneg _)
  have hC : 0 ≤ naturalGaussianConstant n κ H := (Real.exp_pos _).le
  calc
    _ ≤ (naturalGaussianConstant n κ H * Real.exp (-(κ / 2) * squaredSpeed ξ)) *
        ((∏ j, ‖h j‖) * naturalPhaseWeight ξ ^ q) :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg hC (Real.exp_pos _).le)
    _ = (naturalGaussianConstant n κ H * (gasDimension n + 2) ^ q * ∏ j, ‖h j‖) *
        ((1 + squaredSpeed ξ) ^ q * Real.exp (-(κ / 2) * squaredSpeed ξ)) := by
      unfold naturalPhaseWeight
      rw [mul_pow]
      ring
    _ ≤ _ := by
      have ht := mul_le_mul_of_nonneg_left hP
        (show 0 ≤ naturalGaussianConstant n κ H * (gasDimension n + 2) ^ q * ∏ j, ‖h j‖ by
          have := gasDimension_ge_one n; positivity)
      convert ht using 1
      unfold naturalDerivativeBound
      ring

theorem naturalDifferential_gaussian_bound {n : ℕ} {a : NaturalState n} {κ H : ℝ}
    (hκ : 0 < κ) (ha : ‖a‖ ≤ H) (hc : 2 * κ ≤ a.2.2)
    (q : ℕ) (h : Fin q → NaturalState n) (ξ : Velocity n) :
    |naturalDifferential q a h ξ| * Real.exp (κ * squaredSpeed ξ) ≤
      naturalDerivativeBound n κ H q * ∏ j, ‖h j‖ := by
  unfold naturalDifferential
  rw [abs_mul, abs_of_pos (show 0 < naturalMaxwellian a ξ from Real.exp_pos _), Finset.abs_prod]
  calc
    _ = (naturalMaxwellian a ξ * Real.exp (κ * squaredSpeed ξ)) * ∏ j, |naturalPhase (h j) ξ| := by ring
    _ ≤ (naturalGaussianConstant n κ H * Real.exp (-(κ / 2) * squaredSpeed ξ)) *
        ∏ j, |naturalPhase (h j) ξ| :=
      mul_le_mul_of_nonneg_right (naturalMaxwellian_gaussian_bound hκ ha hc ξ)
        (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
    _ ≤ _ := naturalPhase_product_gaussian_bound hκ q h ξ

end BGK

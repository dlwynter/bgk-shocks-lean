module

public import BGK.NaturalKernelMoments
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Complex collision polynomials and their Gaussian integrability -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology ComplexConjugate

/-- A finite index for all collision invariants, including every transverse
momentum component. `none` is mass and `some none` is energy. -/
abbrev CollisionIndex (n : ℕ) := Option (Option (Fin (n + 1)))
abbrev CollisionCoefficients (n : ℕ) := CollisionIndex n → ℂ

def collisionMomentIndex {n : ℕ} : CollisionIndex n → MomentIndex n
  | none => .mass
  | some none => .energy
  | some (some i) => .momentum i

def collisionWeight {n : ℕ} (i : CollisionIndex n) (ξ : Velocity n) : ℝ :=
  momentWeight (collisionMomentIndex i) ξ

def collisionPolynomial {n : ℕ} (a : CollisionCoefficients n) (ξ : Velocity n) : ℂ :=
  ∑ i, a i * (collisionWeight i ξ : ℂ)

def collisionCoefficientBound {n : ℕ} (a : CollisionCoefficients n) : ℝ := ∑ i, ‖a i‖

theorem collisionCoefficientBound_nonneg {n : ℕ} (a : CollisionCoefficients n) :
    0 ≤ collisionCoefficientBound a := Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem continuous_collisionWeight {n : ℕ} (i : CollisionIndex n) : Continuous (collisionWeight i) :=
  continuous_momentWeight (collisionMomentIndex i)

theorem continuous_collisionPolynomial {n : ℕ} (a : CollisionCoefficients n) :
    Continuous (collisionPolynomial a) := by
  unfold collisionPolynomial
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul (Complex.continuous_ofReal.comp (continuous_collisionWeight i)))

theorem norm_collisionPolynomial_le {n : ℕ} (a : CollisionCoefficients n) (ξ : Velocity n) :
    ‖collisionPolynomial a ξ‖ ≤ collisionCoefficientBound a * (1 + squaredSpeed ξ) := by
  calc
    _ ≤ ∑ i, ‖a i * (collisionWeight i ξ : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖a i‖ * (1 + squaredSpeed ξ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (abs_momentWeight_le_one_add_squaredSpeed (collisionMomentIndex i) ξ)
        (norm_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm

theorem collisionPolynomial_add {n : ℕ} (a b : CollisionCoefficients n) (ξ : Velocity n) :
    collisionPolynomial (a + b) ξ = collisionPolynomial a ξ + collisionPolynomial b ξ := by
  simp only [collisionPolynomial, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem collisionPolynomial_smul {n : ℕ} (c : ℂ) (a : CollisionCoefficients n) (ξ : Velocity n) :
    collisionPolynomial (c • a) ξ = c * collisionPolynomial a ξ := by
  simp only [collisionPolynomial, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem collisionPolynomial_expansion {n : ℕ} (a : CollisionCoefficients n) (ξ : Velocity n) :
    collisionPolynomial a ξ = a none + a (some none) * (squaredSpeed ξ : ℂ) / 2 +
      ∑ i, a (some (some i)) * (ξ i : ℂ) := by
  simp only [collisionPolynomial, Fintype.sum_option, collisionWeight, collisionMomentIndex,
    momentWeight, Complex.ofReal_one, mul_one, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

def naturalDirectionCoefficients {n : ℕ} (h : NaturalState n) : CollisionCoefficients n
  | none => (h.1 : ℂ)
  | some none => -2 * (h.2.2 : ℂ)
  | some (some i) => (h.2.1 i : ℂ)

theorem collisionPolynomial_naturalDirection {n : ℕ} (h : NaturalState n) (ξ : Velocity n) :
    collisionPolynomial (naturalDirectionCoefficients h) ξ = (naturalPhase h ξ : ℂ) := by
  rw [collisionPolynomial_expansion]
  simp only [naturalDirectionCoefficients, naturalPhase, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_sum, Complex.ofReal_mul]
  ring

theorem collisionPolynomial_zero_velocity {n : ℕ} (a : CollisionCoefficients n) :
    collisionPolynomial a (0 : Velocity n) = a none := by
  simp [collisionPolynomial_expansion, squaredSpeed]

theorem collisionPolynomial_single_velocity {n : ℕ} (a : CollisionCoefficients n)
    (j : Fin (n + 1)) (t : ℝ) :
    collisionPolynomial a (Pi.single j t) =
      a none + a (some none) * (t : ℂ) ^ 2 / 2 + a (some (some j)) * (t : ℂ) := by
  rw [collisionPolynomial_expansion]
  have hS : squaredSpeed (Pi.single j t : Velocity n) = t ^ 2 := by
    simp [squaredSpeed, Pi.single_apply, ite_pow]
  rw [hS, Complex.ofReal_pow]
  congr 1
  classical
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · simp

/-- Linear independence of the full collision-invariant family, proved
by evaluating the polynomial at zero and the signed coordinate vectors. -/
theorem collisionPolynomial_injective {n : ℕ} {a : CollisionCoefficients n}
    (ha : ∀ ξ, collisionPolynomial a ξ = 0) : a = 0 := by
  have hm : a none = 0 := by simpa only [collisionPolynomial_zero_velocity] using ha 0
  have hp (j : Fin (n + 1)) : a (some none) / 2 + a (some (some j)) = 0 := by
    simpa only [collisionPolynomial_single_velocity, hm, zero_add, Complex.ofReal_one,
      one_pow, mul_one] using ha (Pi.single j 1)
  have hn (j : Fin (n + 1)) : a (some none) / 2 - a (some (some j)) = 0 := by
    simpa only [collisionPolynomial_single_velocity, hm, zero_add, Complex.ofReal_neg, Complex.ofReal_one,
      neg_sq, one_pow, mul_one, mul_neg_one, sub_eq_add_neg] using ha (Pi.single j (-1))
  have he : a (some none) = 0 := by linear_combination hp 0 + hn 0
  funext i
  rcases i with _ | (_ | i)
  · exact hm
  · exact he
  · simpa only [he, zero_div, zero_add, Pi.zero_apply] using hp i

theorem collisionPolynomial_injective_ae {n : ℕ} {a : CollisionCoefficients n}
    (ha : collisionPolynomial a =ᵐ[velocityMeasure n] 0) : a = 0 := by
  let : Measure.IsOpenPosMeasure (velocityMeasure n) := by unfold velocityMeasure; infer_instance
  have hh : collisionPolynomial a = 0 := Measure.eq_of_ae_eq ha (continuous_collisionPolynomial a) continuous_const
  exact collisionPolynomial_injective (fun ξ => congrFun hh ξ)

theorem naturalMaxwellian_polynomial_integrable {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2) (r : ℕ) :
    Integrable (fun ξ => naturalMaxwellian η ξ * (1 + squaredSpeed ξ) ^ r) (velocityMeasure n) := by
  let κ := η.2.2 / 4
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have ha : η ∈ naturalBand n κ ‖η‖ := ⟨le_rfl, by dsimp [κ]; linarith⟩
  have hM (ξ : Velocity n) : naturalMaxwellian η ξ ≤ naturalDerivativeEnvelope n κ ‖η‖ 0 ξ := by
    have hb := naturalDifferential_le_envelope hκ ha 0 (fun j => j.elim0) ξ
    simpa only [naturalDifferential, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      naturalMaxwellian, abs_of_pos (Real.exp_pos _)] using hb
  apply ((polynomial_gaussian_integrable hκ r).const_mul (naturalDerivativeBound n κ ‖η‖ 0)).mono_nonneg
    (((Real.continuous_exp.comp (continuous_naturalPhase.comp (continuous_const.prodMk continuous_id))).mul
      ((continuous_const.add continuous_squaredSpeed).pow r)).aestronglyMeasurable)
  · exact Eventually.of_forall fun ξ => by
      change 0 ≤ naturalMaxwellian η ξ * (1 + squaredSpeed ξ) ^ r
      unfold naturalMaxwellian
      positivity [squaredSpeed_nonneg ξ]
  · exact Eventually.of_forall fun ξ => by
      have hb := mul_le_mul_of_nonneg_right (hM ξ) (pow_nonneg (show 0 ≤ 1 + squaredSpeed ξ by linarith [squaredSpeed_nonneg ξ]) r)
      change naturalMaxwellian η ξ * (1 + squaredSpeed ξ) ^ r ≤ _
      simpa only [naturalDerivativeEnvelope, mul_assoc, mul_comm (Real.exp _)] using hb

theorem naturalMaxwellian_mul_integrable {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    {f : Velocity n → ℂ} (hf : Continuous f) {C : ℝ} (r : ℕ)
    (hbound : ∀ ξ, ‖f ξ‖ ≤ C * (1 + squaredSpeed ξ) ^ r) :
    Integrable (fun ξ => (naturalMaxwellian η ξ : ℂ) * f ξ) (velocityMeasure n) := by
  have hcont : Continuous (fun ξ => naturalMaxwellian η ξ) :=
    Real.continuous_exp.comp (continuous_naturalPhase.comp (continuous_const.prodMk continuous_id))
  apply ((naturalMaxwellian_polynomial_integrable hc r).const_mul C).mono'
    ((Complex.continuous_ofReal.comp hcont).mul hf).aestronglyMeasurable
  exact Eventually.of_forall fun ξ => by
    change ‖(naturalMaxwellian η ξ : ℂ) * f ξ‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < naturalMaxwellian η ξ from Real.exp_pos _)]
    simpa only [naturalMaxwellian, mul_assoc, mul_left_comm] using
      mul_le_mul_of_nonneg_left (hbound ξ) (Real.exp_pos (naturalPhase η ξ)).le

end BGK

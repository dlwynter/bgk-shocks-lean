module

public import BGK.ExponentialAverage
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Characteristic resolvents and exact factorization in physical space

The bounded characteristic averages obey the resolvent identity, including
zero and coincident velocities. The proof uses the already checked bounded
transport uniqueness theorem, with all differentiability and bounds proved.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

theorem transportAverage_sub (v x : ℝ) {q r : ℝ → ℝ} {C D : ℝ}
    (hq : Continuous q) (hC : ∀ y, |q y| ≤ C) (hr : Continuous r) (hD : ∀ y, |r y| ≤ D) :
    transportAverage v (fun y => q y - r y) x = transportAverage v q x - transportAverage v r x := by
  unfold transportAverage exponentialAverage
  simp only [mul_sub]
  exact integral_sub (transportAverage_integrable v x hq hC) (transportAverage_integrable v x hr hD)

theorem transportAverage_resolvent_identity (v w : ℝ) {q : ℝ → ℝ} {C : ℝ}
    (hq : Continuous q) (hC : ∀ y, |q y| ≤ C) (x : ℝ) :
    (v - w) * transportAverage v (transportAverage w q) x =
      v * transportAverage v q x - w * transportAverage w q x := by
  by_cases hv : v = 0
  · subst v
    simp [transportAverage_zero]
  by_cases hw : w = 0
  · subst w
    have hz : transportAverage 0 q = q := funext (transportAverage_zero q)
    rw [hz]
    ring
  have hwC : ∀ y, |transportAverage w q y| ≤ C := fun y => abs_transportAverage_le w y hq hC
  have hwcont := continuous_transportAverage w hq hC
  let f := fun y => (v - w) * transportAverage v (transportAverage w q) y -
    v * transportAverage v q y + w * transportAverage w q y
  have hder (y : ℝ) : HasDerivAt f (-f y / v) y := by
    convert (((hasDerivAt_transportAverage hv hwcont hwC y).const_mul (v - w)).sub
      ((hasDerivAt_transportAverage hv hq hC y).const_mul v)).add
        ((hasDerivAt_transportAverage hw hq hC y).const_mul w) using 1
    dsimp only [f]
    field_simp
    ring
  have hbound (y : ℝ) : |f y| ≤ |v - w| * C + |v| * C + |w| * C := by
    dsimp only [f]
    calc
      _ ≤ |(v - w) * transportAverage v (transportAverage w q) y - v * transportAverage v q y| +
          |w * transportAverage w q y| := abs_add_le _ _
      _ ≤ (|(v - w) * transportAverage v (transportAverage w q) y| + |v * transportAverage v q y|) +
          |w * transportAverage w q y| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ _ := by
        simp only [abs_mul]
        exact add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left (abs_transportAverage_le v y hwcont hwC) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (abs_transportAverage_le v y hq hC) (abs_nonneg _)))
          (mul_le_mul_of_nonneg_left (hwC y) (abs_nonneg _))
  have hz := congrFun (bounded_homogeneous_transport_zero hv hder hbound) x
  change (v - w) * transportAverage v (transportAverage w q) x -
    v * transportAverage v q x + w * transportAverage w q x = 0 at hz
  linarith

theorem transportAverage_commute (v w : ℝ) {q : ℝ → ℝ} {C : ℝ}
    (hq : Continuous q) (hC : ∀ y, |q y| ≤ C) (x : ℝ) :
    transportAverage v (transportAverage w q) x = transportAverage w (transportAverage v q) x := by
  by_cases hvw : v = w
  · subst w
    rfl
  have h1 := transportAverage_resolvent_identity v w hq hC x
  have h2 := transportAverage_resolvent_identity w v hq hC x
  have he : (v - w) * (transportAverage v (transportAverage w q) x -
      transportAverage w (transportAverage v q) x) = 0 := by nlinarith [h1, h2]
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hvw))

def transportPath (v : ℝ) (q : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (transportAverage v q)
    (continuous_transportAverage v (C := ‖q‖) q.continuous (fun x => by simpa only [Real.norm_eq_abs] using q.norm_coe_le_norm x))
    ‖q‖ (fun x => by
      simpa only [Real.norm_eq_abs] using abs_transportAverage_le v x q.continuous
        (fun y => by simpa only [Real.norm_eq_abs] using q.norm_coe_le_norm y))

theorem transportPath_apply (v : ℝ) (q : ℝ →ᵇ ℝ) (x : ℝ) :
    transportPath v q x = transportAverage v q x := rfl

theorem transportPath_norm_le (v : ℝ) (q : ℝ →ᵇ ℝ) : ‖transportPath v q‖ ≤ ‖q‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro x
  change |transportAverage v q x| ≤ ‖q‖
  exact abs_transportAverage_le v x q.continuous
    (fun y => by simpa only [Real.norm_eq_abs] using q.norm_coe_le_norm y)

def transportPathL (v : ℝ) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) := by
  let L : (ℝ →ᵇ ℝ) →ₗ[ℝ] (ℝ →ᵇ ℝ) :=
    { toFun := transportPath v
      map_add' := fun q r => by
        ext x
        change transportAverage v (fun y => q y + r y) x = transportAverage v q x + transportAverage v r x
        unfold transportAverage exponentialAverage
        simp only [mul_add]
        exact integral_add
          (transportAverage_integrable v x q.continuous (fun y => by simpa only [Real.norm_eq_abs] using q.norm_coe_le_norm y))
          (transportAverage_integrable v x r.continuous (fun y => by simpa only [Real.norm_eq_abs] using r.norm_coe_le_norm y))
      map_smul' := fun c q => by
        ext x
        change transportAverage v (fun y => c * q y) x = c * transportAverage v q x
        unfold transportAverage exponentialAverage
        simp_rw [mul_left_comm (Real.exp _)]
        exact integral_const_mul c _ }
  exact L.mkContinuous 1 (fun q => by
    change ‖transportPath v q‖ ≤ 1 * ‖q‖
    simpa only [one_mul] using transportPath_norm_le v q)

theorem transportPathL_apply (v : ℝ) (q : ℝ →ᵇ ℝ) (x : ℝ) :
    transportPathL v q x = transportAverage v q x := rfl

theorem transportPathL_norm_le (v : ℝ) : ‖transportPathL v‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro q
  change ‖transportPath v q‖ ≤ 1 * ‖q‖
  simpa only [one_mul] using transportPath_norm_le v q

theorem transportPathL_resolvent (v w : ℝ) :
    (v - w) • (transportPathL v).comp (transportPathL w) =
      v • transportPathL v - w • transportPathL w := by
  ext q x
  exact transportAverage_resolvent_identity v w q.continuous
    (fun y => by simpa only [Real.norm_eq_abs] using q.norm_coe_le_norm y) x

theorem transportPathL_commute (v w : ℝ) :
    (transportPathL v).comp (transportPathL w) = (transportPathL w).comp (transportPathL v) := by
  ext q x
  exact transportAverage_commute v w q.continuous
    (fun y => by simpa only [Real.norm_eq_abs] using q.norm_coe_le_norm y) x

def kineticTransportL (v : ℝ) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  (1 + v) • transportPathL v - ContinuousLinearMap.id ℝ (ℝ →ᵇ ℝ)

def centerTransportL (v : ℝ) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  -(1 + v) • kineticTransportL v

/-- The desingularization identity on actual bounded paths. Integrating
the final `v * q` term against a zero-flux tangent removes that term. -/
theorem centerTransportL_factorization (v : ℝ) :
    (centerTransportL v).comp (transportPathL (-1) - ContinuousLinearMap.id ℝ (ℝ →ᵇ ℝ)) =
      kineticTransportL v - v • ContinuousLinearMap.id ℝ (ℝ →ᵇ ℝ) := by
  ext q x
  change -(1 + v) * ((1 + v) * transportAverage v (fun y => transportAverage (-1) q y - q y) x -
    (transportAverage (-1) q x - q x)) = (1 + v) * transportAverage v q x - q x - v * q x
  have hC : ∀ y, |q y| ≤ ‖q‖ := fun y => by simpa only [Real.norm_eq_abs] using q.norm_coe_le_norm y
  rw [transportAverage_sub v x (continuous_transportAverage (-1) q.continuous hC)
    (fun y => abs_transportAverage_le (-1) y q.continuous hC) q.continuous hC]
  have hh := transportAverage_resolvent_identity v (-1) q.continuous hC x
  linear_combination -(1 + v) * hh

end BGK

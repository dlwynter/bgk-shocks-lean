module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting

/-! # Closed invariant properties of a known small fixed point -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set Metric
open scoped Topology NNReal

theorem norm_slave_iteration_sub_le
    {E Z F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : F →L[ℝ] Z) (N : E × Z → F) (b : F) (α : E) {R : ℝ}
    (hN : ∀ z, ‖z‖ ≤ R → DifferentiableAt ℝ N (α, z) ∧
      ‖S‖ * ‖fderiv ℝ N (α, z)‖ ≤ 1 / 2)
    {u v : Z} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖-S (b + N (α, u)) - -S (b + N (α, v))‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ := by
  let I := (0 : Z →L[ℝ] E).prod (ContinuousLinearMap.id ℝ Z)
  have hI : ‖I‖ ≤ 1 := by
    apply I.opNorm_le_bound zero_le_one
    intro z
    change ‖((0 : E), z)‖ ≤ 1 * ‖z‖
    simp
  let T := fun z => -S (b + N (α, z))
  have hder (z : Z) (hz : ‖z‖ ≤ R) : HasFDerivAt T
      (-S.comp ((fderiv ℝ N (α, z)).comp I)) z := by
    exact (S.hasFDerivAt.comp z ((((hN z hz).1.hasFDerivAt.comp z
      ((hasFDerivAt_const (c := α) z).prodMk (hasFDerivAt_id z))).const_add b))).neg
  have hbound (z : Z) (hz : ‖z‖ ≤ R) : ‖fderiv ℝ T z‖ ≤ 1 / 2 := by
    rw [(hder z hz).fderiv, norm_neg, ← ContinuousLinearMap.comp_assoc]
    calc
      _ ≤ ‖S.comp (fderiv ℝ N (α, z))‖ * ‖I‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖S‖ * ‖fderiv ℝ N (α, z)‖) * 1 :=
        mul_le_mul (ContinuousLinearMap.opNorm_comp_le _ _) hI (norm_nonneg I)
          (mul_nonneg (norm_nonneg S) (norm_nonneg _))
      _ ≤ 1 / 2 := by simpa only [mul_one] using (hN z hz).2
  exact (convex_closedBall (0 : Z) R).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hder z (by simpa only [mem_closedBall, dist_zero_right] using hz)).differentiableAt)
    (fun z hz => hbound z (by simpa only [mem_closedBall, dist_zero_right] using hz))
    (by simpa only [mem_closedBall, dist_zero_right] using hv)
    (by simpa only [mem_closedBall, dist_zero_right] using hu)

/-- A closed property preserved by iteration holds for the existing fixed
point. Contraction is required only on the doubled small ball. -/
theorem closed_property_of_small_fixedPoint
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (T : E → E) {z : E} {R : ℝ} (hR : 0 ≤ R) (hz : ‖z‖ ≤ R) (hfix : T z = z)
    (hLip : ∀ u v, ‖u‖ ≤ 2 * R → ‖v‖ ≤ 2 * R →
      ‖T u - T v‖ ≤ (1 / 2 : ℝ) * ‖u - v‖)
    {P : Set E} (hclosed : IsClosed P) (hzero : (0 : E) ∈ P)
    (hpres : ∀ u, ‖u‖ ≤ 2 * R → u ∈ P → T u ∈ P) : z ∈ P := by
  have hb (u : E) (hu : u ∈ closedBall z R) : ‖u‖ ≤ 2 * R := by
    have hh : ‖u - z‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hu
    have hn := norm_add_le (u - z) z
    rw [sub_add_cancel] at hn
    linarith
  have hz2 : ‖z‖ ≤ 2 * R := by linarith
  have hmaps : MapsTo T (closedBall z R) (closedBall z R) := by
    intro u hu
    have hh := hLip u z (hb u hu) hz2
    rw [hfix] at hh
    have hu' : ‖u - z‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hu
    rw [mem_closedBall, dist_eq_norm]
    linarith
  have hc : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict T _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    change dist (T u.val) (T v.val) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist u.val v.val
    simpa only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      using hLip u.val v.val (hb _ u.property) (hb _ v.property)
  have h0 : (0 : E) ∈ closedBall z R := by simpa only [mem_closedBall, dist_zero_left] using hz
  obtain ⟨y, hy, hTy, hlim, _⟩ := hc.exists_fixedPoint' isClosed_closedBall.isComplete hmaps
    h0 (edist_ne_top _ _)
  have he : y = z := by
    have hh := hLip y z (hb y hy) hz2
    rw [hTy.eq, hfix] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (y - z)]))
  subst y
  apply hclosed.mem_of_tendsto hlim
  apply Eventually.of_forall
  intro k
  have hi : T^[k] 0 ∈ closedBall z R ∧ T^[k] 0 ∈ P := by
    induction k with
    | zero => exact ⟨h0, hzero⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨hmaps ih.1, hpres _ (hb _ ih.1) ih.2⟩
  exact hi.2

end BGK

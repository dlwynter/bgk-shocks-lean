module

public import BGK.SonicReducedEndpoints
public import BGK.BurgersContraction

/-! # The verified Burgers correction space inside the physical path spaces -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set Metric
open scoped Topology BoundedContinuousFunction ZeroAtInfty

def phasePathL : PhaseC1 →L[ℝ] (ScalarPath × ScalarPath) := by
  let L : PhaseC1 →ₗ[ℝ] (ScalarPath × ScalarPath) :=
    { toFun := fun v => (v.value.toBCF, v.slope.toBCF)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.mkContinuous 1 (fun v => by
    change max ‖v.value‖ ‖v.slope‖ ≤ 1 * ‖v‖
    rw [one_mul]
    exact max_le v.norm_value_le v.norm_slope_le)

@[simp] theorem phasePathL_apply (v : PhaseC1) : phasePathL v = (v.value.toBCF, v.slope.toBCF) := rfl

theorem phasePathL_hasDerivAt (v : PhaseC1) (x : ℝ) :
    HasDerivAt (phasePathL v).1 ((phasePathL v).2 x) x := v.hasDerivAt x

theorem phasePathL_zero_ends (v : PhaseC1) : PathZeroEnds (phasePathL v).1 ∧ PathZeroEnds (phasePathL v).2 :=
  ⟨pathZeroEnds_iff_cocompact.mpr (zero_at_infty v.value),
    pathZeroEnds_iff_cocompact.mpr (zero_at_infty v.slope)⟩

def burgersPath (c : ℝ) : ScalarPath :=
  BoundedContinuousFunction.ofNormedAddCommGroup (burgersProfile c)
    (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_burgersProfile c x).continuousAt)
    1 (fun x => (abs_burgersProfile_lt_one c x).le)

@[simp] theorem burgersPath_apply (c x : ℝ) : burgersPath c x = burgersProfile c x := rfl

theorem norm_burgersPath_le (c : ℝ) : ‖burgersPath c‖ ≤ 1 :=
  (BoundedContinuousFunction.norm_le zero_le_one).mpr fun x => (abs_burgersProfile_lt_one c x).le

def burgersSlopePath (c : ℝ) : ScalarPath := -c • (BoundedContinuousFunction.const ℝ 1 - burgersPath c * burgersPath c)

theorem burgersPath_hasDerivAt (c x : ℝ) : HasDerivAt (burgersPath c) (burgersSlopePath c x) x := by
  change HasDerivAt (burgersProfile c) (-c * (1 - burgersProfile c x * burgersProfile c x)) x
  simpa only [pow_two] using hasDerivAt_burgersProfile c x

theorem norm_burgersSlopePath_le (c : ℝ) : ‖burgersSlopePath c‖ ≤ 2 * |c| := by
  rw [burgersSlopePath, norm_smul, Real.norm_eq_abs, abs_neg]
  have hq : ‖BoundedContinuousFunction.const ℝ (1 : ℝ) - burgersPath c * burgersPath c‖ ≤ 2 := by
    calc
      _ ≤ ‖BoundedContinuousFunction.const ℝ (1 : ℝ)‖ + ‖burgersPath c * burgersPath c‖ := norm_sub_le _ _
      _ ≤ 1 + 1 * 1 := by
        apply add_le_add
        · simp
        · exact (norm_mul_le _ _).trans (mul_le_mul (norm_burgersPath_le c) (norm_burgersPath_le c) (norm_nonneg _) zero_le_one)
      _ = 2 := by norm_num
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hq (abs_nonneg c)

theorem burgersSlopePath_zero_ends {c : ℝ} (hc : 0 < c) : PathZeroEnds (burgersSlopePath c) := by
  have hl := burgersProfile_tendsto_atBot hc
  have hr := burgersProfile_tendsto_atTop hc
  have he : PathZeroEnds (BoundedContinuousFunction.const ℝ 1 - burgersPath c * burgersPath c) := by
    constructor
    · simpa only [FunLike.coe_sub, FunLike.coe_mul, Pi.sub_def, Pi.mul_def, BoundedContinuousFunction.const_apply,
        burgersPath_apply, one_mul, sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hl.mul hl)
    · simpa only [FunLike.coe_sub, FunLike.coe_mul, Pi.sub_def, Pi.mul_def, BoundedContinuousFunction.const_apply,
        burgersPath_apply, neg_mul_neg, one_mul, sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hr.mul hr)
  exact he.smul (-c)

def burgersPathJet (c : ℝ) (v : PhaseC1) : ScalarPath × ScalarPath :=
  (burgersPath c, burgersSlopePath c) + phasePathL v

theorem burgersPathJet_hasFDerivAt (c : ℝ) (v : PhaseC1) :
    HasFDerivAt (burgersPathJet c) phasePathL v := phasePathL.hasFDerivAt.const_add _

theorem burgersPathJet_hasDerivAt (c : ℝ) (v : PhaseC1) (x : ℝ) :
    HasDerivAt (burgersPathJet c v).1 ((burgersPathJet c v).2 x) x := by
  simpa only [burgersPathJet, Prod.fst_add, Prod.snd_add, FunLike.coe_add, Pi.add_def, add_apply] using
    (burgersPath_hasDerivAt c x).add (phasePathL_hasDerivAt v x)

theorem burgersPathJet_value (c : ℝ) (v : PhaseC1) (x : ℝ) :
    (burgersPathJet c v).1 x = correctedBurgersProfile c v x := rfl

theorem burgersPathJet_norms (c : ℝ) (v : PhaseC1) :
    ‖(burgersPathJet c v).1‖ ≤ 1 + ‖v‖ ∧ ‖(burgersPathJet c v).2‖ ≤ 2 * |c| + ‖v‖ := by
  exact ⟨(norm_add_le _ _).trans (add_le_add (norm_burgersPath_le c) v.norm_value_le),
    (norm_add_le _ _).trans (add_le_add (norm_burgersSlopePath_le c) v.norm_slope_le)⟩

theorem burgersPathJet_slope_zero_ends {c : ℝ} (hc : 0 < c) (v : PhaseC1) :
    PathZeroEnds (burgersPathJet c v).2 :=
  (burgersSlopePath_zero_ends hc).add (phasePathL_zero_ends v).2

theorem burgersPathJet_limits {c : ℝ} (hc : 0 < c) (v : PhaseC1) :
    Tendsto (burgersPathJet c v).1 atBot (𝓝 1) ∧ Tendsto (burgersPathJet c v).1 atTop (𝓝 (-1)) :=
  correctedBurgersProfile_limits hc v

end BGK

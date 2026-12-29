module

public import BGK.CaptureSlaveIdentification

/-! # Quantitative scalar capture using the actual Burgers inverse

The barriers b ± 2 ε q use q = B_c^{-1}1. Its already proved bound
|q| ≤ 1/c makes the nonlinear barrier error strictly smaller than ε.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology BoundedContinuousFunction

theorem burgers_capture_value_nonneg {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hsmall : ε ≤ c / 8) (w w' : ℝ → ℝ)
    (hd : ∀ x, HasDerivAt w (w' x) x) (hphase : w 0 = 0)
    (herr : ∀ x, |w' x + c * (1 - w x ^ 2)| ≤ ε)
    {x : ℝ} (hx : 0 ≤ x) : |w x - burgersProfile c x| ≤ 2 * ε / c := by
  let b := burgersProfile c
  let q := burgersInverse c (fun _ => 1)
  let t := fun y => 2 * ε * q y
  let up := fun y => b y + t y
  let lo := fun y => b y - t y
  have hw : Continuous w := continuous_iff_continuousAt.mpr (fun y => (hd y).continuousAt)
  have hq (y : ℝ) : |q y| ≤ 1 / c :=
    abs_burgersInverse_le hc zero_le_one continuous_const (by intro z; norm_num) y
  have ht (y : ℝ) : c * (t y) ^ 2 ≤ ε / 2 := by
    have hq2 : q y ^ 2 ≤ (1 / c) ^ 2 := sq_le_sq.mpr
      (by rw [abs_of_pos (one_div_pos.mpr hc)]; exact hq y)
    calc
      _ = (c * (2 * ε) ^ 2) * q y ^ 2 := by dsimp only [t]; ring
      _ ≤ (c * (2 * ε) ^ 2) * (1 / c) ^ 2 := mul_le_mul_of_nonneg_left hq2 (by positivity)
      _ = 4 * ε ^ 2 / c := by field_simp; ring
      _ ≤ ε / 2 := (div_le_iff₀ hc).mpr (by
        have hh := mul_le_mul_of_nonneg_left hsmall hε.le
        nlinarith)
  have hup (y : ℝ) : HasDerivAt up
      (c * (up y ^ 2 - 1) + 2 * ε - c * t y ^ 2) y := by
    convert (hasDerivAt_burgersProfile c y).add
      ((hasDerivAt_burgersInverse c (g := fun _ => 1) continuous_const y).const_mul (2 * ε)) using 1
    dsimp only [up, b, t, q, burgersProfile]
    ring
  have hlo (y : ℝ) : HasDerivAt lo
      (c * (lo y ^ 2 - 1) - 2 * ε - c * t y ^ 2) y := by
    convert (hasDerivAt_burgersProfile c y).sub
      ((hasDerivAt_burgersInverse c (g := fun _ => 1) continuous_const y).const_mul (2 * ε)) using 1
    dsimp only [lo, b, t, q, burgersProfile]
    ring
  have hup0 : w 0 ≤ up 0 := by simp [up, b, t, q, hphase, burgersProfile_zero, burgersInverse_zero]
  have hlo0 : lo 0 ≤ w 0 := by simp [lo, b, t, q, hphase, burgersProfile_zero, burgersInverse_zero]
  have hupper : w x ≤ up x := by
    apply image_le_of_deriv_right_lt_deriv_boundary hw.continuousOn
      (fun y _ => (hd y).hasDerivWithinAt) hup0 hup _ ⟨hx, le_rfl⟩
    intro y hy heq
    have hh := (abs_le.mp (herr y)).2
    rw [heq] at hh
    nlinarith [ht y]
  have hlower : lo x ≤ w x := by
    have hlc : Continuous lo := continuous_iff_continuousAt.mpr (fun y => (hlo y).continuousAt)
    apply image_le_of_deriv_right_lt_deriv_boundary hlc.continuousOn
      (fun y _ => (hlo y).hasDerivWithinAt) hlo0 hd _ ⟨hx, le_rfl⟩
    intro y hy heq
    have hh := (abs_le.mp (herr y)).1
    rw [← heq] at hh
    nlinarith [mul_nonneg hc.le (sq_nonneg (t y))]
  have htx : |t x| ≤ 2 * ε / c := by
    dsimp only [t]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * ε)]
    calc
      _ ≤ (2 * ε) * (1 / c) := mul_le_mul_of_nonneg_left (hq x) (by positivity)
      _ = _ := by ring
  dsimp only [up, lo] at hupper hlower
  apply (abs_le.mpr ⟨?_, ?_⟩).trans htx
  · linarith [le_abs_self (t x)]
  · linarith [le_abs_self (t x)]

/-- A phase-zero approximate heteroclinic is uniformly close to Burgers on
the whole real line. Reflection handles the upstream half-line. -/
theorem burgers_capture_value {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hsmall : ε ≤ c / 8) (w w' : ℝ → ℝ)
    (hd : ∀ x, HasDerivAt w (w' x) x) (hphase : w 0 = 0)
    (herr : ∀ x, |w' x + c * (1 - w x ^ 2)| ≤ ε)
    (x : ℝ) : |w x - burgersProfile c x| ≤ 2 * ε / c := by
  by_cases hx : 0 ≤ x
  · exact burgers_capture_value_nonneg hc hε hsmall w w' hd hphase herr hx
  have hdn (y : ℝ) : HasDerivAt (fun z => -w (-z)) (w' (-y)) y := by
    convert ((hd (-y)).scomp y ((hasDerivAt_id y).neg)).neg using 1
    · rfl
    · simp
  have hnphase : -w (-0) = 0 := by simp [hphase]
  have hnerr (y : ℝ) : |w' (-y) + c * (1 - (-w (-y)) ^ 2)| ≤ ε := by
    simpa only [neg_sq] using herr (-y)
  have hh := burgers_capture_value_nonneg hc hε hsmall (fun y => -w (-y)) (fun y => w' (-y))
    hdn hnphase hnerr (show 0 ≤ -x by linarith)
  convert hh using 1
  simp only [neg_neg, burgersProfile, mul_neg, Real.tanh_neg, neg_neg]
  rw [← abs_neg (w x - -Real.tanh (c * x))]
  congr 1
  ring

theorem burgers_capture_C1 {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hsmall : ε ≤ c / 8) (w w' : ScalarPath)
    (hd : ∀ x, HasDerivAt w (w' x) x) (hphase : w 0 = 0) (hw : ‖w‖ ≤ 2)
    (herr : ‖w' + c • (BoundedContinuousFunction.const ℝ 1 - w * w)‖ ≤ ε) :
    ‖w - burgersPath c‖ ≤ 2 * ε / c ∧ ‖w' - burgersSlopePath c‖ ≤ 7 * ε := by
  have he (x : ℝ) : |w' x + c * (1 - w x ^ 2)| ≤ ε := by
    simpa only [add_apply, smul_apply, sub_apply, mul_apply, BoundedContinuousFunction.const_apply,
      smul_eq_mul, Real.norm_eq_abs, pow_two] using
      ((w' + c • (BoundedContinuousFunction.const ℝ 1 - w * w)).norm_coe_le_norm x).trans herr
  have hval := burgers_capture_value hc hε hsmall w w' hd hphase he
  refine ⟨(BoundedContinuousFunction.norm_le (by positivity)).mpr hval, ?_⟩
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro x
  have heq : w' x - burgersSlopePath c x =
      (w' x + c * (1 - w x ^ 2)) + c * (w x - burgersProfile c x) * (w x + burgersProfile c x) := by
    simp only [burgersSlopePath, smul_apply, sub_apply, mul_apply, BoundedContinuousFunction.const_apply, smul_eq_mul]
    change w' x - -c * (1 - burgersProfile c x * burgersProfile c x) = _
    ring
  have hsum : |w x + burgersProfile c x| ≤ 3 :=
    (abs_add_le _ _).trans ((add_le_add ((w.norm_coe_le_norm x).trans hw) (abs_burgersProfile_lt_one c x).le).trans_eq (by norm_num))
  change |w' x - burgersSlopePath c x| ≤ 7 * ε
  rw [heq]
  calc
    _ ≤ |w' x + c * (1 - w x ^ 2)| + |c * (w x - burgersProfile c x) * (w x + burgersProfile c x)| := abs_add_le _ _
    _ ≤ ε + c * (2 * ε / c) * 3 := by
      rw [abs_mul, abs_mul, abs_of_pos hc]
      gcongr
      exacts [he x, hval x]
    _ = _ := by field_simp; ring

end BGK

module

public import BGK.Endstates
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.Order.Compact

/-!
# The Burgers profile and its phase-fixed linear inverse

These are analytic statements about the actual hyperbolic functions and
Lebesgue integrals occurring in the weak-shock construction. The connection
between this scalar equation and the kinetic BGK equation is a separate step.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology ZeroAtInfty

def burgersProfile (c x : ℝ) : ℝ := -Real.tanh (c * x)

def burgersWeight (c x : ℝ) : ℝ := Real.cosh (c * x) ^ 2

def burgersInverse (c : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..x, burgersWeight c s * g s) / burgersWeight c x

theorem burgersWeight_pos (c x : ℝ) : 0 < burgersWeight c x :=
  sq_pos_of_pos (Real.cosh_pos _)

theorem continuous_burgersWeight (c : ℝ) : Continuous (burgersWeight c) := by
  unfold burgersWeight
  fun_prop

theorem burgersWeight_neg (c x : ℝ) : burgersWeight c (-x) = burgersWeight c x := by
  simp [burgersWeight, Real.cosh_neg, mul_neg]

theorem hasDerivAt_burgersWeight (c x : ℝ) :
    HasDerivAt (burgersWeight c)
      (2 * c * Real.tanh (c * x) * burgersWeight c x) x := by
  have h := (((hasDerivAt_id x).const_mul c).cosh).pow 2
  convert h using 1
  · rfl
  · simp only [burgersWeight, Real.tanh_eq_sinh_div_cosh, Nat.cast_ofNat, id_eq, mul_one]
    field_simp
    ; ring

theorem hasDerivAt_burgersProfile (c x : ℝ) :
    HasDerivAt (burgersProfile c) (-c * (1 - burgersProfile c x ^ 2)) x := by
  have h := ((((hasDerivAt_id x).const_mul c).sinh).div
    (((hasDerivAt_id x).const_mul c).cosh) (ne_of_gt (Real.cosh_pos _))).neg
  convert h using 1
  · ext y
    simp [burgersProfile, Real.tanh_eq_sinh_div_cosh]
  · simp only [burgersProfile, Real.tanh_eq_sinh_div_cosh, neg_sq]
    simp only [id_eq, mul_one]
    field_simp

theorem burgersProfile_equation (c x : ℝ) :
    deriv (burgersProfile c) x + c * (1 - burgersProfile c x ^ 2) = 0 := by
  rw [(hasDerivAt_burgersProfile c x).deriv]
  ring

theorem burgersProfile_zero (c : ℝ) : burgersProfile c 0 = 0 := by
  simp [burgersProfile]

theorem abs_burgersProfile_lt_one (c x : ℝ) : |burgersProfile c x| < 1 := by
  simpa [burgersProfile] using Real.abs_tanh_lt_one (c * x)

theorem burgersInverse_zero (c : ℝ) (g : ℝ → ℝ) : burgersInverse c g 0 = 0 := by
  simp [burgersInverse]

theorem hasDerivAt_burgersInverse (c : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    HasDerivAt (burgersInverse c g)
      (g x - 2 * c * Real.tanh (c * x) * burgersInverse c g x) x := by
  have hi := (continuous_burgersWeight c).mul hg
  have hI := intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable (μ := volume) 0 x)
    (hi.stronglyMeasurableAtFilter volume (𝓝 x)) hi.continuousAt
  have h := hI.div (hasDerivAt_burgersWeight c x) (ne_of_gt (burgersWeight_pos c x))
  convert h using 1
  · rfl
  · unfold burgersInverse
    simp only [Pi.mul_apply]
    field_simp [ne_of_gt (burgersWeight_pos c x)]

theorem continuous_burgersInverse (c : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (burgersInverse c g) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_burgersInverse c hg x).continuousAt

theorem burgersInverse_equation (c : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    deriv (burgersInverse c g) x +
      2 * c * Real.tanh (c * x) * burgersInverse c g x = g x := by
  rw [(hasDerivAt_burgersInverse c hg x).deriv]
  ring

theorem integral_burgersWeight {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    (∫ s in (0 : ℝ)..x, burgersWeight c s) =
      x / 2 + Real.sinh (c * x) * Real.cosh (c * x) / (2 * c) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => x / 2 + Real.sinh (c * x) * Real.cosh (c * x) / (2 * c))
    (f' := burgersWeight c) (a := 0) (b := x) ?_
    ((continuous_burgersWeight c).intervalIntegrable (μ := volume) 0 x)
  · simpa using h
  intro t _
  have hd := ((hasDerivAt_id t).div_const 2).add
    (((((hasDerivAt_id t).const_mul c).sinh).mul
      (((hasDerivAt_id t).const_mul c).cosh)).div_const (2 * c))
  convert hd using 1
  · rfl
  · simp only [burgersWeight, id_eq, mul_one]
    field_simp
    nlinarith [Real.cosh_sq_sub_sinh_sq (c * t)]

/-- The scalar Green kernel has uniformly bounded mass on the positive half-line. -/
theorem integral_burgersWeight_le {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    (∫ s in (0 : ℝ)..x, burgersWeight c s) ≤ burgersWeight c x / c := by
  rw [integral_burgersWeight hc.ne']
  have hp := Real.cosh_pos (c * x)
  have h1 := Real.one_le_cosh (c * x)
  have hs := (Real.self_le_sinh_iff).mpr (mul_nonneg hc.le hx)
  have hsc := @Real.sinh_lt_cosh (c * x)
  have hprod := mul_le_mul_of_nonneg_right hsc.le hp.le
  have hsq : Real.cosh (c * x) ≤ Real.cosh (c * x) ^ 2 := by nlinarith
  rw [le_div_iff₀ hc]
  have he : (x / 2 + Real.sinh (c * x) * Real.cosh (c * x) / (2 * c)) * c =
      (c * x + Real.sinh (c * x) * Real.cosh (c * x)) / 2 := by
    field_simp
  rw [he]
  unfold burgersWeight
  nlinarith

/-- The same kernel bound on a terminal subinterval, needed for decay. -/
theorem burgers_tail_integral_bound {c A x M : ℝ} (hc : 0 < c)
    (hA : 0 ≤ A) (hx : A ≤ x) (hM : 0 ≤ M) {g : ℝ → ℝ} (hg : Continuous g)
    (hb : ∀ s ∈ Icc A x, |g s| ≤ M) :
    |∫ s in A..x, burgersWeight c s * g s| / burgersWeight c x ≤ M / c := by
  have hi := (continuous_burgersWeight c).mul hg
  have hiM := (continuous_burgersWeight c).mul_const M
  have hmono := intervalIntegral.integral_mono_on hx
    (hi.abs.intervalIntegrable (μ := volume) A x) (hiM.intervalIntegrable (μ := volume) A x) (fun s hs => by
      simp only [Pi.mul_apply, abs_mul, abs_of_pos (burgersWeight_pos c s)]
      exact mul_le_mul_of_nonneg_left (hb s hs) (burgersWeight_pos c s).le)
  rw [intervalIntegral.integral_mul_const] at hmono
  have hsub := intervalIntegral.integral_mono_interval hA hx (le_refl x)
    (Filter.Eventually.of_forall fun s => (burgersWeight_pos c s).le)
    ((continuous_burgersWeight c).intervalIntegrable (μ := volume) 0 x)
  have hbtotal := integral_burgersWeight_le hc (hA.trans hx)
  apply (div_le_iff₀ (burgersWeight_pos c x)).mpr
  calc
    |∫ s in A..x, burgersWeight c s * g s| ≤
        (∫ s in A..x, burgersWeight c s) * M :=
      (intervalIntegral.abs_integral_le_integral_abs hx).trans hmono
    _ ≤ (burgersWeight c x / c) * M :=
      mul_le_mul_of_nonneg_right (hsub.trans hbtotal) hM
    _ = M / c * burgersWeight c x := by ring

theorem burgersInverse_reflect (c : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    burgersInverse c g (-x) = -burgersInverse c (fun s => g (-s)) x := by
  have h := intervalIntegral.integral_comp_neg
    (f := fun s => burgersWeight c s * g s) (a := 0) (b := x)
  simp only [burgersWeight_neg, neg_zero] at h
  unfold burgersInverse
  rw [burgersWeight_neg, h, intervalIntegral.integral_symm, neg_div]

/-- The actual integral inverse has the manuscript's `1/c` supremum bound. -/
theorem abs_burgersInverse_le {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ x, |g x| ≤ M) (x : ℝ) :
    |burgersInverse c g x| ≤ M / c := by
  have hpos : ∀ {g : ℝ → ℝ}, Continuous g → (∀ x, |g x| ≤ M) →
      ∀ x, 0 ≤ x → |burgersInverse c g x| ≤ M / c := by
    intro g hg hb x hx
    simpa only [burgersInverse, abs_div, abs_of_pos (burgersWeight_pos c x)] using
      burgers_tail_integral_bound hc (le_refl 0) hx hM hg (fun s _ => hb s)
  by_cases hx : 0 ≤ x
  · exact hpos hg hb x hx
  · have h := hpos (hg.comp continuous_neg) (fun s => hb (-s)) (-x) (by linarith)
    rw [← neg_neg x, burgersInverse_reflect, abs_neg]
    exact h

/-- The differential equation gives the derivative bound without differentiating `g`. -/
theorem abs_deriv_burgersInverse_le {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ x, |g x| ≤ M) (x : ℝ) :
    |deriv (burgersInverse c g) x| ≤ 3 * M := by
  rw [(hasDerivAt_burgersInverse c hg x).deriv]
  have hv := abs_burgersInverse_le hc hM hg hb x
  calc
    |g x - 2 * c * Real.tanh (c * x) * burgersInverse c g x| ≤
        |g x| + |2 * c * Real.tanh (c * x) * burgersInverse c g x| := abs_sub _ _
    _ ≤ M + 2 * c * (M / c) := by
      apply add_le_add (hb x)
      simp only [abs_mul, abs_of_pos hc, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      exact mul_le_mul
        (mul_le_of_le_one_right (by positivity) (Real.abs_tanh_lt_one _).le)
        hv (abs_nonneg _) (by positivity)
    _ = 3 * M := by field_simp; ring

/-- Integrating-factor identity, including the one-dimensional homogeneous mode. -/
theorem burgers_integrating_factor {c : ℝ} {v g : ℝ → ℝ} (hg : Continuous g)
    (hv : ∀ x, HasDerivAt v (g x - 2 * c * Real.tanh (c * x) * v x) x) (x : ℝ) :
    v x = burgersInverse c g x + v 0 / burgersWeight c x := by
  have hD : ∀ t, HasDerivAt (fun s => burgersWeight c s * v s)
      (burgersWeight c t * g t) t := by
    intro t
    convert (hasDerivAt_burgersWeight c t).mul (hv t) using 1 ; ring
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t)
    (((continuous_burgersWeight c).mul hg).intervalIntegrable (μ := volume) 0 x)
  simp only [burgersWeight, mul_zero, Real.cosh_zero, one_pow, one_mul] at hI
  unfold burgersInverse burgersWeight
  rw [hI]
  field_simp
  ; ring

theorem burgersInverse_unique {c : ℝ} {v g : ℝ → ℝ} (hg : Continuous g)
    (hv : ∀ x, HasDerivAt v (g x - 2 * c * Real.tanh (c * x) * v x) x)
    (hphase : v 0 = 0) : v = burgersInverse c g := by
  funext x
  simpa [hphase] using burgers_integrating_factor hg hv x

theorem burgersWeight_tendsto_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (burgersWeight c) atTop atTop := by
  have he := (Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop hc)).atTop_div_const (show (0 : ℝ) < 2 by norm_num)
  have hcosh : Tendsto (fun x : ℝ => Real.cosh (c * x)) atTop atTop := by
    apply tendsto_atTop_mono (fun x => ?_) he
    rw [Real.cosh_eq]
    simp only [Function.comp_def, id_eq]
    linarith [Real.exp_pos (-(c * x))]
  exact hcosh.atTop_pow₀ (by decide : (2 : ℕ) ≠ 0)

theorem burgersInverse_tendsto_atTop {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ}
    (hg : Continuous g) (hzero : Tendsto g atTop (𝓝 0)) :
    Tendsto (burgersInverse c g) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : 0 < c * ε / 2 := by positivity
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hzero) (c * ε / 2) hδ)
  let A := max 0 A₀
  have hA : 0 ≤ A := le_max_left _ _
  have hlim : Tendsto
      (fun x => |∫ s in (0 : ℝ)..A, burgersWeight c s * g s| / burgersWeight c x)
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (burgersWeight_tendsto_atTop hc)).const_mul
        |∫ s in (0 : ℝ)..A, burgersWeight c s * g s|
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hε)), eventually_ge_atTop A]
    with x hsmall hx
  have ht := burgers_tail_integral_bound hc hA hx hδ.le hg (fun s hs => by
    have h := hA₀ s ((le_max_right 0 A₀).trans hs.1)
    simpa only [Real.dist_eq, sub_zero] using h.le)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (((continuous_burgersWeight c).mul hg).intervalIntegrable (μ := volume) 0 A)
    (((continuous_burgersWeight c).mul hg).intervalIntegrable (μ := volume) A x)
  simp only [Pi.mul_apply] at hadd
  rw [Real.dist_eq, sub_zero, burgersInverse, ← hadd, abs_div,
    abs_of_pos (burgersWeight_pos c x)]
  have h := div_le_div_of_nonneg_right
    (abs_add_le (∫ s in (0 : ℝ)..A, burgersWeight c s * g s)
      (∫ s in A..x, burgersWeight c s * g s)) (burgersWeight_pos c x).le
  rw [add_div] at h
  have he : c * ε / 2 / c = ε / 2 := by field_simp
  rw [he] at ht
  linarith

theorem burgersInverse_tendsto_atBot {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ}
    (hg : Continuous g) (hzero : Tendsto g atBot (𝓝 0)) :
    Tendsto (burgersInverse c g) atBot (𝓝 0) := by
  have h := burgersInverse_tendsto_atTop hc (hg.comp continuous_neg)
    (hzero.comp tendsto_neg_atTop_atBot)
  have h' := h.neg.comp tendsto_neg_atBot_atTop
  simpa only [Function.comp_def, neg_zero, ← burgersInverse_reflect, neg_neg] using h'

theorem burgersInverse_zero_at_infty {c : ℝ} (hc : 0 < c) (g : C₀(ℝ, ℝ)) :
    Tendsto (burgersInverse c g) (cocompact ℝ) (𝓝 0) := by
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  exact ⟨burgersInverse_tendsto_atBot hc (map_continuous g)
    ((zero_at_infty g).mono_left atBot_le_cocompact),
    burgersInverse_tendsto_atTop hc (map_continuous g)
      ((zero_at_infty g).mono_left atTop_le_cocompact)⟩

theorem tanh_exp_normalized (x : ℝ) :
    Real.tanh x = (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))) := by
  rw [Real.tanh_eq, Real.exp_neg, Real.exp_neg, show 2 * x = x + x by ring,
    Real.exp_add]
  field_simp

theorem burgersProfile_tendsto_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (burgersProfile c) atTop (𝓝 (-1)) := by
  have he : Tendsto (fun x : ℝ => Real.exp (-(2 * (c * x)))) atTop (𝓝 0) := by
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_id.const_mul_atTop hc).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub he).div (tendsto_const_nhds.add he)
    (by norm_num : (1 : ℝ) + 0 ≠ 0)).neg
  change Tendsto (fun x => -Real.tanh (c * x)) atTop (𝓝 (-1))
  simpa only [tanh_exp_normalized, sub_zero, add_zero, div_one,
    Pi.neg_apply, Pi.div_apply] using h

theorem burgersProfile_tendsto_atBot {c : ℝ} (hc : 0 < c) :
    Tendsto (burgersProfile c) atBot (𝓝 1) := by
  have h := (burgersProfile_tendsto_atTop hc).neg.comp tendsto_neg_atBot_atTop
  change Tendsto (fun x => -Real.tanh (c * x)) atBot (𝓝 1)
  simpa only [Function.comp_def, burgersProfile, mul_neg, Real.tanh_neg, neg_neg] using h

/-- Continuous derivative and decay at both ends, with no smoothness assumption on the forcing. -/
theorem deriv_burgersInverse_zero_at_infty {c : ℝ} (hc : 0 < c) (g : C₀(ℝ, ℝ)) :
    Tendsto (deriv (burgersInverse c g)) (cocompact ℝ) (𝓝 0) := by
  have hv := burgersInverse_zero_at_infty hc g
  have hprod : Tendsto
      (fun x => 2 * c * Real.tanh (c * x) * burgersInverse c g x)
      (cocompact ℝ) (𝓝 0) := by
    apply squeeze_zero_norm (a := fun x => 2 * c * |burgersInverse c g x|)
    · intro x
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos hc,
        abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) (Real.abs_tanh_lt_one _).le) (abs_nonneg _)
    · simpa only [abs_zero, mul_zero] using hv.abs.const_mul (2 * c)
  have h := (zero_at_infty g).sub hprod
  have he : deriv (burgersInverse c g) =
      fun x => g x - 2 * c * Real.tanh (c * x) * burgersInverse c g x := by
    funext x
    exact (hasDerivAt_burgersInverse c (map_continuous g) x).deriv
  rw [he]
  simpa only [sub_zero] using h

end BGK

module

public import BGK.Burgers
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The characteristic exponential average

The integration variable is flight time. In particular the formula is meaningful
at zero normal velocity, where it returns the source itself. Bounds below are
proved for the actual Lebesgue integral, with integrability checked separately.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology

def exponentialAverage (q : ℝ → ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), Real.exp (-s) * q s

def transportAverage (v : ℝ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  exponentialAverage (fun s => q (x - v * s))

theorem exponentialAverage_integrable {q : ℝ → ℝ} {C : ℝ}
    (hq : Continuous q) (hC : ∀ s, |q s| ≤ C) (a : ℝ) :
    IntegrableOn (fun s => Real.exp (-s) * q s) (Ioi a) := by
  apply ((integrableOn_exp_neg_Ioi a).mul_const C).mono'
    ((Real.continuous_exp.comp continuous_neg).mul hq).aestronglyMeasurable
  exact Eventually.of_forall fun s => by
    change ‖Real.exp (-s) * q s‖ ≤ Real.exp (-s) * C
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hC s) (Real.exp_pos _).le

theorem exponentialAverage_const (c : ℝ) : exponentialAverage (fun _ => c) = c := by
  unfold exponentialAverage
  rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]

theorem abs_exponentialAverage_le {q : ℝ → ℝ} {C : ℝ}
    (hq : Continuous q) (hC : ∀ s, |q s| ≤ C) :
    |exponentialAverage q| ≤ C := by
  calc
    _ ≤ ∫ s in Ioi (0 : ℝ), |Real.exp (-s) * q s| := abs_integral_le_integral_abs
    _ ≤ ∫ s in Ioi (0 : ℝ), Real.exp (-s) * C := by
      apply integral_mono_ae (exponentialAverage_integrable hq hC 0).abs
        ((integrableOn_exp_neg_Ioi 0).mul_const C)
      exact Eventually.of_forall fun s => by
        change |Real.exp (-s) * q s| ≤ Real.exp (-s) * C
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hC s) (Real.exp_pos _).le
    _ = C := exponentialAverage_const C

theorem exponentialAverage_nonneg {q : ℝ → ℝ} (hq : ∀ s, 0 ≤ q s) :
    0 ≤ exponentialAverage q :=
  integral_nonneg (fun s => mul_nonneg (Real.exp_pos _).le (hq s))

theorem exponentialAverage_mono {p q : ℝ → ℝ} {C D : ℝ}
    (hp : Continuous p) (hq : Continuous q)
    (hC : ∀ s, |p s| ≤ C) (hD : ∀ s, |q s| ≤ D) (hpq : ∀ s, p s ≤ q s) :
    exponentialAverage p ≤ exponentialAverage q := by
  apply integral_mono_ae (exponentialAverage_integrable hp hC 0)
    (exponentialAverage_integrable hq hD 0)
  exact Eventually.of_forall fun s => mul_le_mul_of_nonneg_left (hpq s) (Real.exp_pos _).le

theorem transportAverage_const (v c x : ℝ) : transportAverage v (fun _ => c) x = c :=
  exponentialAverage_const c

theorem transportAverage_zero (q : ℝ → ℝ) (x : ℝ) : transportAverage 0 q x = q x := by
  simp [transportAverage, exponentialAverage_const]

theorem transportAverage_integrable (v x : ℝ) {q : ℝ → ℝ} {C : ℝ}
    (hq : Continuous q) (hC : ∀ y, |q y| ≤ C) :
    IntegrableOn (fun s => Real.exp (-s) * q (x - v * s)) (Ioi (0 : ℝ)) :=
  exponentialAverage_integrable (hq.comp (continuous_const.sub (continuous_const.mul continuous_id)))
    (fun s => hC (x - v * s)) 0

theorem abs_transportAverage_le (v x : ℝ) {q : ℝ → ℝ} {C : ℝ}
    (hq : Continuous q) (hC : ∀ y, |q y| ≤ C) :
    |transportAverage v q x| ≤ C :=
  abs_exponentialAverage_le (hq.comp (continuous_const.sub (continuous_const.mul continuous_id)))
    (fun s => hC (x - v * s))

theorem transportAverage_nonneg (v x : ℝ) {q : ℝ → ℝ} (hq : ∀ y, 0 ≤ q y) :
    0 ≤ transportAverage v q x := exponentialAverage_nonneg (fun s => hq (x - v * s))

/-- Dominated convergence for a family of characteristic sources. The bound is
uniform in the parameter, but need not control any spatial derivatives. -/
theorem tendsto_exponentialAverage {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {q : α → ℝ → ℝ} {p : ℝ → ℝ} {C : ℝ}
    (hq : ∀ a, Continuous (q a)) (hC : ∀ a s, |q a s| ≤ C)
    (hlim : ∀ s, Tendsto (fun a => q a s) l (𝓝 (p s))) :
    Tendsto (fun a => exponentialAverage (q a)) l (𝓝 (exponentialAverage p)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun s => Real.exp (-s) * C)
  · exact Eventually.of_forall fun a =>
      ((Real.continuous_exp.comp continuous_neg).mul (hq a)).aestronglyMeasurable
  · exact Eventually.of_forall fun a => Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hC a s) (Real.exp_pos _).le
  · exact (integrableOn_exp_neg_Ioi 0).mul_const C
  · exact Eventually.of_forall fun s => tendsto_const_nhds.mul (hlim s)

theorem continuous_transportAverage (v : ℝ) {q : ℝ → ℝ} {C : ℝ}
    (hq : Continuous q) (hC : ∀ y, |q y| ≤ C) : Continuous (transportAverage v q) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_exponentialAverage
  · intro y
    exact hq.comp (continuous_const.sub (continuous_const.mul continuous_id))
  · intro y s
    exact hC _
  · intro s
    exact hq.continuousAt.tendsto.comp (continuous_id.sub continuous_const).continuousAt.tendsto

theorem tendsto_transportAverage_atTop (v : ℝ) {q : ℝ → ℝ} {C b : ℝ}
    (hq : Continuous q) (hC : ∀ y, |q y| ≤ C) (hlim : Tendsto q atTop (𝓝 b)) :
    Tendsto (transportAverage v q) atTop (𝓝 b) := by
  rw [← exponentialAverage_const b]
  apply tendsto_exponentialAverage
  · intro x
    exact hq.comp (continuous_const.sub (continuous_const.mul continuous_id))
  · intro x s
    exact hC _
  · intro s
    apply hlim.comp
    apply tendsto_atTop.mpr
    intro b
    exact (eventually_ge_atTop (b + v * s)).mono fun x hx => by linarith

theorem tendsto_transportAverage_atBot (v : ℝ) {q : ℝ → ℝ} {C b : ℝ}
    (hq : Continuous q) (hC : ∀ y, |q y| ≤ C) (hlim : Tendsto q atBot (𝓝 b)) :
    Tendsto (transportAverage v q) atBot (𝓝 b) := by
  rw [← exponentialAverage_const b]
  apply tendsto_exponentialAverage
  · intro x
    exact hq.comp (continuous_const.sub (continuous_const.mul continuous_id))
  · intro x s
    exact hC _
  · intro s
    apply hlim.comp
    apply tendsto_atBot.mpr
    intro b
    exact (eventually_le_atBot (b + v * s)).mono fun x hx => by linarith

theorem transportAverage_translate (v h x : ℝ) (q : ℝ → ℝ) :
    transportAverage v (fun y => q (y + h)) x = transportAverage v q (x + h) := by
  unfold transportAverage
  apply congrArg exponentialAverage
  funext s
  change q (x - v * s + h) = q (x + h - v * s)
  rw [show x - v * s + h = x + h - v * s by ring]

theorem integral_Ioi_comp_add (f : ℝ → ℝ) (a h : ℝ) :
    (∫ s in Ioi a, f (s + h)) = ∫ s in Ioi (a + h), f s := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  rw [← integral_add_right_eq_self ((Ioi (a + h)).indicator f) h]
  congr 1
  funext s
  by_cases hs : a < s
  · have ht : a + h < s + h := by linarith
    simp [Set.indicator, Set.mem_Ioi, hs, ht]
  · have ht : ¬ a + h < s + h := by simpa using hs
    simp [Set.indicator, Set.mem_Ioi, hs, ht]

/-- Splitting the flight integral at a translated origin. This gives spatial
differentiability even when the source is merely continuous. -/
theorem transportAverage_flow (v x t : ℝ) {q : ℝ → ℝ} {C : ℝ}
    (hq : Continuous q) (hC : ∀ y, |q y| ≤ C) :
    transportAverage v q (x + v * t) = Real.exp (-t) *
      ((∫ s in (-t)..0, Real.exp (-s) * q (x - v * s)) + transportAverage v q x) := by
  let p : ℝ → ℝ := fun s => Real.exp (-s) * q (x - v * s)
  have hcont : Continuous (fun s => q (x - v * s)) :=
    hq.comp (continuous_const.sub (continuous_const.mul continuous_id))
  have hint (a : ℝ) : IntegrableOn p (Ioi a) :=
    exponentialAverage_integrable hcont (fun s => hC (x - v * s)) a
  have hsplit := intervalIntegral.integral_interval_add_Ioi (hint (-t)) (hint 0)
  change transportAverage v q (x + v * t) = Real.exp (-t) *
    ((∫ s in (-t)..0, p s) + ∫ s in Ioi (0 : ℝ), p s)
  rw [hsplit]
  have hchange := integral_Ioi_comp_add p 0 (-t)
  rw [zero_add] at hchange
  rw [← hchange, ← integral_const_mul]
  unfold transportAverage exponentialAverage
  congr 1
  funext s
  dsimp [p]
  rw [← mul_assoc, ← Real.exp_add]
  congr 2 <;> ring

theorem hasDerivAt_transportAverage {v : ℝ} (hv : v ≠ 0) {q : ℝ → ℝ} {C : ℝ}
    (hq : Continuous q) (hC : ∀ y, |q y| ≤ C) (x : ℝ) :
    HasDerivAt (transportAverage v q) ((q x - transportAverage v q x) / v) x := by
  let p : ℝ → ℝ := fun s => Real.exp (-s) * q (x - v * s)
  have hp : Continuous p := (Real.continuous_exp.comp continuous_neg).mul
    (hq.comp (continuous_const.sub (continuous_const.mul continuous_id)))
  have hI := intervalIntegral.integral_hasDerivAt_left
    (hp.intervalIntegrable (μ := volume) 0 0)
    (hp.stronglyMeasurableAtFilter volume (𝓝 0)) hp.continuousAt
  have hI0 : HasDerivAt (fun u => ∫ s in u..0, p s) (-p 0) (-(0 : ℝ)) := by
    simpa using hI
  have hI' := hI0.comp 0 ((hasDerivAt_id (0 : ℝ)).neg)
  have hD := ((hasDerivAt_id (0 : ℝ)).neg.exp).mul
    (hI'.add_const (transportAverage v q x))
  have hflow : HasDerivAt (fun t => transportAverage v q (x + v * t))
      (q x - transportAverage v q x) 0 := by
    convert hD using 1
    · funext t
      exact transportAverage_flow v x t hq hC
    · simp [p]
      ring
  have harg : HasDerivAt (fun y : ℝ => (y - x) / v) (1 / v) x :=
    ((hasDerivAt_id x).sub_const x).div_const v
  have hflow' : HasDerivAt (fun t => transportAverage v q (x + v * t))
      (q x - transportAverage v q x) ((x - x) / v) := by simpa using hflow
  have h := hflow'.comp x harg
  convert h using 1
  · funext y
    congr 1
    field_simp
    ring
  · ring

theorem transport_duhamel {v : ℝ} {q f : ℝ → ℝ}
    (hq : Continuous q) (hf : ∀ x, HasDerivAt f ((q x - f x) / v) x) (a b : ℝ) :
    f b = Real.exp (-(b - a) / v) * f a +
      ∫ t in a..b, Real.exp (-(b - t) / v) / v * q t := by
  have hD (x : ℝ) : HasDerivAt (fun t => Real.exp (t / v) * f t)
      (Real.exp (x / v) / v * q x) x := by
    convert (((hasDerivAt_id x).div_const v).exp).mul (hf x) using 1
    · rfl
    · simp only [id_eq]
      ring
  have hc : Continuous (fun t => Real.exp (t / v) / v * q t) :=
    ((Real.continuous_exp.comp (continuous_id.div_const v)).div_const v).mul hq
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t)
    (hc.intervalIntegrable (μ := volume) a b)
  have he (s : ℝ) : Real.exp (-b / v) * Real.exp (s / v) = Real.exp (-(b - s) / v) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he0 : Real.exp (-b / v) * Real.exp (b / v) = 1 := by rw [he]; simp
  have hJ : (∫ t in a..b, Real.exp (-(b - t) / v) / v * q t) =
      Real.exp (-b / v) * (∫ t in a..b, Real.exp (t / v) / v * q t) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    rw [← he]
    ring
  rw [hJ, hI, mul_sub, ← mul_assoc, he0, one_mul, ← mul_assoc, he]
  ring

theorem transportAverage_duhamel {v : ℝ} (hv : v ≠ 0) {q : ℝ → ℝ} {C : ℝ}
    (hq : Continuous q) (hC : ∀ y, |q y| ≤ C) (a b : ℝ) :
    transportAverage v q b = Real.exp (-(b - a) / v) * transportAverage v q a +
      ∫ t in a..b, Real.exp (-(b - t) / v) / v * q t :=
  transport_duhamel hq (hasDerivAt_transportAverage hv hq hC) a b

theorem bounded_homogeneous_transport_zero {v C : ℝ} (hv : v ≠ 0) {f : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (-f x / v) x) (hC : ∀ x, |f x| ≤ C) : f = 0 := by
  have hf' : ∀ x, HasDerivAt f (((fun _ => (0 : ℝ)) x - f x) / v) x := by
    simpa only [zero_sub] using hf
  funext x
  have hb (t : ℝ) : |f x| ≤ Real.exp (-t) * C := by
    have h := transport_duhamel continuous_const hf' (x - v * t) x
    have he : -(x - (x - v * t)) / v = -t := by field_simp; ring
    simp only [mul_zero, intervalIntegral.integral_zero, add_zero, he] at h
    rw [h, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hC _) (Real.exp_pos _).le
  have hlim : Tendsto (fun t : ℝ => Real.exp (-t) * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const C
  have hz : |f x| ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hb)
  exact abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))

theorem bounded_deriv_eq_self_zero {C : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f x) x) (hC : ∀ x, |f x| ≤ C) : f = 0 := by
  apply bounded_homogeneous_transport_zero (v := -1) (by norm_num) (hC := hC)
  simpa using hf

/-- Uniqueness of the bounded characteristic solution, before imposing the
nonlinear moment closure. This is linear transport uniqueness, not shock
uniqueness for the BGK equation. -/
theorem transportAverage_unique {v C D : ℝ} (hv : v ≠ 0) {q f : ℝ → ℝ}
    (hq : Continuous q) (hqC : ∀ x, |q x| ≤ C) (hfD : ∀ x, |f x| ≤ D)
    (hf : ∀ x, HasDerivAt f ((q x - f x) / v) x) : f = transportAverage v q := by
  have hD (x : ℝ) : HasDerivAt (fun y => f y - transportAverage v q y)
      (-(f x - transportAverage v q x) / v) x := by
    convert (hf x).sub (hasDerivAt_transportAverage hv hq hqC x) using 1
    ring
  have hb (x : ℝ) : |f x - transportAverage v q x| ≤ D + C :=
    (abs_sub _ _).trans (add_le_add (hfD x) (abs_transportAverage_le _ _ hq hqC))
  have hz := bounded_homogeneous_transport_zero hv hD hb
  funext x
  exact sub_eq_zero.mp (congrFun hz x)

end BGK

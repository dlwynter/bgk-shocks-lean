module

public import BGK.BurgersSpace
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# A perturbative existence theorem for the Burgers shock

The linear inverse, function space, quadratic estimates, invariant ball and
contraction are proved here or in the imported Burgers modules. The only
analytic inputs left in this scalar theorem are the stated size and Lipschitz
bounds on the remainder `R`. Establishing them for the actual BGK reduction
is a separate, unresolved kinetic problem.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open Filter Set Metric
open scoped Topology ZeroAtInfty NNReal

def burgersQuadratic (c : ℝ) (v : PhaseC1) : DecayingFunction :=
  c • (v.value * v.value)

theorem norm_burgersQuadratic_le {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    {v : PhaseC1} (hv : ‖v‖ ≤ r) : ‖burgersQuadratic c v‖ ≤ c * r ^ 2 := by
  rw [burgersQuadratic, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  calc
    ‖v.value * v.value‖ ≤ ‖v.value‖ * ‖v.value‖ := norm_mul_le _ _
    _ ≤ r * r := mul_le_mul (v.norm_value_le.trans hv) (v.norm_value_le.trans hv)
      (norm_nonneg _) hr
    _ = r ^ 2 := by ring

theorem norm_burgersQuadratic_sub_le {c r : ℝ} (hc : 0 < c) (_hr : 0 ≤ r)
    {v w : PhaseC1} (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ r) :
    ‖burgersQuadratic c v - burgersQuadratic c w‖ ≤ 2 * c * r * ‖v - w‖ := by
  have he : burgersQuadratic c v - burgersQuadratic c w =
      c • ((v.value - w.value) * (v.value + w.value)) := by
    apply ZeroAtInftyContinuousMap.ext
    intro x
    change c * (v.value x * v.value x) - c * (w.value x * w.value x) =
      c * ((v.value x - w.value x) * (v.value x + w.value x))
    ring
  have hdiff : ‖v.value - w.value‖ ≤ ‖v - w‖ := (v - w).norm_value_le
  have hsum : ‖v.value + w.value‖ ≤ 2 * r :=
    (norm_add_le _ _).trans (by linarith [v.norm_value_le, w.norm_value_le])
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  calc
    c * ‖(v.value - w.value) * (v.value + w.value)‖ ≤
        c * (‖v.value - w.value‖ * ‖v.value + w.value‖) :=
      mul_le_mul_of_nonneg_left (norm_mul_le _ _) hc.le
    _ ≤ c * (‖v - w‖ * (2 * r)) := mul_le_mul_of_nonneg_left
      (mul_le_mul hdiff hsum (norm_nonneg _) (norm_nonneg _)) hc.le
    _ = 2 * c * r * ‖v - w‖ := by ring

def burgersIteration (c : ℝ) (hc : 0 < c) (R : PhaseC1 → DecayingFunction)
    (v : PhaseC1) : PhaseC1 := burgersInverseL c hc (burgersQuadratic c v - R v)

theorem norm_burgersIteration_le {c r ε : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    {R : PhaseC1 → DecayingFunction} {v : PhaseC1} (hv : ‖v‖ ≤ r) (hR : ‖R v‖ ≤ ε) :
    ‖burgersIteration c hc R v‖ ≤ burgersInverseBound c * (c * r ^ 2 + ε) := by
  calc
    ‖burgersIteration c hc R v‖ ≤ burgersInverseBound c * ‖burgersQuadratic c v - R v‖ :=
      norm_burgersInverseC1_le hc _
    _ ≤ burgersInverseBound c * (c * r ^ 2 + ε) :=
      mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (norm_burgersQuadratic_le hc hr hv) hR))
        (burgersInverseBound_pos hc).le

theorem norm_burgersIteration_sub_le {c r η : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    {R : PhaseC1 → DecayingFunction} {v w : PhaseC1} (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ r)
    (hR : ‖R v - R w‖ ≤ η * ‖v - w‖) :
    ‖burgersIteration c hc R v - burgersIteration c hc R w‖ ≤
      burgersInverseBound c * (2 * c * r + η) * ‖v - w‖ := by
  have he : (burgersQuadratic c v - R v) - (burgersQuadratic c w - R w) =
      (burgersQuadratic c v - burgersQuadratic c w) - (R v - R w) := by abel
  unfold burgersIteration
  rw [← map_sub, he]
  calc
    ‖burgersInverseL c hc ((burgersQuadratic c v - burgersQuadratic c w) - (R v - R w))‖ ≤
        burgersInverseBound c * ‖(burgersQuadratic c v - burgersQuadratic c w) - (R v - R w)‖ :=
      norm_burgersInverseC1_le hc _
    _ ≤ burgersInverseBound c *
        (2 * c * r * ‖v - w‖ + η * ‖v - w‖) :=
      mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans
          (add_le_add (norm_burgersQuadratic_sub_le hc hr hv hw) hR))
        (burgersInverseBound_pos hc).le
    _ = burgersInverseBound c * (2 * c * r + η) * ‖v - w‖ := by ring

/-- A complete invariant-ball argument using the proved integral inverse. -/
theorem exists_burgers_correction {c r ε η : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (R : PhaseC1 → DecayingFunction)
    (hsize : ∀ v, ‖v‖ ≤ r → ‖R v‖ ≤ ε)
    (hlip : ∀ v w, ‖v‖ ≤ r → ‖w‖ ≤ r → ‖R v - R w‖ ≤ η * ‖v - w‖)
    (hball : burgersInverseBound c * (c * r ^ 2 + ε) ≤ r)
    (hcontract : burgersInverseBound c * (2 * c * r + η) ≤ 1 / 2) :
    ∃ v : PhaseC1, ‖v‖ ≤ r ∧ burgersLinearL c v = burgersQuadratic c v - R v := by
  let T := burgersIteration c hc R
  have hmaps : MapsTo T (closedBall 0 r) (closedBall 0 r) := by
    intro v hv
    have hv' : ‖v‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using hv
    simpa only [mem_closedBall, dist_zero_right] using
      (norm_burgersIteration_le hc hr hv' (hsize v hv')).trans hball
  have hcon : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict T _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    change dist (T v.1) (T w.1) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist v.1 w.1
    rw [dist_eq_norm, dist_eq_norm]
    have hv : ‖v.1‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using v.2
    have hw : ‖w.1‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using w.2
    have h := (norm_burgersIteration_sub_le hc hr hv hw (hlip v.1 w.1 hv hw)).trans
      (mul_le_mul_of_nonneg_right hcontract (norm_nonneg _))
    simpa using h
  obtain ⟨v, hv, hfixed, _⟩ := hcon.exists_fixedPoint' isClosed_closedBall.isComplete hmaps
    (x := 0) (by simpa only [mem_closedBall, dist_self] using hr) (edist_ne_top _ _)
  refine ⟨v, by simpa only [mem_closedBall, dist_zero_right] using hv, ?_⟩
  have h := congrArg (burgersLinearL c) hfixed.eq
  change burgersLinearL c (burgersInverseL c hc (burgersQuadratic c v - R v)) =
    burgersLinearL c v at h
  rw [burgersLinear_inverse hc] at h
  exact h.symm

def correctedBurgersProfile (c : ℝ) (v : PhaseC1) (x : ℝ) : ℝ :=
  burgersProfile c x + v.value x

theorem correctedBurgersProfile_phase (c : ℝ) (v : PhaseC1) :
    correctedBurgersProfile c v 0 = 0 := by
  rw [correctedBurgersProfile, burgersProfile_zero, v.phase, add_zero]

theorem correctedBurgersProfile_limits {c : ℝ} (hc : 0 < c) (v : PhaseC1) :
    Tendsto (correctedBurgersProfile c v) atBot (𝓝 1) ∧
    Tendsto (correctedBurgersProfile c v) atTop (𝓝 (-1)) := by
  unfold correctedBurgersProfile
  constructor
  · simpa only [add_zero] using (burgersProfile_tendsto_atBot hc).add
      ((zero_at_infty v.value).mono_left atBot_le_cocompact)
  · simpa only [add_zero] using (burgersProfile_tendsto_atTop hc).add
      ((zero_at_infty v.value).mono_left atTop_le_cocompact)

theorem correctedBurgersProfile_equation {c : ℝ} {R : PhaseC1 → DecayingFunction}
    {v : PhaseC1} (hv : burgersLinearL c v = burgersQuadratic c v - R v) (x : ℝ) :
    HasDerivAt (correctedBurgersProfile c v)
      (-c * (1 - correctedBurgersProfile c v x ^ 2) - R v x) x := by
  have he := congrArg (fun f : DecayingFunction => f x) hv
  change v.slope x + 2 * c * (Real.tanh (c * x) * v.value x) =
    c * (v.value x * v.value x) - R v x at he
  have h := (hasDerivAt_burgersProfile c x).add (v.hasDerivAt x)
  convert h using 1
  · rfl
  · unfold correctedBurgersProfile burgersProfile at *
    nlinarith

/-- An explicit permissible amplitude for remainder bounds `A*a`. -/
def burgersAmplitudeThreshold (c A : ℝ) : ℝ :=
  1 / (2 * burgersInverseBound c * A * (4 * c * burgersInverseBound c + 1))

theorem burgersAmplitudeThreshold_pos {c A : ℝ} (hc : 0 < c) (hA : 0 < A) :
    0 < burgersAmplitudeThreshold c A := by
  unfold burgersAmplitudeThreshold
  have hK := burgersInverseBound_pos hc
  positivity

/-- The scalar construction works for every sufficiently small positive amplitude,
with a correction bounded by a constant times the amplitude. All smallness
inequalities are discharged using the explicit threshold. -/
theorem exists_small_burgers_shock {c A a : ℝ} (hc : 0 < c) (hA : 0 < A) (ha : 0 < a)
    (hsmall : a ≤ burgersAmplitudeThreshold c A) (R : PhaseC1 → DecayingFunction)
    (hsize : ∀ v, ‖v‖ ≤ 2 * burgersInverseBound c * A * a → ‖R v‖ ≤ A * a)
    (hlip : ∀ v w, ‖v‖ ≤ 2 * burgersInverseBound c * A * a →
      ‖w‖ ≤ 2 * burgersInverseBound c * A * a →
      ‖R v - R w‖ ≤ A * a * ‖v - w‖) :
    ∃ v : PhaseC1, ‖v‖ ≤ 2 * burgersInverseBound c * A * a ∧
      correctedBurgersProfile c v 0 = 0 ∧
      Tendsto (correctedBurgersProfile c v) atBot (𝓝 1) ∧
      Tendsto (correctedBurgersProfile c v) atTop (𝓝 (-1)) ∧
      (∀ x, HasDerivAt (correctedBurgersProfile c v)
        (-c * (1 - correctedBurgersProfile c v x ^ 2) - R v x) x) := by
  let K := burgersInverseBound c
  have hK : 0 < K := burgersInverseBound_pos hc
  have hden : 0 < 2 * K * A * (4 * c * K + 1) := by positivity
  have hs : a * (2 * K * A * (4 * c * K + 1)) ≤ 1 :=
    (le_div_iff₀ hden).mp hsmall
  have hcon : K * (2 * c * (2 * K * A * a) + A * a) ≤ 1 / 2 := by
    nlinarith
  have hbase : 4 * c * K ^ 2 * A * a ≤ 1 := by
    have hn : 0 ≤ 2 * K * A * a := by positivity
    nlinarith
  have hball : K * (c * (2 * K * A * a) ^ 2 + A * a) ≤ 2 * K * A * a := by
    have hmul := mul_le_mul_of_nonneg_right hbase (show 0 ≤ K * A * a by positivity)
    nlinarith
  obtain ⟨v, hv, he⟩ := exists_burgers_correction hc (by positivity : 0 ≤ 2 * K * A * a)
    R hsize hlip hball hcon
  exact ⟨v, hv, correctedBurgersProfile_phase c v,
    (correctedBurgersProfile_limits hc v).1, (correctedBurgersProfile_limits hc v).2,
    correctedBurgersProfile_equation he⟩

end BGK

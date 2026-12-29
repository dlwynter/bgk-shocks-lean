module

public import BGK.BurgersContraction

/-! # Uniqueness in the proved Burgers contraction domain -/

@[expose] public noncomputable section
namespace BGK
open Filter Set Metric
open scoped Topology ZeroAtInfty

/-- The contraction estimate already used for existence also proves uniqueness
of solutions of the exact phase-fixed equation in the same ball. -/
theorem burgers_correction_unique {c r η : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    {R : PhaseC1 → DecayingFunction} {v w : PhaseC1}
    (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ r)
    (hlip : ‖R v - R w‖ ≤ η * ‖v - w‖)
    (hcontract : burgersInverseBound c * (2 * c * r + η) < 1)
    (hev : burgersLinearL c v = burgersQuadratic c v - R v)
    (hew : burgersLinearL c w = burgersQuadratic c w - R w) : v = w := by
  have hfv : burgersIteration c hc R v = v := by
    rw [burgersIteration, ← hev, burgersInverse_linear hc]
  have hfw : burgersIteration c hc R w = w := by
    rw [burgersIteration, ← hew, burgersInverse_linear hc]
  have h := norm_burgersIteration_sub_le hc hr hv hw hlip
  rw [hfv, hfw] at h
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (v - w)]

/-- Reverse the scalar differential equation without assuming that the
solution was obtained by the fixed-point construction. -/
theorem burgersLinear_eq_of_corrected_equation {c : ℝ}
    {R : PhaseC1 → DecayingFunction} {v : PhaseC1}
    (h : ∀ x, HasDerivAt (correctedBurgersProfile c v)
      (-c * (1 - correctedBurgersProfile c v x ^ 2) - R v x) x) :
    burgersLinearL c v = burgersQuadratic c v - R v := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  have hd := ((hasDerivAt_burgersProfile c x).add (v.hasDerivAt x)).unique (h x)
  change v.slope x + 2 * c * (Real.tanh (c * x) * v.value x) =
    c * (v.value x * v.value x) - R v x
  dsimp [correctedBurgersProfile, burgersProfile] at hd
  nlinarith

theorem small_burgers_shock_unique {c A a : ℝ} (hc : 0 < c)
    (hA : 0 < A) (ha : 0 < a) (hsmall : a ≤ burgersAmplitudeThreshold c A)
    {R : PhaseC1 → DecayingFunction} {v w : PhaseC1}
    (hv : ‖v‖ ≤ 2 * burgersInverseBound c * A * a)
    (hw : ‖w‖ ≤ 2 * burgersInverseBound c * A * a)
    (hlip : ‖R v - R w‖ ≤ A * a * ‖v - w‖)
    (hev : ∀ x, HasDerivAt (correctedBurgersProfile c v)
      (-c * (1 - correctedBurgersProfile c v x ^ 2) - R v x) x)
    (hew : ∀ x, HasDerivAt (correctedBurgersProfile c w)
      (-c * (1 - correctedBurgersProfile c w x ^ 2) - R w x) x) : v = w := by
  have hK := burgersInverseBound_pos hc
  have hs : a * (2 * burgersInverseBound c * A * (4 * c * burgersInverseBound c + 1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp hsmall
  apply burgers_correction_unique hc (by positivity) hv hw hlip
    (show burgersInverseBound c *
      (2 * c * (2 * burgersInverseBound c * A * a) + A * a) < 1 by nlinarith)
  · exact burgersLinear_eq_of_corrected_equation hev
  · exact burgersLinear_eq_of_corrected_equation hew

end BGK

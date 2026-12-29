module

public import BGK.SonicFluxShockExistence
public import BGK.BurgersUniqueness

/-! # Local uniqueness for the actual nonlinear BGK flux equation

These statements quantify over all corrections in the indicated phase ball,
including those not produced by the existence construction. Exhaustive
capture of arbitrary admissible kinetic profiles is a separate obligation.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set Metric
open scoped Topology BoundedContinuousFunction
attribute [local irreducible] sonicSlowCenterSolverL sonicCenterSolverL fluxSonicPhysicalInverseL

namespace BGKSlaveMapData
variable {n : ℕ} {κ m M R : ℝ} {hκ : 0 < κ} {hm : 0 < m}

theorem reconstructedFluxPath_zero_iff_burgers_equation
    (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : 0 < amplitude (gasDimension n) m)
    (hends : ∀ w : ScalarPath, ‖w‖ ≤ M → Tendsto w atBot (𝓝 1) → Tendsto w atTop (𝓝 (-1)) →
      NoncenterZeroEnds (D.normalized w))
    (hD : ∀ w : ScalarPath, ‖w‖ < M → ∀ v : ScalarPath, PathZeroEnds v →
      NoncenterZeroEnds (fderiv ℝ D.normalized w v))
    {v : PhaseC1} (hv : ‖(burgersPathJet (weakBurgersSpeed (gasDimension n) m) v).1‖ < M) :
    fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)
      (D.reconstructedFluxPath (burgersPathJet (weakBurgersSpeed (gasDimension n) m) v).1) = 0 ↔
    burgersLinearL (weakBurgersSpeed (gasDimension n) m) v =
      burgersQuadratic (weakBurgersSpeed (gasDimension n) m) v -
        D.burgersRemainder (weakBurgersSpeed (gasDimension n) m) v := by
  let c := weakBurgersSpeed (gasDimension n) m
  have hc : 0 < c := weakBurgersSpeed_pos (gasDimension_ge_one n) hm
  have hE := D.burgersRemainder_toBCF ha hc hends hD hv
  have hEz (z : ℝ) : D.burgersRemainder c v z = D.scalarRemainder (burgersPathJet c v) z :=
    congrArg (fun q : ScalarPath => q z) hE
  rw [reconstructedFluxPath, D.full_equation_iff_scalarRemainder ha.ne' hv (burgersPathJet c v).2
    (burgersPathJet_hasDerivAt c v) (burgersPathJet_slope_zero_ends hc v).uniformContinuous]
  constructor
  · intro he
    apply burgersLinear_eq_of_corrected_equation
    intro z
    have hd := burgersPathJet_hasDerivAt c v z
    convert hd using 1
    · funext x
      rfl
    · have hh := he z
      change (burgersPathJet c v).2 z + c * (1 - correctedBurgersProfile c v z ^ 2) +
        D.scalarRemainder (burgersPathJet c v) z = 0 at hh
      rw [hEz]
      linarith
  · intro he z
    have hd := (burgersPathJet_hasDerivAt c v z).unique (correctedBurgersProfile_equation he z)
    change (burgersPathJet c v).2 z = -c * (1 - (burgersPathJet c v).1 z ^ 2) - D.burgersRemainder c v z at hd
    change (burgersPathJet c v).2 z + c * (1 - (burgersPathJet c v).1 z ^ 2) + D.scalarRemainder (burgersPathJet c v) z = 0
    rw [hEz] at hd
    linarith

/-- Existence and uniqueness in the actual BGK phase ball, with every
analytic hypothesis exactly matching the already proved uniform bounds. -/
theorem existsUnique_burgersCorrection_of_scalar_bounds
    (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : 0 < amplitude (gasDimension n) m) {A : ℝ} (hA : 0 < A)
    (hsmall : amplitude (gasDimension n) m ≤ burgersAmplitudeThreshold (weakBurgersSpeed (gasDimension n) m) (2 * A))
    (hvalue : 1 + 2 * burgersInverseBound (weakBurgersSpeed (gasDimension n) m) * (2 * A) * amplitude (gasDimension n) m < M)
    (hslope : 2 * |weakBurgersSpeed (gasDimension n) m| +
      2 * burgersInverseBound (weakBurgersSpeed (gasDimension n) m) * (2 * A) * amplitude (gasDimension n) m ≤ M)
    (hends : ∀ w : ScalarPath, ‖w‖ ≤ M → Tendsto w atBot (𝓝 1) → Tendsto w atTop (𝓝 (-1)) →
      NoncenterZeroEnds (D.normalized w))
    (hD : ∀ w : ScalarPath, ‖w‖ < M → ∀ v : ScalarPath, PathZeroEnds v →
      NoncenterZeroEnds (fderiv ℝ D.normalized w v))
    (hR : ∀ w w' : ScalarPath, ‖w‖ < M → ‖w'‖ ≤ M →
      (∀ x, HasDerivAt w (w' x) x) → UniformContinuous w' →
      ‖D.scalarRemainder (w, w')‖ ≤ A * amplitude (gasDimension n) m ∧
      ∀ v v' : ScalarPath, (∀ x, HasDerivAt v (v' x) x) → UniformContinuous v' →
        ‖fderiv ℝ D.scalarRemainder (w, w') (v, v')‖ ≤
          A * amplitude (gasDimension n) m * (‖v‖ + ‖v'‖)) :
    ∃! v : PhaseC1,
      ‖v‖ ≤ 2 * burgersInverseBound (weakBurgersSpeed (gasDimension n) m) * (2 * A) * amplitude (gasDimension n) m ∧
      fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)
        (D.reconstructedFluxPath (burgersPathJet (weakBurgersSpeed (gasDimension n) m) v).1) = 0 := by
  let c := weakBurgersSpeed (gasDimension n) m
  have hc : 0 < c := weakBurgersSpeed_pos (gasDimension_ge_one n) hm
  obtain ⟨hsize, hlip⟩ := D.burgersRemainder_bounds ha hc hA.le hvalue hslope hends hD hR
  have hmem (v : PhaseC1)
      (hv : ‖v‖ ≤ 2 * burgersInverseBound c * (2 * A) * amplitude (gasDimension n) m) :
      ‖(burgersPathJet c v).1‖ < M :=
    (burgersPathJet_norms c v).1.trans_lt ((add_le_add le_rfl hv).trans_lt hvalue)
  obtain ⟨v, hv, _, _, _, he⟩ := exists_small_burgers_shock hc (by positivity : 0 < 2 * A) ha
    hsmall (D.burgersRemainder c) (fun v hv => (hsize v hv).trans (by nlinarith)) hlip
  have hev := burgersLinear_eq_of_corrected_equation he
  refine ⟨v, ⟨hv, (D.reconstructedFluxPath_zero_iff_burgers_equation ha hends hD (hmem v hv)).mpr hev⟩, ?_⟩
  intro u hu
  have heu := (D.reconstructedFluxPath_zero_iff_burgers_equation ha hends hD (hmem u hu.1)).mp hu.2
  exact small_burgers_shock_unique hc (by positivity) ha hsmall hu.1 hv (hlip u v hu.1 hv)
    (correctedBurgersProfile_equation heu) he

end BGKSlaveMapData
end BGK

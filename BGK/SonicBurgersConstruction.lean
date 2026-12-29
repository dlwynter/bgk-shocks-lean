module

public import BGK.SonicBurgersRemainder

/-! # Burgers contraction applied to the complete actual BGK remainder -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set Metric
open scoped Topology BoundedContinuousFunction

attribute [local irreducible] sonicSlowCenterSolverL sonicCenterSolverL fluxSonicPhysicalInverseL

/-- A zero of the actual physical flux-chart equation with the two Euler
endstates. This is a construction interface, not an extra assumption on profiles. -/
structure FluxShockData (n : ℕ) (κ : ℝ) (hκ : 0 < κ) (m : ℝ) where
  path : FluxPath
  physical : path ∈ FluxPathGaussianDomain n κ
  equation : fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m) path = 0
  left : Tendsto (fun x => fluxEvaluationL x path) atBot (𝓝 (1, (m, momentumFlux m)))
  right : Tendsto (fun x => fluxEvaluationL x path) atTop
    (𝓝 (downstreamVolume (gasDimension n) m, (m, momentumFlux m)))

namespace BGKSlaveMapData
variable {n : ℕ} {κ m M R : ℝ} {hκ : 0 < κ} {hm : 0 < m}

def reconstructedFluxPath (D : BGKSlaveMapData n κ hκ m hm M R) (w : ScalarPath) : FluxPath :=
  sonicFluxPath n m +
    (amplitude (gasDimension n) m • pathScaleL ℝ (amplitude (gasDimension n) m) w,
      D.toFun (pathScaleL ℝ (amplitude (gasDimension n) m) w))

theorem reconstructedFluxPath_physical (D : BGKSlaveMapData n κ hκ m hm M R)
    {w : ScalarPath} (hw : ‖w‖ ≤ M) : D.reconstructedFluxPath w ∈ FluxPathGaussianDomain n κ :=
  D.physical _ ((norm_pathScaleL_le ℝ _ w).trans hw)

theorem reconstructedFluxPath_limits (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : 0 < amplitude (gasDimension n) m)
    (hends : ∀ w : ScalarPath, ‖w‖ ≤ M → Tendsto w atBot (𝓝 1) → Tendsto w atTop (𝓝 (-1)) →
      NoncenterZeroEnds (D.normalized w))
    {w : ScalarPath} (hw : ‖w‖ ≤ M) (hl : Tendsto w atBot (𝓝 1)) (hr : Tendsto w atTop (𝓝 (-1))) :
    Tendsto (fun x => fluxEvaluationL x (D.reconstructedFluxPath w)) atBot (𝓝 (1, (m, momentumFlux m))) ∧
    Tendsto (fun x => fluxEvaluationL x (D.reconstructedFluxPath w)) atTop
      (𝓝 (downstreamVolume (gasDimension n) m, (m, momentumFlux m))) := by
  let a := amplitude (gasDimension n) m
  let u := pathScaleL ℝ a w
  have hu : ‖u‖ ≤ M := (norm_pathScaleL_le ℝ a w).trans hw
  have hul : Tendsto u atBot (𝓝 1) := pathScaleL_tendsto_atBot ha hl
  have hur : Tendsto u atTop (𝓝 (-1)) := pathScaleL_tendsto_atTop ha hr
  have hZ : NoncenterZeroEnds (D.toFun u) := by
    rw [← D.normalized_reconstruct hu]
    exact (hends u hu hul hur).smul _
  have hleft : sonicVolume (gasDimension n) m + a * 1 = 1 := by unfold sonicVolume a amplitude; ring
  have hright : sonicVolume (gasDimension n) m + a * (-1) = downstreamVolume (gasDimension n) m := by
    unfold sonicVolume a amplitude; ring
  constructor
  · change Tendsto (fun x => (sonicVolume (gasDimension n) m + a * u x,
      (m + (D.toFun u).1 x, momentumFlux m + (D.toFun u).2 x))) _ _
    simpa only [hleft, add_zero] using
      ((tendsto_const_nhds (x := sonicVolume (gasDimension n) m)).add (hul.const_mul a)).prodMk_nhds
        (((tendsto_const_nhds (x := m)).add hZ.1.1).prodMk_nhds
          ((tendsto_const_nhds (x := momentumFlux m)).add hZ.2.1))
  · change Tendsto (fun x => (sonicVolume (gasDimension n) m + a * u x,
      (m + (D.toFun u).1 x, momentumFlux m + (D.toFun u).2 x))) _ _
    simpa only [hright, add_zero] using
      ((tendsto_const_nhds (x := sonicVolume (gasDimension n) m)).add (hur.const_mul a)).prodMk_nhds
        (((tendsto_const_nhds (x := m)).add hZ.1.2).prodMk_nhds
          ((tendsto_const_nhds (x := momentumFlux m)).add hZ.2.2))

theorem exists_fluxShockData_of_scalar_bounds (D : BGKSlaveMapData n κ hκ m hm M R)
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
    Nonempty (FluxShockData n κ hκ m) := by
  let c := weakBurgersSpeed (gasDimension n) m
  let a := amplitude (gasDimension n) m
  have hc : 0 < c := weakBurgersSpeed_pos (gasDimension_ge_one n) hm
  obtain ⟨hsize, hlip⟩ := D.burgersRemainder_bounds ha hc hA.le hvalue hslope hends hD hR
  obtain ⟨v, hv, _, hleft, hright, hsolve⟩ := exists_small_burgers_shock hc (by positivity : 0 < 2 * A) ha
    hsmall (D.burgersRemainder c) (fun v hv => (hsize v hv).trans (by nlinarith)) hlip
  have hw : ‖(burgersPathJet c v).1‖ < M := (burgersPathJet_norms c v).1.trans_lt
    ((add_le_add le_rfl hv).trans_lt hvalue)
  have hE := D.burgersRemainder_toBCF ha hc hends hD hw
  have heq : fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)
      (D.reconstructedFluxPath (burgersPathJet c v).1) = 0 := by
    apply (D.full_equation_iff_scalarRemainder ha.ne' hw (burgersPathJet c v).2
      (burgersPathJet_hasDerivAt c v) (burgersPathJet_slope_zero_ends hc v).uniformContinuous).mpr
    intro z
    have hd := (burgersPathJet_hasDerivAt c v z).unique (hsolve z)
    have hEz := congrArg (fun q : ScalarPath => q z) hE
    change D.burgersRemainder c v z = D.scalarRemainder (burgersPathJet c v) z at hEz
    change (burgersPathJet c v).2 z = -c * (1 - (burgersPathJet c v).1 z ^ 2) - D.burgersRemainder c v z at hd
    change (burgersPathJet c v).2 z + c * (1 - (burgersPathJet c v).1 z ^ 2) + D.scalarRemainder (burgersPathJet c v) z = 0
    linarith
  have hlr := D.reconstructedFluxPath_limits ha hends hw.le (burgersPathJet_limits hc v).1 (burgersPathJet_limits hc v).2
  exact ⟨⟨_, D.reconstructedFluxPath_physical hw.le, heq, hlr.1, hlr.2⟩⟩

end BGKSlaveMapData
end BGK

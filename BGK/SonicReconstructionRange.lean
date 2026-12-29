module

public import BGK.SonicPhaseKernel
public import BGK.ClosedFluxRange

/-! # The full scalar resolvent range inside the actual reconstruction image -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology BoundedContinuousFunction ZeroAtInfty
attribute [local irreducible] fluxSonicPhysicalInverseL
namespace BGKSlaveMapData
variable {n : ℕ} {κ m M R : ℝ} {hκ : 0 < κ} {hm : 0 < m}

theorem reconstructed_slave_derivative_zero (D : BGKSlaveMapData n κ hκ m hm M R)
    {w : ScalarPath} (hw : ‖w‖ < M) (u : ScalarPath) :
    sonicSlaveSolverL hm
      (fderiv ℝ (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)) (D.reconstructedFluxPath w)
        (fderiv ℝ D.reconstructedFluxPath w u)) = 0 := by
  have hd := (sonicSlaveSolverL (n := n) hm).hasFDerivAt.comp w
    (((contDiffAt_fullFluxPathMomentOperator hκ (shockCollisionFlux n m)
      (D.reconstructedFluxPath_physical hw.le)).differentiableAt (by simp)).hasFDerivAt.comp w
        (D.reconstructedFluxPath_hasFDerivAt hw).differentiableAt.hasFDerivAt)
  have he : (fun v : ScalarPath => (0 : NoncenterPath)) =ᶠ[𝓝 w]
      (fun v => sonicSlaveSolverL hm
        (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m) (D.reconstructedFluxPath v))) := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hw)] with v hv
    exact (D.equation _ ((norm_pathScaleL_le ℝ _ v).trans hv.le)).symm
  have hzero := (hd.congr_of_eventuallyEq he).unique (hasFDerivAt_const (0 : NoncenterPath) w)
  exact congrArg (fun L : ScalarPath →L[ℝ] NoncenterPath => L u) hzero

theorem reconstructed_derivative_zero_ends (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : 0 < amplitude (gasDimension n) m)
    (hD : ∀ w : ScalarPath, ‖w‖ < M → ∀ u : ScalarPath, PathZeroEnds u →
      NoncenterZeroEnds (fderiv ℝ D.normalized w u))
    {w : ScalarPath} (hw : ‖w‖ < M) (u : ScalarPath) (hu : PathZeroEnds u) :
    FluxZeroEnds (fderiv ℝ D.reconstructedFluxPath w u) := by
  rw [(D.reconstructedFluxPath_hasFDerivAt hw).fderiv]
  have hsw : ‖pathScaleL ℝ (amplitude (gasDimension n) m) w‖ < M :=
    (norm_pathScaleL_le ℝ _ w).trans_lt hw
  constructor
  · exact (hu.pathScale ha).smul _
  · change NoncenterZeroEnds (fderiv ℝ D.toFun _ (pathScaleL ℝ (amplitude (gasDimension n) m) u))
    rw [D.fderiv_toFun_normalized hsw]
    exact (hD _ hsw _ (hu.pathScale ha)).smul _

theorem reconstructed_derivative_phase (D : BGKSlaveMapData n κ hκ m hm M R)
    {w : ScalarPath} (hw : ‖w‖ < M) (u : PhaseC1) :
    (fderiv ℝ D.reconstructedFluxPath w u.value.toBCF).1 0 = 0 := by
  rw [(D.reconstructedFluxPath_hasFDerivAt hw).fderiv]
  change amplitude (gasDimension n) m * u.value (amplitude (gasDimension n) m * 0) = 0
  rw [mul_zero, u.phase, mul_zero]

/-- The actual full reconstruction image contains every center resolvent
output with zero phase and zero noncenter forcing. -/
theorem reconstructed_resolvent_range (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : 0 < amplitude (gasDimension n) m)
    (hends : ∀ w : ScalarPath, ‖w‖ ≤ M → Tendsto w atBot (𝓝 1) → Tendsto w atTop (𝓝 (-1)) →
      NoncenterZeroEnds (D.normalized w))
    (hD : ∀ w : ScalarPath, ‖w‖ < M → ∀ u : ScalarPath, PathZeroEnds u →
      NoncenterZeroEnds (fderiv ℝ D.normalized w u))
    {v : PhaseC1} (hv : ‖(burgersPathJet (weakBurgersSpeed (gasDimension n) m) v).1‖ < M)
    (e : PhaseC1 ≃L[ℝ] DecayingFunction)
    (he : HasFDerivAt (burgersReducedMap (weakBurgersSpeed (gasDimension n) m)
      (D.burgersRemainder (weakBurgersSpeed (gasDimension n) m))) e.toContinuousLinearMap v)
    (f : ScalarPath) (hf : PathZeroEnds f) :
    ∃ V : FluxPath, FluxZeroEnds V ∧ V.1 0 = 0 ∧
      sonicFullSolverL hm
        (fderiv ℝ (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m))
          (D.reconstructedFluxPath (burgersPathJet (weakBurgersSpeed (gasDimension n) m) v).1) V) =
            (transportPathL (-1) f, 0) := by
  let a := amplitude (gasDimension n) m
  let w := (burgersPathJet (weakBurgersSpeed (gasDimension n) m) v).1
  let g := (a ^ 2)⁻¹ • pathScaleL ℝ a⁻¹ f
  have hg : PathZeroEnds g := (hf.pathScale (inv_pos.mpr ha)).smul _
  let u := e.symm (pathToC0 g)
  have heu : scalarC0Embedding (e u) = g := by
    change (e (e.symm (pathToC0 g))).toBCF = g
    rw [e.apply_symm_apply, pathToC0_toBCF hg]
  let V := fderiv ℝ D.reconstructedFluxPath w u.value.toBCF
  have hV := D.reconstructed_derivative_zero_ends ha hD hv u.value.toBCF (phasePathL_zero_ends u).1
  refine ⟨V, hV, D.reconstructed_derivative_phase hv u, ?_⟩
  apply Prod.ext
  · change sonicCenterSolverL hm _ = _
    rw [D.reconstructed_burgers_center_derivative ha hends hD hv u, he.fderiv]
    change a ^ 2 • transportPathL (-1) (pathScaleL ℝ a (scalarC0Embedding (e u))) = _
    rw [heu]
    dsimp only [g]
    rw [map_smul, pathScaleL_mul, mul_inv_cancel₀ ha.ne', pathScaleL_one,
      map_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 ha.ne'), one_smul]
  · change sonicSlaveSolverL hm _ = 0
    exact D.reconstructed_slave_derivative_zero hv u.value.toBCF

end BGKSlaveMapData
end BGK

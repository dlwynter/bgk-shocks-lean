module

public import BGK.SonicReducedLinearization
public import BGK.NormalizedCapture

/-! # Elimination of the actual linearized BGK slave block -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set Metric
open scoped Topology BoundedContinuousFunction ZeroAtInfty
attribute [local irreducible] sonicSlaveSolverL fluxSonicPhysicalInverseL sonicFullSolverL

theorem sonicSlave_linearized_identity {n : ℕ} {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ) {W : FluxPath}
    (hW : sonicFluxPath n m + W ∈ FluxPathGaussianDomain n κ) (V : FluxPath) :
    sonicSlaveSolverL hm
      (fderiv ℝ (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)) (sonicFluxPath n m + W) V) =
      V.2 + sonicSlaveSolverL hm
        (fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)) W V) := by
  rw [(hasFDerivAt_fluxPathNonlinearRemainder hκ _ _ hW).fderiv,
    sub_apply, map_sub, sonicSlaveSolverL_derivative hκ hm hA]
  abel

namespace BGKSlaveMapData
variable {n : ℕ} {κ m M R : ℝ} {hκ : 0 < κ} {hm : 0 < m}

/-- The noncenter variation is exactly the derivative of the actual slave,
for every continuous direction satisfying the linearized slave equation. -/
theorem linearized_slave_eq_fderiv (D : BGKSlaveMapData n κ hκ m hm M R)
    {w : ScalarPath} (hw : ‖w‖ < M)
    (hsmall : ‖sonicSlaveSolverL (n := n) hm‖ *
      ‖fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m))
        (amplitude (gasDimension n) m • w, D.toFun w)‖ < 1)
    (v : ScalarPath) (Z : NoncenterPath)
    (hz : sonicSlaveSolverL hm
      (fderiv ℝ (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m))
        (sonicFluxPath n m + (amplitude (gasDimension n) m • w, D.toFun w))
        (amplitude (gasDimension n) m • v, Z)) = 0) :
    Z = fderiv ℝ D.toFun w v := by
  let a := amplitude (gasDimension n) m
  let N := fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)
  let S := sonicSlaveSolverL (n := n) hm
  let DN := fderiv ℝ N (a • w, D.toFun w)
  let d := fderiv ℝ D.toFun w v
  have heq : D.toFun =ᶠ[𝓝 w] fun u => -S (a ^ 2 • sonicForcingPath n m + N (a • u, D.toFun u)) := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hw)] with u hu
    exact (sonicSlave_equation_iff hκ hm D.base_mem _).mp (D.equation u hu.le)
  have hd := fderiv_slave_solution S N (a ^ 2 • sonicForcingPath n m) a
    ((D.smooth w hw).differentiableAt (by simp))
    ((contDiffAt_fluxPathNonlinearRemainder hκ _ _ _ (D.physical w hw.le)).differentiableAt (by simp)) heq
  have hd' : d = -S (DN (a • v, d)) :=
    congrArg (fun L : ScalarPath →L[ℝ] NoncenterPath => L v) hd
  have hz' : Z = -S (DN (a • v, Z)) := by
    have h := sonicSlave_linearized_identity hκ hm D.base_mem (D.physical w hw.le) (a • v, Z)
    rw [hz] at h
    exact add_eq_zero_iff_eq_neg.mp h.symm
  have he : Z - d = -S (DN (0, Z - d)) := by
    calc
      _ = -S (DN (a • v, Z)) - -S (DN (a • v, d)) := congrArg₂ (· - ·) hz' hd'
      _ = -S (DN ((a • v, Z) - (a • v, d))) := by rw [map_sub, map_sub]; abel
      _ = _ := by simp only [Prod.mk_sub_mk, sub_self]
  have hb : ‖Z - d‖ ≤ (‖S‖ * ‖DN‖) * ‖Z - d‖ := by
    calc
      _ = ‖-S (DN (0, Z - d))‖ := congrArg norm he
      _ = ‖S (DN (0, Z - d))‖ := norm_neg _
      _ ≤ ‖S‖ * (‖DN‖ * ‖(0, Z - d)‖) :=
        (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left (DN.le_opNorm _) (norm_nonneg S))
      _ = _ := by rw [show ‖((0 : ScalarPath), Z - d)‖ = ‖Z - d‖ by simp]; ring
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have hn := norm_nonneg (Z - d)
  change ‖S‖ * ‖DN‖ < 1 at hsmall
  nlinarith

/-- A kernel vector of the full moment equation lies on the graph of the
actual reconstruction derivative, with its center component determining it. -/
theorem reconstructed_kernel_graph (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : amplitude (gasDimension n) m ≠ 0) {w : ScalarPath} (hw : ‖w‖ < M)
    (hsmall : ‖sonicSlaveSolverL (n := n) hm‖ *
      ‖fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m))
        (amplitude (gasDimension n) m • pathScaleL ℝ (amplitude (gasDimension n) m) w,
          D.toFun (pathScaleL ℝ (amplitude (gasDimension n) m) w))‖ < 1)
    (V : FluxPath)
    (hz : longitudinalMomentPathL n
      (fderiv ℝ (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)) (D.reconstructedFluxPath w) V) = 0) :
    V = fderiv ℝ D.reconstructedFluxPath w (normalizedCaptureCenter (amplitude (gasDimension n) m) V.1) := by
  let a := amplitude (gasDimension n) m
  have hsw : ‖pathScaleL ℝ a w‖ < M := (norm_pathScaleL_le ℝ a w).trans_lt hw
  have hz' : sonicSlaveSolverL hm
      (fderiv ℝ (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)) (D.reconstructedFluxPath w) V) = 0 := by
    simp only [sonicSlaveSolverL, ContinuousLinearMap.comp_apply, hz, map_zero]
  have hslave := D.linearized_slave_eq_fderiv hsw hsmall (a⁻¹ • V.1) V.2 (by
    simpa only [a, reconstructedFluxPath, smul_smul, mul_inv_cancel₀ ha, one_smul] using hz')
  rw [(D.reconstructedFluxPath_hasFDerivAt hw).fderiv]
  apply Prod.ext
  · exact (normalizedCaptureCenter_reconstruct ha V.1).symm
  · change V.2 = fderiv ℝ D.toFun (pathScaleL ℝ a w) (pathScaleL ℝ a (normalizedCaptureCenter a V.1))
    rw [normalizedCaptureCenter_scale ha]
    exact hslave

end BGKSlaveMapData

/-- Rescaling a decaying phase-zero C¹ variation gives an element of the
original PhaseC1 space, with its value identified exactly. -/
theorem exists_phaseC1_of_scaled_variation {a : ℝ} (ha : 0 < a)
    (V V' : ScalarPath) (hV : PathZeroEnds V) (hV' : PathZeroEnds V')
    (hd : ∀ x, HasDerivAt V (V' x) x) (hp : V 0 = 0) :
    ∃ u : PhaseC1, u.value.toBCF = normalizedCaptureCenter a V := by
  let w := normalizedCaptureCenter a V
  let w' := (a⁻¹) ^ 2 • pathScaleL ℝ a⁻¹ V'
  have hw : PathZeroEnds w := (hV.pathScale (inv_pos.mpr ha)).smul _
  have hw' : PathZeroEnds w' := (hV'.pathScale (inv_pos.mpr ha)).smul _
  let v0 : DecayingFunction := ⟨w.toContinuousMap, pathZeroEnds_iff_cocompact.mp hw⟩
  let v1 : DecayingFunction := ⟨w'.toContinuousMap, pathZeroEnds_iff_cocompact.mp hw'⟩
  have hd' (x : ℝ) : HasDerivAt v0 (v1 x) x := hasDerivAt_amplitude_pathScale ℝ (a := a⁻¹) hd x
  refine ⟨⟨(v0, v1), hd', normalizedCaptureCenter_phase hp⟩, ?_⟩
  ext x
  rfl

end BGK

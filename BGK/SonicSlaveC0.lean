module

public import BGK.SonicSlaveEndpoints
public import BGK.FluxDerivativeEndpoints

/-! # The actual slave and its linearization preserve the endpoint space -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set Metric
open scoped Topology ContDiff BoundedContinuousFunction

attribute [local irreducible] sonicSlaveSolverL fluxSonicPhysicalInverseL

namespace BGKSlaveMapData

variable {n : ℕ} {κ m M R : ℝ} {hκ : 0 < κ} {hm : 0 < m}

theorem normalized_fderiv_zero_ends (D : BGKSlaveMapData n κ hκ m hm M R)
    {w : ScalarPath} (hw : ‖w‖ < M)
    (hsmall : ‖sonicSlaveSolverL (n := n) hm‖ *
      ‖fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m))
        (amplitude (gasDimension n) m • w, D.toFun w)‖ ≤ 1 / 2)
    (v : ScalarPath) (hv : PathZeroEnds v) : NoncenterZeroEnds (fderiv ℝ D.normalized w v) := by
  let a := amplitude (gasDimension n) m
  let S := sonicSlaveSolverL (n := n) hm
  let N := fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)
  let DN := fderiv ℝ N (a • w, D.toFun w)
  let b := a ^ 2 • sonicForcingPath n m
  let y := fderiv ℝ D.toFun w v
  let T := fun z : NoncenterPath => -S (DN (a • v, z))
  have heq : D.toFun =ᶠ[𝓝 w] fun u => -S (b + N (a • u, D.toFun u)) := by
    have hn : ball (0 : ScalarPath) M ∈ 𝓝 w := isOpen_ball.mem_nhds
      (by simpa only [mem_ball, dist_zero_right] using hw)
    filter_upwards [hn] with u hu
    have hu' : ‖u‖ ≤ M := (show ‖u‖ < M by simpa only [mem_ball, dist_zero_right] using hu).le
    exact (sonicSlave_equation_iff hκ hm D.base_mem _).mp (D.equation u hu')
  have hN := contDiffAt_fluxPathNonlinearRemainder hκ (shockCollisionFlux n m)
    (sonicFluxPath n m) _ (D.physical w hw.le)
  have he := fderiv_slave_solution S N b a ((D.smooth w hw).differentiableAt (by simp))
    (hN.differentiableAt (by simp)) heq
  have hfix : T y = y := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      smul_apply, ContinuousLinearMap.id_apply, neg_apply] using
      (congrArg (fun L : ScalarPath →L[ℝ] NoncenterPath => L v) he).symm
  have hlin (z : NoncenterPath) (_ : ‖z‖ ≤ 2 * ‖y‖) :
      DifferentiableAt ℝ (fun V : FluxPath => DN V) (a • v, z) ∧
        ‖S‖ * ‖fderiv ℝ (fun V : FluxPath => DN V) (a • v, z)‖ ≤ 1 / 2 := by
    refine ⟨DN.differentiableAt, ?_⟩
    rw [DN.hasFDerivAt.fderiv]
    exact hsmall
  have hy : NoncenterZeroEnds y := by
    refine closed_property_of_small_fixedPoint T (norm_nonneg y) le_rfl hfix
      ?_ isClosed_noncenterZeroEnds noncenterZeroEnds_zero ?_
    · intro u z hu hz
      simpa only [zero_add] using norm_slave_iteration_sub_le S (fun V => DN V) 0 (a • v) hlin hu hz
    · intro z _ hz
      have hn : ∀ i, PathZeroEnds (DN (a • v, z) i) :=
        fderiv_fluxPathNonlinearRemainder_zero_ends hκ (shockCollisionFlux n m)
          D.base_mem (D.physical w hw.le) (a • v, z) ⟨hv.smul a, hz⟩
      have hh := sonicSlaveSolverL_zero_ends hm (DN (a • v, z)) hn
      change NoncenterZeroEnds (-S (DN (a • v, z)))
      simpa only [zero_sub] using noncenterZeroEnds_zero.sub hh
  rw [D.normalized_fderiv]
  exact hy.smul _

end BGKSlaveMapData

/-- The actual uniform slave, including decay of the linearization in every
decaying direction. Together with the proved spatial chain rule this gives
vanishing spatial slopes whenever the input slope vanishes at both ends. -/
theorem exists_uniform_BGK_slave_C0 (n : ℕ) {M : ℝ} (hM : 0 < M) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ, ∃ δ R K₁ K₂ : ℝ,
      0 < δ ∧ 0 < R ∧ 0 < K₁ ∧ 0 < K₂ ∧
      ∀ m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ), ∃ hm : 0 < m,
        ∃ D : BGKSlaveMapData n κ hκ m hm M R,
          (∀ w : ScalarPath, ‖w‖ ≤ M → ‖D.normalized w‖ ≤ R) ∧
          (∀ w : ScalarPath, ‖w‖ < M → ContDiffAt ℝ ∞ D.normalized w ∧
            ‖fderiv ℝ D.normalized w‖ ≤ K₁ ∧
            ‖fderiv ℝ (fderiv ℝ D.normalized) w‖ ≤ K₂) ∧
          (∀ w : ScalarPath, ‖w‖ ≤ M → Tendsto w atBot (𝓝 1) → Tendsto w atTop (𝓝 (-1)) →
            NoncenterZeroEnds (D.normalized w)) ∧
          (∀ w : ScalarPath, ‖w‖ < M → ∀ v : ScalarPath, PathZeroEnds v →
            NoncenterZeroEnds (fderiv ℝ D.normalized w v)) := by
  obtain ⟨κ, hκ, δ, R, K₁, K₂, hδ, hR, hK₁, hK₂, hs⟩ := exists_uniform_BGK_slave_with_endpoints n hM
  refine ⟨κ, hκ, δ, R, K₁, K₂, hδ, hR, hK₁, hK₂, fun m hm => ?_⟩
  obtain ⟨hm', D, hbound, hder, hends, hsmall⟩ := hs m hm
  exact ⟨hm', D, hbound, hder, hends,
    fun w hw v hv => D.normalized_fderiv_zero_ends hw (hsmall w hw.le) v hv⟩

end BGK

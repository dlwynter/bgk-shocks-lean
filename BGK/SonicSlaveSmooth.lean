module

public import BGK.SonicSlaveEquation
public import BGK.SmoothSlaveBranch

/-! # Smooth local branches through the actual constructed BGK slaves -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology ContDiff BoundedContinuousFunction

attribute [local irreducible] sonicSlaveSolverL fluxSonicPhysicalInverseL

/-- The actual bounded BGK slave lies on a smooth local branch of solutions.
All branch equations and physical-chart conditions are proved for actual
paths; the noncenter derivative's invertibility follows from the proved
one-half bound, rather than being an additional hypothesis. -/
theorem exists_uniform_BGK_slave_smooth_branches (n : ℕ) {M : ℝ} (hM : 0 < M) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ, ∃ δ R : ℝ, 0 < δ ∧ 0 < R ∧
      ∀ m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ), ∃ hm : 0 < m,
        ∀ w : ScalarPath, ‖w‖ ≤ M → ∃ Z : NoncenterPath, ∃ σ : ScalarPath → NoncenterPath,
          ‖Z‖ ≤ R * amplitude (gasDimension n) m ^ 2 ∧
          sonicFluxPath n m + (amplitude (gasDimension n) m • w, Z) ∈ FluxPathGaussianDomain n κ ∧
          sonicSlaveSolverL (n := n) hm (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)
            (sonicFluxPath n m + (amplitude (gasDimension n) m • w, Z))) = 0 ∧
          σ w = Z ∧ ContDiffAt ℝ ∞ σ w ∧
          ∀ᶠ v in 𝓝 w,
            sonicFluxPath n m + (amplitude (gasDimension n) m • v, σ v) ∈ FluxPathGaussianDomain n κ ∧
            sonicSlaveSolverL (n := n) hm (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)
              (sonicFluxPath n m + (amplitude (gasDimension n) m • v, σ v))) = 0 := by
  obtain ⟨κ, hκ, δ, R, hδ, hR, hs⟩ := exists_uniform_BGK_slave_with_linearization n hM
  refine ⟨κ, hκ, δ, R, hδ, hR, fun m hm => ?_⟩
  obtain ⟨hm', hA, hsolve⟩ := hs m hm
  refine ⟨hm', fun w hw => ?_⟩
  obtain ⟨hpartial, Z, hZ, _⟩ := hsolve w hw
  let a := amplitude (gasDimension n) m
  let N := fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)
  let b := a ^ 2 • sonicForcingPath n m
  have hN : ContDiffAt ℝ ∞ N (a • w, Z) :=
    contDiffAt_fluxPathNonlinearRemainder hκ (shockCollisionFlux n m) (sonicFluxPath n m) _ hZ.2.1
  have hz : Z = -sonicSlaveSolverL (n := n) hm' (b + N (a • w, Z)) :=
    (sonicSlave_equation_iff hκ hm' hA _).mp hZ.2.2
  have hsmall : ‖sonicSlaveSolverL (n := n) hm'‖ * ‖fderiv ℝ N (a • w, Z)‖ < 1 :=
    (hpartial Z hZ.1).2.trans_lt (by norm_num)
  obtain ⟨τ, hτ, hcτ, heτ, _⟩ := exists_smooth_slave_branch (sonicSlaveSolverL (n := n) hm') b hN hz hsmall
  let σ := fun v : ScalarPath => τ (a • v)
  have hscale : Continuous (fun v : ScalarPath => a • v) := (a • ContinuousLinearMap.id ℝ ScalarPath).continuous
  have hcσ : ContDiffAt ℝ ∞ σ w := hcτ.comp w (a • ContinuousLinearMap.id ℝ ScalarPath).contDiff.contDiffAt
  have hσ : σ w = Z := hτ
  refine ⟨Z, σ, hZ.1, hZ.2.1, hZ.2.2, hσ, hcσ, ?_⟩
  have heσ : ∀ᶠ v in 𝓝 w, σ v = -sonicSlaveSolverL (n := n) hm' (b + N (a • v, σ v)) :=
    hscale.continuousAt.eventually heτ
  have hgraph : ContinuousAt (fun v : ScalarPath => sonicFluxPath n m + (a • v, σ v)) w :=
    continuousAt_const.add (hscale.continuousAt.prodMk hcσ.continuousAt)
  have hdom : ∀ᶠ v in 𝓝 w, sonicFluxPath n m + (a • v, σ v) ∈ FluxPathGaussianDomain n κ :=
    hgraph.eventually ((isOpen_fluxPathGaussianDomain n κ).mem_nhds (by dsimp only; rw [hσ]; exact hZ.2.1))
  filter_upwards [heσ, hdom] with v hv hd
  exact ⟨hd, (sonicSlave_equation_iff hκ hm' hA _).mpr hv⟩

end BGK

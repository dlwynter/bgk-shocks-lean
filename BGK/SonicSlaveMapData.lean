module

public import BGK.SonicSlaveMap

/-! # Packaging the checked actual BGK slave for further reduction -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Metric
open scoped Topology ContDiff BoundedContinuousFunction NNReal

structure BGKSlaveMapData (n : ℕ) (κ : ℝ) (hκ : 0 < κ) (m : ℝ) (hm : 0 < m) (M R : ℝ) where
  toFun : ScalarPath → NoncenterPath
  base_mem : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ
  lipschitz : LipschitzOnWith 1 toFun (closedBall 0 M)
  smooth : ∀ w, ‖w‖ < M → ContDiffAt ℝ ∞ toFun w
  norm_bound : ∀ w, ‖w‖ ≤ M → ‖toFun w‖ ≤ R * amplitude (gasDimension n) m ^ 2
  physical : ∀ w, ‖w‖ ≤ M →
    sonicFluxPath n m + (amplitude (gasDimension n) m • w, toFun w) ∈ FluxPathGaussianDomain n κ
  equation : ∀ w, ‖w‖ ≤ M → sonicSlaveSolverL (n := n) hm
    (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)
      (sonicFluxPath n m + (amplitude (gasDimension n) m • w, toFun w))) = 0
  unique : ∀ w, ‖w‖ ≤ M → ∀ Z : NoncenterPath, ‖Z‖ ≤ R * amplitude (gasDimension n) m ^ 2 →
    sonicSlaveSolverL (n := n) hm (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)
      (sonicFluxPath n m + (amplitude (gasDimension n) m • w, Z))) = 0 → Z = toFun w

/-- This package is inhabited by the already checked nonlinear construction. -/
theorem exists_uniform_BGK_slaveMap_data (n : ℕ) {M : ℝ} (hM : 0 < M) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ, ∃ δ R : ℝ, 0 < δ ∧ 0 < R ∧
      ∀ m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ), ∃ hm : 0 < m,
        Nonempty (BGKSlaveMapData n κ hκ m hm M R) := by
  obtain ⟨κ, hκ, δ, R, hδ, hR, hs⟩ := exists_uniform_BGK_slave_map n hM
  refine ⟨κ, hκ, δ, R, hδ, hR, fun m hm => ?_⟩
  obtain ⟨hm', hA, σ, hL, hSmooth, hσ⟩ := hs m hm
  exact ⟨hm', ⟨{
    toFun := σ
    base_mem := hA
    lipschitz := hL
    smooth := hSmooth
    norm_bound := fun w hw => (hσ w hw).1
    physical := fun w hw => (hσ w hw).2.1
    equation := fun w hw => (hσ w hw).2.2.1
    unique := fun w hw => (hσ w hw).2.2.2 }⟩⟩

end BGK

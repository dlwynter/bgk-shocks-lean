module

public import BGK.SonicLinearSlave

/-! # Surjectivity of the actual small noncenter block on continuous C₀ paths -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology BoundedContinuousFunction NNReal
attribute [local irreducible] sonicSlaveSolverL fluxSonicPhysicalInverseL sonicFullSolverL

theorem exists_one_add_solution_closed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : E →L[ℝ] E) (hL : ‖L‖ < 1) (P : Set E) (hclosed : IsClosed P)
    (hzero : (0 : E) ∈ P) (b : E) (hpres : ∀ z ∈ P, b - L z ∈ P) :
    ∃ z ∈ P, z + L z = b := by
  let T := fun z => b - L z
  have hc : ContractingWith ‖L‖₊ T := by
    refine ⟨hL, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    change ‖(b - L u) - (b - L v)‖ ≤ ‖L‖ * ‖u - v‖
    have he : (b - L u) - (b - L v) = -(L (u-v)) := by rw [map_sub]; abel
    rw [he, norm_neg]
    exact L.le_opNorm _
  obtain ⟨z, hz, hlim, _⟩ := hc.exists_fixedPoint 0 (edist_ne_top _ _)
  refine ⟨z, ?_, ?_⟩
  · apply hclosed.mem_of_tendsto hlim
    apply Eventually.of_forall
    intro k
    induction k with
    | zero => exact hzero
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hpres _ ih
  · exact eq_sub_iff_add_eq.mp hz.eq.symm

theorem exists_linearized_slave_forcing {n : ℕ} {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ) {W : FluxPath}
    (hW : sonicFluxPath n m + W ∈ FluxPathGaussianDomain n κ)
    (hsmall : ‖sonicSlaveSolverL (n := n) hm‖ *
      ‖fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)) W‖ < 1)
    (b : NoncenterPath) (hb : NoncenterZeroEnds b) :
    ∃ Z : NoncenterPath, NoncenterZeroEnds Z ∧
      sonicSlaveSolverL hm
        (fderiv ℝ (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m))
          (sonicFluxPath n m + W) (0, Z)) = b := by
  let S := sonicSlaveSolverL (n := n) hm
  let DN := fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)) W
  let L : NoncenterPath →L[ℝ] NoncenterPath :=
    S.comp (DN.comp (ContinuousLinearMap.inr ℝ ScalarPath NoncenterPath))
  have hbound : ‖L‖ ≤ ‖S‖ * ‖DN‖ := by
    apply L.opNorm_le_bound (mul_nonneg S.opNorm_nonneg DN.opNorm_nonneg)
    intro Z
    change ‖S (DN (0, Z))‖ ≤ (‖S‖ * ‖DN‖) * ‖Z‖
    calc
      _ ≤ ‖S‖ * (‖DN‖ * ‖((0 : ScalarPath), Z)‖) :=
        (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left (DN.le_opNorm _) S.opNorm_nonneg)
      _ = _ := by rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg Z), mul_assoc]
  obtain ⟨Z, hZ, he⟩ := exists_one_add_solution_closed L (hbound.trans_lt hsmall)
    {Z | NoncenterZeroEnds Z} isClosed_noncenterZeroEnds noncenterZeroEnds_zero b (fun Z hZ => by
      exact hb.sub (sonicSlaveSolverL_zero_ends hm _
        (fderiv_fluxPathNonlinearRemainder_zero_ends hκ _ hA hW _ ⟨pathZeroEnds_zero, hZ⟩)))
  refine ⟨Z, hZ, ?_⟩
  rw [sonicSlave_linearized_identity hκ hm hA hW]
  exact he

end BGK

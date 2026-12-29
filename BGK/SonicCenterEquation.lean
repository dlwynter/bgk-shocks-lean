module

public import BGK.SonicUniformReduction

/-! # Exact scalar center equation for the actual physical BGK factorization -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology BoundedContinuousFunction

attribute [local irreducible] sonicSlaveSolverL fluxSonicPhysicalInverseL

def sonicFullSolverL {n : ℕ} {m : ℝ} (hm : 0 < m) : CollisionMomentPaths n →L[ℝ] FluxPath :=
  (fluxSonicPhysicalInverseL (n := n) hm).comp (longitudinalMomentPathL n)

def sonicCenterSolverL {n : ℕ} {m : ℝ} (hm : 0 < m) : CollisionMomentPaths n →L[ℝ] ScalarPath :=
  (ContinuousLinearMap.fst ℝ ScalarPath NoncenterPath).comp (sonicFullSolverL (n := n) hm)

theorem sonicFullSolverL_derivative {n : ℕ} {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ) (J : CollisionIndex n → ℝ) (W : FluxPath) :
    sonicFullSolverL (n := n) hm (fderiv ℝ (fullFluxPathMomentOperator κ hκ J) (sonicFluxPath n m) W) =
      fluxCenterResolventL W := by
  have he := congrArg (fun L : FluxPath →L[ℝ] FluxPath => L W)
    (fderiv_longitudinalFlux_sonic_factorization hκ hm J hA)
  simp only [ContinuousLinearMap.comp_apply] at he
  change fluxSonicPhysicalInverseL (n := n) hm
    (longitudinalMomentPathL n (fderiv ℝ (fullFluxPathMomentOperator κ hκ J) (sonicFluxPath n m) W)) = _
  rw [he, ← fluxSonicPhysicalL_eq_realConvolution hκ hm hA]
  exact fluxSonicPhysical_left_inverse hκ hm hA _

theorem sonicFullSolverL_eq_zero_iff {n : ℕ} {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ) (V : CollisionMomentPaths n) :
    sonicFullSolverL (n := n) hm V = 0 ↔ longitudinalMomentPathL n V = 0 := by
  constructor
  · intro h
    have hh := congrArg (fluxSonicPhysicalL (n := n) κ hκ m) h
    change fluxSonicPhysicalL (n := n) κ hκ m (fluxSonicPhysicalInverseL (n := n) hm (longitudinalMomentPathL n V)) = _ at hh
    rw [fluxSonicPhysical_right_inverse hκ hm hA, map_zero] at hh
    exact hh
  · intro h
    change fluxSonicPhysicalInverseL (n := n) hm (longitudinalMomentPathL n V) = 0
    rw [h, map_zero]

theorem sonicCenterSolverL_equation {n : ℕ} {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ) (W : FluxPath) :
    sonicCenterSolverL (n := n) hm (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m) (sonicFluxPath n m + W)) =
      transportPathL (-1) W.1 - W.1 + sonicCenterSolverL (n := n) hm
        (amplitude (gasDimension n) m ^ 2 • sonicForcingPath n m +
          fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m) W) := by
  let A := sonicFluxPath n m
  let J := shockCollisionFlux n m
  have he : fullFluxPathMomentOperator κ hκ J (A + W) =
      fderiv ℝ (fullFluxPathMomentOperator κ hκ J) A W +
        (amplitude (gasDimension n) m ^ 2 • sonicForcingPath n m + fluxPathNonlinearRemainder κ hκ J A W) := by
    have hf : fullFluxPathMomentOperator κ hκ J A = amplitude (gasDimension n) m ^ 2 • sonicForcingPath n m := by
      rw [fullFluxPathMomentOperator_sonic hκ hm.ne' hA]
      unfold sonicForcingPath
      rw [smul_smul, mul_comm]
    rw [fluxPathNonlinearRemainder, hf]
    abel
  rw [he, map_add]
  have hd := congrArg Prod.fst (sonicFullSolverL_derivative hκ hm hA J W)
  exact congrArg (fun z : ScalarPath => z + sonicCenterSolverL (n := n) hm
    (amplitude (gasDimension n) m ^ 2 • sonicForcingPath n m + fluxPathNonlinearRemainder κ hκ J A W)) hd

/-- Once the proved slave equation holds, the three actual longitudinal
BGK equations are equivalent to this single scalar resolvent equation. -/
theorem sonic_longitudinal_equation_iff_center {n : ℕ} {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ) (W : FluxPath)
    (hslave : sonicSlaveSolverL (n := n) hm
      (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m) (sonicFluxPath n m + W)) = 0) :
    longitudinalMomentPathL n (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m) (sonicFluxPath n m + W)) = 0 ↔
      transportPathL (-1) W.1 - W.1 + sonicCenterSolverL (n := n) hm
        (amplitude (gasDimension n) m ^ 2 • sonicForcingPath n m +
          fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m) W) = 0 := by
  rw [← sonicFullSolverL_eq_zero_iff hκ hm hA, ← sonicCenterSolverL_equation hκ hm hA]
  change sonicFullSolverL (n := n) hm _ = 0 ↔ (sonicFullSolverL (n := n) hm _).1 = 0
  have hz : (sonicFullSolverL (n := n) hm
      (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m) (sonicFluxPath n m + W))).2 = 0 := by
    simpa only [sonicSlaveSolverL, sonicFullSolverL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd'] using hslave
  constructor
  · intro h; exact congrArg Prod.fst h
  · intro h; exact Prod.ext h hz

/-- Inverting 1-∂ on bounded C1 paths is reversible: the only bounded
homogeneous solution is zero. Hence this is a true equation equivalence. -/
theorem center_resolvent_equation_iff_differential (α α' G G' : ScalarPath)
    (hα : ∀ x, HasDerivAt α (α' x) x) (hG : ∀ x, HasDerivAt G (G' x) x) :
    transportPathL (-1) α - α + G = 0 ↔ ∀ x, α' x + G x - G' x = 0 := by
  let R := transportPathL (-1) α - α + G
  have hT (x : ℝ) : HasDerivAt (transportPathL (-1) α)
      (transportPathL (-1) α x - α x) x := by
    change HasDerivAt (transportAverage (-1) α) (transportAverage (-1) α x - α x) x
    simpa only [div_neg, div_one, neg_sub] using
      hasDerivAt_transportAverage (v := -1) (by norm_num) α.continuous
        (fun y => α.norm_coe_le_norm y) x
  have hR (x : ℝ) : HasDerivAt R
      ((transportPathL (-1) α x - α x) - α' x + G' x) x := by
    simpa only [R, FunLike.coe_add, FunLike.coe_sub, Pi.add_def, Pi.sub_def] using
      ((hT x).sub (hα x)).add (hG x)
  constructor
  · intro h x
    have he : R = 0 := h
    have hh := (hR x).unique (by simpa only [he, FunLike.coe_zero, Pi.zero_def] using hasDerivAt_const x (0 : ℝ))
    have hx := congrArg (fun f : ScalarPath => f x) h
    change transportPathL (-1) α x - α x + G x = 0 at hx
    linarith
  · intro h
    have hd (x : ℝ) : HasDerivAt R (R x) x := by
      convert hR x using 1
      change transportPathL (-1) α x - α x + G x = _
      linarith [h x]
    have hz := bounded_deriv_eq_self_zero hd (fun x => R.norm_coe_le_norm x)
    apply BoundedContinuousFunction.ext
    intro x
    exact congrFun hz x

end BGK

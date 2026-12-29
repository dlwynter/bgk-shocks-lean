module

public import BGK.SonicRegularReducedShock
public import BGK.SonicLinearRegularity

/-! # Exact physical-space factorization of the reconstructed scalar residual -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology BoundedContinuousFunction ZeroAtInfty
attribute [local irreducible] sonicSlowCenterSolverL sonicCenterSolverL fluxSonicPhysicalInverseL

/-- The resolvent inverts 1-∂ on bounded C¹ paths. -/
theorem transportPathL_minus_derivative (f f' : ScalarPath)
    (hd : ∀ x, HasDerivAt f (f' x) x) : transportPathL (-1) (f - f') = f := by
  have h := transportAverage_unique (v := -1) (by norm_num)
    (f - f').continuous (fun x => (f - f').norm_coe_le_norm x)
    (fun x => f.norm_coe_le_norm x) (fun x => by
      convert hd x using 1
      change (f x - f' x - f x) / (-1) = f' x
      ring)
  ext x
  exact (congrFun h x).symm

theorem center_resolvent_identity (α α' G G' : ScalarPath)
    (hα : ∀ x, HasDerivAt α (α' x) x) (hG : ∀ x, HasDerivAt G (G' x) x) :
    transportPathL (-1) α - α + G = transportPathL (-1) (α' + G - G') := by
  have h1 := transportPathL_minus_derivative α α' hα
  have h2 := transportPathL_minus_derivative G G' hG
  rw [map_sub] at h1 h2
  have h1' := sub_eq_iff_eq_add.mp h1
  calc
    _ = transportPathL (-1) α' + G := by rw [h1']; abel
    _ = transportPathL (-1) α' + (transportPathL (-1) G - transportPathL (-1) G') :=
      congrArg (fun q => transportPathL (-1) α' + q) h2.symm
    _ = _ := by rw [map_sub, map_add]; abel

theorem transportPathL_minus_one_injective : Function.Injective (transportPathL (-1)) := by
  intro f g he
  apply BoundedContinuousFunction.ext
  intro x
  have hd := (hasDerivAt_transportPath_minus_one f x).unique
    (he ▸ hasDerivAt_transportPath_minus_one g x)
  change transportPathL (-1) f x - f x = transportPathL (-1) f x - g x at hd
  linarith

namespace BGKSlaveMapData
variable {n : ℕ} {κ m M R : ℝ} {hκ : 0 < κ} {hm : 0 < m}

/-- The exact center residual is a resolvent of the reduced differential
residual, on actual bounded paths. No zero equation is assumed. -/
theorem reconstructed_center_resolvent_identity (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : amplitude (gasDimension n) m ≠ 0) {w : ScalarPath} (hw : ‖w‖ < M)
    (w' : ScalarPath) (hd : ∀ x, HasDerivAt w (w' x) x) (hu : UniformContinuous w') :
    sonicCenterSolverL hm (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)
      (D.reconstructedFluxPath w)) =
      amplitude (gasDimension n) m ^ 2 • transportPathL (-1)
        (pathScaleL ℝ (amplitude (gasDimension n) m)
          (w' + sonicSlowCenterSolverL hm (amplitude (gasDimension n) m)
            (sonicForcingPath n m + D.reducedNonlinearity w) -
            amplitude (gasDimension n) m • sonicSlowCenterSolverL hm (amplitude (gasDimension n) m)
              (fderiv ℝ D.reducedNonlinearity w w'))) := by
  let a := amplitude (gasDimension n) m
  let u := pathScaleL ℝ a w
  let B := sonicSlowCenterSolverL (n := n) hm a
  let q := B (sonicForcingPath n m + D.reducedNonlinearity w)
  let q' := B (fderiv ℝ D.reducedNonlinearity w w')
  have huM : ‖u‖ ≤ M := ((norm_pathScaleL_le ℝ a w).trans_lt hw).le
  have hforce (s : ℝ) : collisionTranslateL n s (sonicForcingPath n m) = sonicForcingPath n m := by
    funext i; ext x; rfl
  have hv : HasDerivAt (fun s => collisionTranslateL n s
      (sonicForcingPath n m + D.reducedNonlinearity w))
        (fderiv ℝ D.reducedNonlinearity w w') 0 := by
    simpa only [map_add, hforce] using
      (D.reducedNonlinearity_hasDerivAt_orbit ha hw w' hd hu).const_add (sonicForcingPath n m)
  have hq (x : ℝ) : HasDerivAt q (q' x) x := sonicSlowCenterSolverL_hasDerivAt hm ha hv x
  have hG (x : ℝ) : HasDerivAt (a ^ 2 • pathScaleL ℝ a q) ((a ^ 3 • pathScaleL ℝ a q') x) x := by
    convert (hasDerivAt_pathScaleL ℝ (a := a) hq x).const_smul (a ^ 2) using 1
    change a ^ 3 * q' (a * x) = a ^ 2 * (a * q' (a * x))
    ring
  change sonicCenterSolverL hm (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)
    (sonicFluxPath n m + (a • u, D.toFun u))) = _
  rw [sonicCenterSolverL_equation hκ hm D.base_mem]
  change transportPathL (-1) (a • u) - a • u + sonicCenterSolverL hm
    (a ^ 2 • sonicForcingPath n m + D.totalNonlinearity u) = _
  rw [D.centerForcing_reconstruct ha,
    center_resolvent_identity (a • u) (a ^ 2 • pathScaleL ℝ a w')
      (a ^ 2 • pathScaleL ℝ a q) (a ^ 3 • pathScaleL ℝ a q')
      (hasDerivAt_amplitude_pathScale ℝ hd) hG]
  calc
    _ = transportPathL (-1) (a ^ 2 • pathScaleL ℝ a (w' + q - a • q')) := by
      congr 1
      ext x
      change a ^ 2 * w' (a * x) + a ^ 2 * q (a * x) - a ^ 3 * q' (a * x) =
        a ^ 2 * (w' (a * x) + q (a * x) - a * q' (a * x))
      ring
    _ = _ := (transportPathL (-1)).map_smul _ _

/-- The Burgers reduced map is the differential residual of its actual
reconstructed jet, with the base Burgers profile cancelling exactly. -/
theorem burgersReducedMap_jet_identity (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : 0 < amplitude (gasDimension n) m) {c : ℝ} (hc : 0 < c)
    (hends : ∀ w : ScalarPath, ‖w‖ ≤ M → Tendsto w atBot (𝓝 1) → Tendsto w atTop (𝓝 (-1)) →
      NoncenterZeroEnds (D.normalized w))
    (hD : ∀ w : ScalarPath, ‖w‖ < M → ∀ u : ScalarPath, PathZeroEnds u →
      NoncenterZeroEnds (fderiv ℝ D.normalized w u))
    {v : PhaseC1} (hv : ‖(burgersPathJet c v).1‖ < M) (x : ℝ) :
    burgersReducedMap c (D.burgersRemainder c) v x =
      (burgersPathJet c v).2 x + c * (1 - ((burgersPathJet c v).1 x) ^ 2) +
        D.scalarRemainder (burgersPathJet c v) x := by
  have he := congrArg (fun f : ScalarPath => f x) (D.burgersRemainder_toBCF ha hc hends hD hv)
  change D.burgersRemainder c v x = D.scalarRemainder (burgersPathJet c v) x at he
  change v.slope x + 2 * c * (Real.tanh (c * x) * v.value x) - c * (v.value x * v.value x) +
    D.burgersRemainder c v x =
    -c * (1 - (-Real.tanh (c * x)) * (-Real.tanh (c * x))) + v.slope x +
      c * (1 - (-Real.tanh (c * x) + v.value x) ^ 2) + _
  rw [he]
  ring

/-- Nonlinear operator factorization for the actual phase-fixed weak
reconstruction, valid throughout its open correction domain. -/
theorem reconstructed_burgers_center_identity (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : 0 < amplitude (gasDimension n) m)
    (hends : ∀ w : ScalarPath, ‖w‖ ≤ M → Tendsto w atBot (𝓝 1) → Tendsto w atTop (𝓝 (-1)) →
      NoncenterZeroEnds (D.normalized w))
    (hD : ∀ w : ScalarPath, ‖w‖ < M → ∀ u : ScalarPath, PathZeroEnds u →
      NoncenterZeroEnds (fderiv ℝ D.normalized w u))
    {v : PhaseC1} (hv : ‖(burgersPathJet (weakBurgersSpeed (gasDimension n) m) v).1‖ < M) :
    sonicCenterSolverL hm (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)
      (D.reconstructedFluxPath (burgersPathJet (weakBurgersSpeed (gasDimension n) m) v).1)) =
      amplitude (gasDimension n) m ^ 2 • transportPathL (-1)
        (pathScaleL ℝ (amplitude (gasDimension n) m)
          (scalarC0Embedding (burgersReducedMap (weakBurgersSpeed (gasDimension n) m)
            (D.burgersRemainder (weakBurgersSpeed (gasDimension n) m)) v))) := by
  let c := weakBurgersSpeed (gasDimension n) m
  have hc : 0 < c := weakBurgersSpeed_pos (gasDimension_ge_one n) hm
  rw [D.reconstructed_center_resolvent_identity ha.ne' hv _
    (burgersPathJet_hasDerivAt c v) (burgersPathJet_slope_zero_ends hc v).uniformContinuous]
  congr 3
  ext x
  have h := D.scalarRemainder_equation_identity (burgersPathJet c v).1 (burgersPathJet c v).2 x
  change _ = burgersReducedMap c (D.burgersRemainder c) v x
  exact h.trans (D.burgersReducedMap_jet_identity ha hc hends hD hv x).symm

/-- The full physical reconstruction derivative, including the slave
variation and the slow spatial dilation. -/
theorem reconstructedFluxPath_hasFDerivAt (D : BGKSlaveMapData n κ hκ m hm M R)
    {w : ScalarPath} (hw : ‖w‖ < M) :
    HasFDerivAt D.reconstructedFluxPath
      ((amplitude (gasDimension n) m • pathScaleL ℝ (amplitude (gasDimension n) m)).prod
        ((fderiv ℝ D.toFun (pathScaleL ℝ (amplitude (gasDimension n) m) w)).comp
          (pathScaleL ℝ (amplitude (gasDimension n) m)))) w := by
  have hsw : ‖pathScaleL ℝ (amplitude (gasDimension n) m) w‖ < M :=
    (norm_pathScaleL_le ℝ _ w).trans_lt hw
  exact (((pathScaleL ℝ (amplitude (gasDimension n) m)).hasFDerivAt.const_smul
    (amplitude (gasDimension n) m)).prodMk
      (((D.smooth _ hsw).differentiableAt (by simp)).hasFDerivAt.comp w
        (pathScaleL ℝ (amplitude (gasDimension n) m)).hasFDerivAt)).const_add (sonicFluxPath n m)

/-- Differentiating the actual physical-space identity gives the precise
operator transfer needed for the scalar kernel calculation. -/
theorem reconstructed_burgers_center_derivative (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : 0 < amplitude (gasDimension n) m)
    (hends : ∀ w : ScalarPath, ‖w‖ ≤ M → Tendsto w atBot (𝓝 1) → Tendsto w atTop (𝓝 (-1)) →
      NoncenterZeroEnds (D.normalized w))
    (hD : ∀ w : ScalarPath, ‖w‖ < M → ∀ u : ScalarPath, PathZeroEnds u →
      NoncenterZeroEnds (fderiv ℝ D.normalized w u))
    {v : PhaseC1} (hv : ‖(burgersPathJet (weakBurgersSpeed (gasDimension n) m) v).1‖ < M)
    (u : PhaseC1) :
    sonicCenterSolverL hm
      (fderiv ℝ (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m))
        (D.reconstructedFluxPath (burgersPathJet (weakBurgersSpeed (gasDimension n) m) v).1)
        (fderiv ℝ D.reconstructedFluxPath (burgersPathJet (weakBurgersSpeed (gasDimension n) m) v).1
          u.value.toBCF)) =
      amplitude (gasDimension n) m ^ 2 • transportPathL (-1)
        (pathScaleL ℝ (amplitude (gasDimension n) m)
          (scalarC0Embedding (fderiv ℝ (burgersReducedMap (weakBurgersSpeed (gasDimension n) m)
            (D.burgersRemainder (weakBurgersSpeed (gasDimension n) m))) v u))) := by
  let c := weakBurgersSpeed (gasDimension n) m
  let a := amplitude (gasDimension n) m
  let w := (burgersPathJet c v).1
  let F := fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)
  let Q : DecayingFunction →L[ℝ] ScalarPath :=
    a ^ 2 • (transportPathL (-1)).comp ((pathScaleL ℝ a).comp scalarC0Embedding.toContinuousLinearMap)
  have hc : 0 < c := weakBurgersSpeed_pos (gasDimension_ge_one n) hm
  have hr := D.burgersRemainder_differentiableAt ha hc hends hD hv
  have hred := (hasFDerivAt_burgersReducedMap (c := c) hr.hasFDerivAt).differentiableAt
  have hright := Q.hasFDerivAt.comp v hred.hasFDerivAt
  have hrec := (D.reconstructedFluxPath_hasFDerivAt hv).differentiableAt.hasFDerivAt
  have hleft := (sonicCenterSolverL (n := n) hm).hasFDerivAt.comp v
    (((contDiffAt_fullFluxPathMomentOperator hκ (shockCollisionFlux n m) (D.reconstructedFluxPath_physical hv.le)).differentiableAt
      (by simp)).hasFDerivAt.comp v (hrec.comp v (burgersPathJet_hasFDerivAt c v).fst))
  have he : (fun u : PhaseC1 => sonicCenterSolverL hm (F (D.reconstructedFluxPath (burgersPathJet c u).1))) =ᶠ[𝓝 v]
      (fun u => Q (burgersReducedMap c (D.burgersRemainder c) u)) := by
    have hmem := ((burgersPathJet_hasFDerivAt c v).continuousAt.fst.norm).eventually (gt_mem_nhds hv)
    filter_upwards [hmem] with u hu
    exact D.reconstructed_burgers_center_identity ha hends hD hu
  have heq := hleft.unique (hright.congr_of_eventuallyEq he)
  exact congrArg (fun L : PhaseC1 →L[ℝ] ScalarPath => L u) heq

end BGKSlaveMapData
end BGK

module

public import BGK.SonicUniformScalarRemainder

/-! # Endpoint preservation through scaling, the actual inverse and total variation -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology BoundedContinuousFunction

attribute [local irreducible] sonicSlowCenterSolverL sonicCenterSolverL fluxSonicPhysicalInverseL

theorem pathScaleL_tendsto_atBot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ →ᵇ E} {a : ℝ} (ha : 0 < a) {b : E} (hf : Tendsto f atBot (𝓝 b)) :
    Tendsto (pathScaleL E a f) atBot (𝓝 b) :=
  hf.comp ((tendsto_const_mul_atBot_of_pos ha).mpr tendsto_id)

theorem pathScaleL_tendsto_atTop {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ →ᵇ E} {a : ℝ} (ha : 0 < a) {b : E} (hf : Tendsto f atTop (𝓝 b)) :
    Tendsto (pathScaleL E a f) atTop (𝓝 b) :=
  hf.comp ((tendsto_const_mul_atTop_of_pos ha).mpr tendsto_id)

theorem PathZeroEnds.pathScale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ →ᵇ E} (hf : PathZeroEnds f) {a : ℝ} (ha : 0 < a) : PathZeroEnds (pathScaleL E a f) :=
  ⟨pathScaleL_tendsto_atBot ha hf.1, pathScaleL_tendsto_atTop ha hf.2⟩

theorem pathZeroEnds_of_smul_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ →ᵇ E} {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0)
    (h : PathZeroEnds (b • pathScaleL E a f)) : PathZeroEnds f := by
  have hh := (h.pathScale (inv_pos.mpr ha)).smul b⁻¹
  have he : b⁻¹ • pathScaleL E a⁻¹ (b • pathScaleL E a f) = f := by
    rw [map_smul, smul_smul, inv_mul_cancel₀ hb, one_smul,
      pathScaleL_mul, inv_mul_cancel₀ ha.ne', pathScaleL_one]
  rwa [he] at hh

theorem transportPathL_sub_zero_ends (v : ℝ) (f : ScalarPath) {l r : ℝ}
    (hl : Tendsto f atBot (𝓝 l)) (hr : Tendsto f atTop (𝓝 r)) :
    PathZeroEnds (transportPathL v f - f) := by
  constructor
  · simpa only [FunLike.coe_sub, Pi.sub_def, sub_self, transportPathL_apply] using
      (tendsto_transportAverage_atBot v f.continuous (fun x => f.norm_coe_le_norm x) hl).sub hl
  · simpa only [FunLike.coe_sub, Pi.sub_def, sub_self, transportPathL_apply] using
      (tendsto_transportAverage_atTop v f.continuous (fun x => f.norm_coe_le_norm x) hr).sub hr

theorem sonicCenterSolverL_zero_ends {n : ℕ} {m : ℝ} (hm : 0 < m) (V : CollisionMomentPaths n)
    (hV : ∀ i, PathZeroEnds (V i)) : PathZeroEnds (sonicCenterSolverL (n := n) hm V) := by
  unfold sonicCenterSolverL sonicFullSolverL
  have hl : Tendsto (fun x => fluxEvaluationL x (longitudinalMomentPathL n V)) atBot (𝓝 0) :=
    (hV none).1.prodMk_nhds ((hV (some (some 0))).1.prodMk_nhds (hV (some none)).1)
  have hr : Tendsto (fun x => fluxEvaluationL x (longitudinalMomentPathL n V)) atTop (𝓝 0) :=
    (hV none).2.prodMk_nhds ((hV (some (some 0))).2.prodMk_nhds (hV (some none)).2)
  exact ⟨(fluxSonicPhysicalInverseL_zero_limit hm _
    (fun t => by simpa only [sub_eq_add_neg, id_eq] using tendsto_atBot_add_const_right atBot (-t) tendsto_id) hl).fst_nhds,
    (fluxSonicPhysicalInverseL_zero_limit hm _
    (fun t => by simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-t) tendsto_id) hr).fst_nhds⟩

theorem sonicSlowCenterSolverL_zero_ends {n : ℕ} {m a : ℝ} (hm : 0 < m) (ha : 0 < a)
    (V : CollisionMomentPaths n) (hV : ∀ i, PathZeroEnds (V i)) :
    PathZeroEnds (sonicSlowCenterSolverL (n := n) hm a V) := by
  unfold sonicSlowCenterSolverL
  exact (sonicCenterSolverL_zero_ends hm (collisionScaleL n a V)
    (fun i => (hV i).pathScale ha)).pathScale (inv_pos.mpr ha)

namespace BGKSlaveMapData
variable {n : ℕ} {κ m M R : ℝ} {hκ : 0 < κ} {hm : 0 < m}

theorem fderiv_totalNonlinearity_zero_ends (D : BGKSlaveMapData n κ hκ m hm M R)
    {w : ScalarPath} (hw : ‖w‖ < M) (v : ScalarPath) (hv : PathZeroEnds v)
    (hDv : NoncenterZeroEnds (fderiv ℝ D.normalized w v)) (i : CollisionIndex n) :
    PathZeroEnds (fderiv ℝ D.totalNonlinearity w v i) := by
  have hσ : NoncenterZeroEnds (fderiv ℝ D.toFun w v) := by
    rw [D.fderiv_toFun_normalized hw]
    exact hDv.smul _
  have hW : FluxZeroEnds (amplitude (gasDimension n) m • v, fderiv ℝ D.toFun w v) := ⟨hv.smul _, hσ⟩
  change PathZeroEnds (fderiv ℝ (fun u => fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m)
    (sonicFluxPath n m) (amplitude (gasDimension n) m • u, D.toFun u)) w v i)
  rw [fderiv_with_slave ((D.smooth w hw).differentiableAt (by simp))
    ((contDiffAt_fluxPathNonlinearRemainder hκ _ _ _ (D.physical w hw.le)).differentiableAt (by simp))]
  exact fderiv_fluxPathNonlinearRemainder_zero_ends hκ _ D.base_mem (D.physical w hw.le) _ hW i

theorem fderiv_reducedNonlinearity_apply (D : BGKSlaveMapData n κ hκ m hm M R)
    {w : ScalarPath} (hw : ‖w‖ < M) (v : ScalarPath) :
    fderiv ℝ D.reducedNonlinearity w v =
      (amplitude (gasDimension n) m ^ 2)⁻¹ • collisionScaleL n (amplitude (gasDimension n) m)⁻¹
        (fderiv ℝ D.totalNonlinearity (pathScaleL ℝ (amplitude (gasDimension n) m) w)
          (pathScaleL ℝ (amplitude (gasDimension n) m) v)) := by
  let a := amplitude (gasDimension n) m
  let T := pathScaleL ℝ a
  let U := (a ^ 2)⁻¹ • collisionScaleL n a⁻¹
  have hsw : ‖T w‖ < M := (norm_pathScaleL_le ℝ a w).trans_lt hw
  have hh : HasFDerivAt D.reducedNonlinearity
      (U.comp ((fderiv ℝ D.totalNonlinearity (T w)).comp T)) w :=
    U.hasFDerivAt.comp w (((D.totalNonlinearity_smooth hsw).differentiableAt (by simp)).hasFDerivAt.comp w T.hasFDerivAt)
  rw [hh.fderiv]
  rfl

theorem fderiv_reducedNonlinearity_zero_ends (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : 0 < amplitude (gasDimension n) m)
    (hD : ∀ w : ScalarPath, ‖w‖ < M → ∀ v : ScalarPath, PathZeroEnds v →
      NoncenterZeroEnds (fderiv ℝ D.normalized w v))
    {w : ScalarPath} (hw : ‖w‖ < M) (v : ScalarPath) (hv : PathZeroEnds v) (i : CollisionIndex n) :
    PathZeroEnds (fderiv ℝ D.reducedNonlinearity w v i) := by
  rw [D.fderiv_reducedNonlinearity_apply hw]
  have hsw : ‖pathScaleL ℝ (amplitude (gasDimension n) m) w‖ < M :=
    (norm_pathScaleL_le ℝ _ w).trans_lt hw
  exact ((D.fderiv_totalNonlinearity_zero_ends hsw _ (hv.pathScale ha)
    (hD _ hsw _ (hv.pathScale ha)) i).pathScale (inv_pos.mpr ha)).smul _

theorem slowCenterForcing_zero_ends (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : 0 < amplitude (gasDimension n) m)
    (hends : ∀ w : ScalarPath, ‖w‖ ≤ M → Tendsto w atBot (𝓝 1) → Tendsto w atTop (𝓝 (-1)) →
      NoncenterZeroEnds (D.normalized w))
    {w : ScalarPath} (hw : ‖w‖ ≤ M) (hl : Tendsto w atBot (𝓝 1)) (hr : Tendsto w atTop (𝓝 (-1))) :
    PathZeroEnds (sonicSlowCenterSolverL (n := n) hm (amplitude (gasDimension n) m)
      (sonicForcingPath n m + D.reducedNonlinearity w)) := by
  let a := amplitude (gasDimension n) m
  let u := pathScaleL ℝ a w
  have hu : ‖u‖ ≤ M := (norm_pathScaleL_le ℝ a w).trans hw
  have hul : Tendsto u atBot (𝓝 1) := pathScaleL_tendsto_atBot ha hl
  have hur : Tendsto u atTop (𝓝 (-1)) := pathScaleL_tendsto_atTop ha hr
  have hZ : NoncenterZeroEnds (D.toFun u) := by
    rw [← D.normalized_reconstruct hu]
    exact (hends u hu hul hur).smul _
  have hF := sonicCenterSolverL_zero_ends hm _
    (fullFluxPathMomentOperator_shock_zero_ends hκ hm u (D.toFun u) (D.physical u hu) hul hur hZ)
  have hα : PathZeroEnds (transportPathL (-1) (a • u) - a • u) :=
    transportPathL_sub_zero_ends (-1) (a • u) (hul.const_smul a) (hur.const_smul a)
  have hG := hF.sub hα
  have he := sonicCenterSolverL_equation hκ hm D.base_mem (a • u, D.toFun u)
  change sonicCenterSolverL (n := n) hm _ = transportPathL (-1) (a • u) - a • u +
    sonicCenterSolverL (n := n) hm (a ^ 2 • sonicForcingPath n m + D.totalNonlinearity u) at he
  rw [he, add_sub_cancel_left] at hG
  rw [D.centerForcing_reconstruct ha.ne'] at hG
  exact pathZeroEnds_of_smul_scale ha (pow_ne_zero 2 ha.ne') hG

theorem scalarRemainder_zero_ends (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : 0 < amplitude (gasDimension n) m)
    (hends : ∀ w : ScalarPath, ‖w‖ ≤ M → Tendsto w atBot (𝓝 1) → Tendsto w atTop (𝓝 (-1)) →
      NoncenterZeroEnds (D.normalized w))
    (hD : ∀ w : ScalarPath, ‖w‖ < M → ∀ v : ScalarPath, PathZeroEnds v →
      NoncenterZeroEnds (fderiv ℝ D.normalized w v))
    {w : ScalarPath} (hw : ‖w‖ < M) (w' : ScalarPath) (hw' : PathZeroEnds w')
    (hl : Tendsto w atBot (𝓝 1)) (hr : Tendsto w atTop (𝓝 (-1))) :
    PathZeroEnds (D.scalarRemainder (w, w')) := by
  let c := sonicEnergyCoefficient n m / weakDiffusion (gasDimension n) m
  have hq : PathZeroEnds (BoundedContinuousFunction.const ℝ 1 - w * w) := by
    constructor
    · simpa only [FunLike.coe_sub, FunLike.coe_mul, Pi.sub_def, Pi.mul_def, mul_one, sub_self, BoundedContinuousFunction.const_apply] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (hl.mul hl)
    · simpa only [FunLike.coe_sub, FunLike.coe_mul, Pi.sub_def, Pi.mul_def, neg_mul_neg, mul_one, sub_self, BoundedContinuousFunction.const_apply] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (hr.mul hr)
  have hB := (sonicSlowCenterSolverL_zero_ends hm ha _ (D.fderiv_reducedNonlinearity_zero_ends ha hD hw w' hw')).smul
    (amplitude (gasDimension n) m)
  have hh := ((D.slowCenterForcing_zero_ends ha hends hw.le hl hr).sub (hq.smul c)).sub hB
  convert hh using 1
  ext z
  have he := D.scalarRemainder_equation_identity w w' z
  change D.scalarRemainder (w, w') z =
    sonicSlowCenterSolverL (n := n) hm (amplitude (gasDimension n) m) (sonicForcingPath n m + D.reducedNonlinearity w) z -
    c * (1 - w z * w z) - amplitude (gasDimension n) m *
      sonicSlowCenterSolverL (n := n) hm (amplitude (gasDimension n) m) (fderiv ℝ D.reducedNonlinearity w w') z
  dsimp only [c]
  rw [pow_two] at he
  linarith

end BGKSlaveMapData
end BGK

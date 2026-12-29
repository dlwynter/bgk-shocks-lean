module

public import BGK.NormalizedSonicSlave
public import BGK.FluxPathTranslation
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Translation equivariance and spatial regularity of the actual slave -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology ContDiff BoundedContinuousFunction

attribute [local irreducible] sonicSlaveSolverL fluxSonicPhysicalInverseL

local instance : NormedAddCommGroup (ScalarPath →L[ℝ] NoncenterPath) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
local instance : NormedSpace ℝ (ScalarPath →L[ℝ] NoncenterPath) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)

def noncenterEvaluationL (x : ℝ) : NoncenterPath →L[ℝ] (ℝ × ℝ) :=
  (BoundedContinuousFunction.evalCLM ℝ x (β := ℝ)).prodMap
    (BoundedContinuousFunction.evalCLM ℝ x (β := ℝ))

@[simp] theorem noncenterEvaluationL_apply (x : ℝ) (Z : NoncenterPath) :
    noncenterEvaluationL x Z = (Z.1 x, Z.2 x) := rfl

/-- Norm differentiability of a translated noncenter path gives its actual
pointwise spatial derivative. -/
theorem hasDerivAt_noncenter_of_orbit {Z Z' : NoncenterPath}
    (h : HasDerivAt (fun s => noncenterTranslateL s Z) Z' 0) (x : ℝ) :
    HasDerivAt (fun y => noncenterEvaluationL y Z) (noncenterEvaluationL x Z') x := by
  have he := (noncenterEvaluationL x).hasFDerivAt.comp_hasDerivAt 0 h
  have he' : HasDerivAt (fun s => noncenterEvaluationL (x + s) Z)
      (noncenterEvaluationL x Z') (x - x) := by
    simpa only [sub_self, Function.comp_def, noncenterEvaluationL_apply,
      noncenterTranslateL_apply, pathTranslateL_apply] using he
  have ht := he'.scomp (h := fun y : ℝ => y - x) x ((hasDerivAt_id x).sub_const x)
  simpa only [Function.comp_def, id_eq, ← add_sub_assoc, add_sub_cancel_left, one_smul] using ht

theorem hasDerivAt_equivariant_noncenter {σ : ScalarPath → NoncenterPath}
    {w : ScalarPath} (hσ : DifferentiableAt ℝ σ w)
    (he : ∀ s, σ (pathTranslateL ℝ s w) = noncenterTranslateL s (σ w))
    (w' : ScalarPath) (hd : ∀ x, HasDerivAt w (w' x) x) (hu : UniformContinuous w')
    (x : ℝ) : HasDerivAt (fun y => noncenterEvaluationL y (σ w))
      (noncenterEvaluationL x (fderiv ℝ σ w w')) x := by
  have hσ' : HasFDerivAt σ (fderiv ℝ σ w) (pathTranslateL ℝ 0 w) := by
    simpa only [pathTranslateL_zero] using hσ.hasFDerivAt
  have hh := hσ'.comp_hasDerivAt 0 (hasDerivAt_pathTranslateL_zero ℝ w w' hd hu)
  have horbit : HasDerivAt (fun s => noncenterTranslateL s (σ w)) (fderiv ℝ σ w w') 0 := by
    simpa only [Function.comp_def, he] using hh
  exact hasDerivAt_noncenter_of_orbit horbit x

theorem fderiv_equivariant_noncenter {σ : ScalarPath → NoncenterPath} {M : ℝ}
    (hσ : ∀ w, ‖w‖ < M → DifferentiableAt ℝ σ w)
    (he : ∀ w, ‖w‖ < M → ∀ s, σ (pathTranslateL ℝ s w) = noncenterTranslateL s (σ w))
    {w : ScalarPath} (hw : ‖w‖ < M) (s : ℝ) (v : ScalarPath) :
    fderiv ℝ σ (pathTranslateL ℝ s w) (pathTranslateL ℝ s v) =
      noncenterTranslateL s (fderiv ℝ σ w v) := by
  have hsw : ‖pathTranslateL ℝ s w‖ < M := by simpa only [norm_pathTranslateL] using hw
  have hl := (hσ _ hsw).hasFDerivAt.comp w (pathTranslateL ℝ s).hasFDerivAt
  have hr := (noncenterTranslateL s).hasFDerivAt.comp w (hσ w hw).hasFDerivAt
  have heq : (fun u => σ (pathTranslateL ℝ s u)) =ᶠ[𝓝 w]
      fun u => noncenterTranslateL s (σ u) := by
    have hn : Metric.ball (0 : ScalarPath) M ∈ 𝓝 w := Metric.isOpen_ball.mem_nhds
      (by simpa only [Metric.mem_ball, dist_zero_right] using hw)
    filter_upwards [hn] with u hu
    exact he u (by simpa only [Metric.mem_ball, dist_zero_right] using hu) s
  have hh := hl.unique (hr.congr_of_eventuallyEq heq)
  simpa only [ContinuousLinearMap.comp_apply] using congrArg (fun L : ScalarPath →L[ℝ] NoncenterPath => L v) hh

namespace BGKSlaveMapData

variable {n : ℕ} {κ m M R : ℝ} {hκ : 0 < κ} {hm : 0 < m}

/-- Uniqueness in the proved slave ball forces translation equivariance of
the chosen actual map. -/
theorem toFun_translate (D : BGKSlaveMapData n κ hκ m hm M R)
    {w : ScalarPath} (hw : ‖w‖ ≤ M) (s : ℝ) :
    D.toFun (pathTranslateL ℝ s w) = noncenterTranslateL s (D.toFun w) := by
  have hsw : ‖pathTranslateL ℝ s w‖ ≤ M := by simpa only [norm_pathTranslateL] using hw
  apply (D.unique _ hsw _ ?_ ?_).symm
  · simpa only [norm_noncenterTranslateL] using D.norm_bound w hw
  · have he : sonicFluxPath n m + (amplitude (gasDimension n) m • pathTranslateL ℝ s w,
        noncenterTranslateL s (D.toFun w)) =
        fluxTranslateL s (sonicFluxPath n m + (amplitude (gasDimension n) m • w, D.toFun w)) := by
      rw [map_add, fluxTranslateL_sonicFluxPath, fluxTranslateL_apply, map_smul]
    rw [he, fullFluxPathMomentOperator_translate hκ _ (D.physical w hw),
      sonicSlaveSolverL_translate, D.equation w hw, map_zero]

theorem normalized_translate (D : BGKSlaveMapData n κ hκ m hm M R)
    {w : ScalarPath} (hw : ‖w‖ ≤ M) (s : ℝ) :
    D.normalized (pathTranslateL ℝ s w) = noncenterTranslateL s (D.normalized w) := by
  change (amplitude (gasDimension n) m ^ 2)⁻¹ • D.toFun (pathTranslateL ℝ s w) =
    noncenterTranslateL s ((amplitude (gasDimension n) m ^ 2)⁻¹ • D.toFun w)
  rw [D.toFun_translate hw, map_smul]

/-- The normalized actual slave preserves bounded C1 paths with uniformly
continuous derivative, with the total Banach derivative as spatial slope. -/
theorem normalized_hasDerivAt (D : BGKSlaveMapData n κ hκ m hm M R)
    {w : ScalarPath} (hw : ‖w‖ < M) (w' : ScalarPath)
    (hd : ∀ x, HasDerivAt w (w' x) x) (hu : UniformContinuous w') (x : ℝ) :
    HasDerivAt (fun y => noncenterEvaluationL y (D.normalized w))
      (noncenterEvaluationL x (fderiv ℝ D.normalized w w')) x :=
  hasDerivAt_equivariant_noncenter ((D.normalized_smooth hw).differentiableAt (by simp))
    (D.normalized_translate hw.le) w' hd hu x

theorem normalized_fderiv_translate (D : BGKSlaveMapData n κ hκ m hm M R)
    {w : ScalarPath} (hw : ‖w‖ < M) (s : ℝ) (v : ScalarPath) :
    fderiv ℝ D.normalized (pathTranslateL ℝ s w) (pathTranslateL ℝ s v) =
      noncenterTranslateL s (fderiv ℝ D.normalized w v) :=
  fderiv_equivariant_noncenter
    (fun _ hu => (D.normalized_smooth hu).differentiableAt (by simp))
    (fun _ hu => D.normalized_translate hu.le) hw s v

/-- The spatial derivative of the linearized slave includes both the
variation slope and the background slope through the total second derivative. -/
theorem normalized_fderiv_hasDerivAt (D : BGKSlaveMapData n κ hκ m hm M R)
    {w : ScalarPath} (hw : ‖w‖ < M) (w' v v' : ScalarPath)
    (hdw : ∀ x, HasDerivAt w (w' x) x) (huw : UniformContinuous w')
    (hdv : ∀ x, HasDerivAt v (v' x) x) (huv : UniformContinuous v') (x : ℝ) :
    HasDerivAt (fun y => noncenterEvaluationL y (fderiv ℝ D.normalized w v))
      (noncenterEvaluationL x (fderiv ℝ D.normalized w v' +
        fderiv ℝ (fderiv ℝ D.normalized) w w' v)) x := by
  have hDD : DifferentiableAt ℝ (fderiv ℝ D.normalized) w :=
    ((D.normalized_smooth hw).fderiv_right (m := 1) (by simp)).differentiableAt (by norm_num)
  have hDD' : HasFDerivAt (fderiv ℝ D.normalized)
      (fderiv ℝ (fderiv ℝ D.normalized) w) (pathTranslateL ℝ 0 w) := by
    simpa only [pathTranslateL_zero] using hDD.hasFDerivAt
  have hc := hDD'.comp_hasDerivAt (F := ScalarPath) (E := ScalarPath →L[ℝ] NoncenterPath)
    0 (hasDerivAt_pathTranslateL_zero ℝ w w' hdw huw)
  have ha := hc.clm_apply (hasDerivAt_pathTranslateL_zero ℝ v v' hdv huv)
  have ho : HasDerivAt (fun s => noncenterTranslateL s (fderiv ℝ D.normalized w v))
      (fderiv ℝ D.normalized w v' + fderiv ℝ (fderiv ℝ D.normalized) w w' v) 0 := by
    simpa only [Function.comp_def, pathTranslateL_zero, D.normalized_fderiv_translate hw,
      add_comm] using ha
  exact hasDerivAt_noncenter_of_orbit ho x

end BGKSlaveMapData

end BGK

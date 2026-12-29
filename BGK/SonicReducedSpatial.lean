module

public import BGK.NonlinearLongitudinalClosure

/-! # Actual spatial differentiation after nonlinear slave reconstruction -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology BoundedContinuousFunction ContDiff

attribute [local irreducible] sonicSlaveSolverL fluxSonicPhysicalInverseL

theorem hasDerivAt_path_of_orbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ →ᵇ E} (h : HasDerivAt (fun s => pathTranslateL E s f) g 0) (x : ℝ) :
    HasDerivAt f (g x) x := by
  have he := (BoundedContinuousFunction.evalCLM ℝ x (β := E)).hasFDerivAt.comp_hasDerivAt 0 h
  change HasDerivAt (fun s => f (x + s)) (g x) 0 at he
  have he' : HasDerivAt (fun s => f (x + s)) (g x) (x - x) := by
    simpa only [sub_self, Function.comp_def, pathTranslateL_apply] using he
  have ht := he'.scomp (h := fun y : ℝ => y - x) x ((hasDerivAt_id x).sub_const x)
  simpa only [Function.comp_def, id_eq, ← add_sub_assoc, add_sub_cancel_left, one_smul] using ht

theorem hasDerivAt_collision_of_orbit {n : ℕ} {F G : CollisionMomentPaths n}
    (h : HasDerivAt (fun s => collisionTranslateL n s F) G 0) (i : CollisionIndex n) (x : ℝ) :
    HasDerivAt (F i) (G i x) x := by
  exact hasDerivAt_path_of_orbit
    ((ContinuousLinearMap.proj i : CollisionMomentPaths n →L[ℝ] ScalarPath).hasFDerivAt.comp_hasDerivAt 0 h) x

theorem sonicFullSolverL_translate {n : ℕ} {m : ℝ} (hm : 0 < m)
    (V : CollisionMomentPaths n) (s : ℝ) :
    sonicFullSolverL (n := n) hm (collisionTranslateL n s V) =
      fluxTranslateL s (sonicFullSolverL (n := n) hm V) := by
  change fluxSonicPhysicalInverseL (n := n) hm
    (fluxTranslateL s (longitudinalMomentPathL n V)) = _
  exact fluxSonicPhysicalInverseL_translate hm _ s

theorem sonicCenterSolverL_translate {n : ℕ} {m : ℝ} (hm : 0 < m)
    (V : CollisionMomentPaths n) (s : ℝ) :
    sonicCenterSolverL (n := n) hm (collisionTranslateL n s V) =
      pathTranslateL ℝ s (sonicCenterSolverL (n := n) hm V) :=
  congrArg Prod.fst (sonicFullSolverL_translate hm V s)

theorem fderiv_fullFluxPathMomentOperator_translate {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) {A : FluxPath} (hA : A ∈ FluxPathGaussianDomain n κ)
    (s : ℝ) (V : FluxPath) :
    fderiv ℝ (fullFluxPathMomentOperator κ hκ J) (fluxTranslateL s A) (fluxTranslateL s V) =
      collisionTranslateL n s (fderiv ℝ (fullFluxPathMomentOperator κ hκ J) A V) :=
  fderiv_equivariant_on_open (isOpen_fluxPathGaussianDomain n κ) (fluxTranslateL s)
    (collisionTranslateL n s) hA
    ((contDiffAt_fullFluxPathMomentOperator hκ J hA).differentiableAt (by simp))
    ((contDiffAt_fullFluxPathMomentOperator hκ J (fluxTranslateL_gaussianDomain hA s)).differentiableAt (by simp))
    (fun _ hB => fullFluxPathMomentOperator_translate hκ J hB s) V

theorem fluxPathNonlinearRemainder_translate {n : ℕ} {κ m : ℝ} (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ)
    {W : FluxPath} (hW : sonicFluxPath n m + W ∈ FluxPathGaussianDomain n κ) (s : ℝ) :
    fluxPathNonlinearRemainder κ hκ J (sonicFluxPath n m) (fluxTranslateL s W) =
      collisionTranslateL n s (fluxPathNonlinearRemainder κ hκ J (sonicFluxPath n m) W) := by
  have he : sonicFluxPath n m + fluxTranslateL s W = fluxTranslateL s (sonicFluxPath n m + W) := by
    rw [map_add, fluxTranslateL_sonicFluxPath]
  have hd := fderiv_fullFluxPathMomentOperator_translate hκ J hA s W
  rw [fluxTranslateL_sonicFluxPath] at hd
  have hb := fullFluxPathMomentOperator_translate hκ J hA s
  rw [fluxTranslateL_sonicFluxPath] at hb
  unfold fluxPathNonlinearRemainder
  rw [he, fullFluxPathMomentOperator_translate hκ J hW, hd, map_sub, map_sub, ← hb]

theorem pathScaleL_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} (ha : a ≠ 0) (s : ℝ) (f : ℝ →ᵇ E) :
    pathScaleL E a (pathTranslateL E s f) = pathTranslateL E (s / a) (pathScaleL E a f) := by
  ext x
  simp only [pathScaleL_apply, pathTranslateL_apply]
  congr 1
  field_simp

theorem collisionScaleL_translate {n : ℕ} {a : ℝ} (ha : a ≠ 0) (s : ℝ) (V : CollisionMomentPaths n) :
    collisionScaleL n a (collisionTranslateL n s V) =
      collisionTranslateL n (s / a) (collisionScaleL n a V) := by
  funext i
  exact pathScaleL_translate ha s (V i)

namespace BGKSlaveMapData
variable {n : ℕ} {κ m M R : ℝ} {hκ : 0 < κ} {hm : 0 < m}

theorem totalNonlinearity_translate (D : BGKSlaveMapData n κ hκ m hm M R)
    {w : ScalarPath} (hw : ‖w‖ ≤ M) (s : ℝ) :
    D.totalNonlinearity (pathTranslateL ℝ s w) = collisionTranslateL n s (D.totalNonlinearity w) := by
  unfold totalNonlinearity
  rw [D.toFun_translate hw]
  have he : (amplitude (gasDimension n) m • pathTranslateL ℝ s w, noncenterTranslateL s (D.toFun w)) =
      fluxTranslateL s (amplitude (gasDimension n) m • w, D.toFun w) := by
    simp only [fluxTranslateL_apply, map_smul]
  rw [he, fluxPathNonlinearRemainder_translate hκ _ D.base_mem (D.physical w hw)]

theorem reducedNonlinearity_translate (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : amplitude (gasDimension n) m ≠ 0) {w : ScalarPath} (hw : ‖w‖ ≤ M) (s : ℝ) :
    D.reducedNonlinearity (pathTranslateL ℝ s w) = collisionTranslateL n s (D.reducedNonlinearity w) := by
  let a := amplitude (gasDimension n) m
  have hs : ‖pathScaleL ℝ a w‖ ≤ M := (norm_pathScaleL_le ℝ a w).trans hw
  unfold reducedNonlinearity
  rw [pathScaleL_translate ha, D.totalNonlinearity_translate hs,
    collisionScaleL_translate (inv_ne_zero ha), map_smul]
  congr 3
  change s / a / a⁻¹ = s
  field_simp [show a ≠ 0 from ha]

/-- The norm derivative of the translated actual reduced BGK nonlinearity.
This stronger orbit statement lets the actual convolution inverse be applied
without any unproved uniform continuity of the output slope. -/
theorem reducedNonlinearity_hasDerivAt_orbit (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : amplitude (gasDimension n) m ≠ 0) {w : ScalarPath} (hw : ‖w‖ < M)
    (w' : ScalarPath) (hd : ∀ x, HasDerivAt w (w' x) x) (hu : UniformContinuous w') :
    HasDerivAt (fun s => collisionTranslateL n s (D.reducedNonlinearity w))
      (fderiv ℝ D.reducedNonlinearity w w') 0 := by
  have hf : HasFDerivAt D.reducedNonlinearity (fderiv ℝ D.reducedNonlinearity w)
      (pathTranslateL ℝ 0 w) := by
    simpa only [pathTranslateL_zero] using ((D.reducedNonlinearity_smooth hw).differentiableAt (by simp)).hasFDerivAt
  simpa only [Function.comp_def, D.reducedNonlinearity_translate ha hw.le] using
    hf.comp_hasDerivAt 0 (hasDerivAt_pathTranslateL_zero ℝ w w' hd hu)

theorem reducedNonlinearity_hasDerivAt (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : amplitude (gasDimension n) m ≠ 0) {w : ScalarPath} (hw : ‖w‖ < M)
    (w' : ScalarPath) (hd : ∀ x, HasDerivAt w (w' x) x) (hu : UniformContinuous w')
    (i : CollisionIndex n) (x : ℝ) :
    HasDerivAt (D.reducedNonlinearity w i) (fderiv ℝ D.reducedNonlinearity w w' i x) x :=
  hasDerivAt_collision_of_orbit (D.reducedNonlinearity_hasDerivAt_orbit ha hw w' hd hu) i x

end BGKSlaveMapData
end BGK

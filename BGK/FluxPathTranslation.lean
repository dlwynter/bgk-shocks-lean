module

public import BGK.PathTranslation
public import BGK.NaturalEndpointMap
public import BGK.SonicPathInverseBounds

/-! # Translation covariance of the actual flux equation and spatial inverse -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

attribute [local irreducible] fluxSonicPhysicalInverseL sonicSlaveSolverL

def noncenterTranslateL (s : ℝ) : NoncenterPath →L[ℝ] NoncenterPath :=
  (pathTranslateL ℝ s).prodMap (pathTranslateL ℝ s)

def fluxTranslateL (s : ℝ) : FluxPath →L[ℝ] FluxPath :=
  (pathTranslateL ℝ s).prodMap (noncenterTranslateL s)

def collisionTranslateL (n : ℕ) (s : ℝ) : CollisionMomentPaths n →L[ℝ] CollisionMomentPaths n :=
  ContinuousLinearMap.pi fun i => (pathTranslateL ℝ s).comp (ContinuousLinearMap.proj i)

@[simp] theorem noncenterTranslateL_apply (s : ℝ) (Z : NoncenterPath) :
    noncenterTranslateL s Z = (pathTranslateL ℝ s Z.1, pathTranslateL ℝ s Z.2) := rfl

@[simp] theorem fluxTranslateL_apply (s : ℝ) (W : FluxPath) :
    fluxTranslateL s W = (pathTranslateL ℝ s W.1, noncenterTranslateL s W.2) := rfl

@[simp] theorem collisionTranslateL_apply (n : ℕ) (s : ℝ) (V : CollisionMomentPaths n)
    (i : CollisionIndex n) (x : ℝ) : collisionTranslateL n s V i x = V i (x + s) := rfl

@[simp] theorem norm_noncenterTranslateL (s : ℝ) (Z : NoncenterPath) :
    ‖noncenterTranslateL s Z‖ = ‖Z‖ := by
  simp only [noncenterTranslateL_apply, Prod.norm_def, norm_pathTranslateL]

@[simp] theorem norm_fluxTranslateL (s : ℝ) (W : FluxPath) : ‖fluxTranslateL s W‖ = ‖W‖ := by
  simp only [fluxTranslateL_apply, noncenterTranslateL_apply, Prod.norm_def, norm_pathTranslateL]

@[simp] theorem fluxEvaluationL_translate (s x : ℝ) (W : FluxPath) :
    fluxEvaluationL x (fluxTranslateL s W) = fluxEvaluationL (x + s) W := rfl

theorem fluxPath_eq_of_evaluation {U V : FluxPath}
    (h : ∀ x, fluxEvaluationL x U = fluxEvaluationL x V) : U = V := by
  apply Prod.ext
  · ext x
    exact congrArg Prod.fst (h x)
  · apply Prod.ext
    · ext x
      exact congrArg (fun z : FluxState => z.2.1) (h x)
    · ext x
      exact congrArg (fun z : FluxState => z.2.2) (h x)

theorem fluxTranslateL_domain {A : FluxPath} (hA : A ∈ FluxPathDomain) (s : ℝ) :
    fluxTranslateL s A ∈ FluxPathDomain := by
  obtain ⟨c, hc, hAc⟩ := hA.1
  obtain ⟨d, hd, hAd⟩ := hA.2
  exact ⟨⟨c, hc, fun x => hAc (x + s)⟩, ⟨d, hd, fun x => hAd (x + s)⟩⟩

theorem fluxNaturalPath_translate {n : ℕ} {A : FluxPath} (hA : A ∈ FluxPathDomain) (s : ℝ) :
    fluxNaturalPath n (fluxTranslateL s A) = naturalPathTranslate (fluxNaturalPath n A) s := by
  apply BoundedContinuousFunction.ext
  intro x
  rw [fluxNaturalPath_apply (fluxTranslateL_domain hA s)]
  change _ = fluxNaturalPath n A (x + s)
  rw [fluxNaturalPath_apply hA]
  rfl

theorem fluxTranslateL_gaussianDomain {n : ℕ} {κ : ℝ} {A : FluxPath}
    (hA : A ∈ FluxPathGaussianDomain n κ) (s : ℝ) :
    fluxTranslateL s A ∈ FluxPathGaussianDomain n κ := by
  refine ⟨fluxTranslateL_domain hA.1 s, ?_⟩
  rw [fluxNaturalPath_translate hA.1]
  obtain ⟨ε, hε, hη⟩ := hA.2
  exact ⟨ε, hε, fun x => hη (x + s)⟩

theorem fullFluxPathMomentOperator_translate {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) {A : FluxPath} (hA : A ∈ FluxPathGaussianDomain n κ) (s : ℝ) :
    fullFluxPathMomentOperator κ hκ J (fluxTranslateL s A) =
      collisionTranslateL n s (fullFluxPathMomentOperator κ hκ J A) := by
  funext i
  ext x
  change naturalMomentOperator κ hκ (collisionMomentIndex i) (J i)
    (fluxNaturalPath n (fluxTranslateL s A)) x =
      naturalMomentOperator κ hκ (collisionMomentIndex i) (J i) (fluxNaturalPath n A) (x + s)
  rw [fluxNaturalPath_translate hA.1]
  exact naturalMomentOperator_translate hκ _ _ (naturalPathInterior_valid hA.2) s x

@[simp] theorem fluxTranslateL_sonicFluxPath (n : ℕ) (m s : ℝ) :
    fluxTranslateL s (sonicFluxPath n m) = sonicFluxPath n m := by
  ext x <;> rfl

/-- Commutation with translation is proved from the actual spatial kernel
representation, for all bounded continuous paths. -/
theorem fluxSonicPhysicalInverseL_translate {n : ℕ} {m : ℝ} (hm : 0 < m)
    (W : FluxPath) (s : ℝ) :
    fluxSonicPhysicalInverseL (n := n) hm (fluxTranslateL s W) =
      fluxTranslateL s (fluxSonicPhysicalInverseL (n := n) hm W) := by
  apply fluxPath_eq_of_evaluation
  intro x
  rw [fluxEvaluationL_translate, fluxSonicPhysicalInverseL_convolution,
    fluxSonicPhysicalInverseL_convolution, fluxEvaluationL_translate]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    dsimp only
    rw [fluxEvaluationL_translate]
    congr 2
    ring

theorem sonicSlaveSolverL_translate {n : ℕ} {m : ℝ} (hm : 0 < m)
    (V : CollisionMomentPaths n) (s : ℝ) :
    sonicSlaveSolverL (n := n) hm (collisionTranslateL n s V) =
      noncenterTranslateL s (sonicSlaveSolverL (n := n) hm V) := by
  have he : longitudinalMomentPathL n (collisionTranslateL n s V) =
      fluxTranslateL s (longitudinalMomentPathL n V) := rfl
  rw [sonicSlaveSolverL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    he, fluxSonicPhysicalInverseL_translate]
  rfl

end BGK

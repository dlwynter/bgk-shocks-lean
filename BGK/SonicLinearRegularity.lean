module

public import BGK.CaptureQuadraticBounds
public import BGK.SonicBurgersRegularity

/-! # Spatial regularity of continuous kernel vectors of the actual BGK derivative

The coefficient in the signed sonic equation is close to the identity.
Inverting that coefficient along the translated smooth background transfers
the resolvent's regularity to an arbitrary continuous decaying kernel vector.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology ContDiff BoundedContinuousFunction

/-- A variable invertible coefficient transfers differentiability to a
solution without first assuming differentiability of the solution. -/
theorem differentiableAt_of_invertible_coefficient
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : ℝ → E →L[ℝ] E} {u b : ℝ → E} {t : ℝ}
    (hA : DifferentiableAt ℝ A t) (hb : DifferentiableAt ℝ b t)
    (hi : (A t).IsInvertible) (he : ∀ᶠ s in 𝓝 t, A s (u s) = b s) :
    DifferentiableAt ℝ u t := by
  have hinv : DifferentiableAt ℝ (fun s => (A s).inverse) t :=
    ((hi.contDiffAt_map_inverse (n := 1)).differentiableAt (by norm_num)).comp t hA
  have hd := hinv.clm_apply hb
  have heq : u =ᶠ[𝓝 t] (fun s => (A s).inverse (b s)) := by
    filter_upwards [hA.continuousAt hi.eventually_nhds, he] with s hs hse
    rw [← hse, hs.inverse_apply_self]
  exact hd.congr_of_eventuallyEq heq

local instance : NormedAddCommGroup (FluxPath →L[ℝ] FluxPath) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
local instance : NormedSpace ℝ (FluxPath →L[ℝ] FluxPath) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
local instance (n : ℕ) : NormedAddCommGroup (FluxPath →L[ℝ] CollisionMomentPaths n) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
local instance (n : ℕ) : NormedSpace ℝ (FluxPath →L[ℝ] CollisionMomentPaths n) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
local instance (n : ℕ) : NormedAddCommGroup (CollisionMomentPaths n →L[ℝ] FluxPath) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
local instance (n : ℕ) : NormedSpace ℝ (CollisionMomentPaths n →L[ℝ] FluxPath) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)

attribute [local irreducible] sonicSlaveSolverL fluxSonicPhysicalInverseL sonicFullSolverL

theorem fderiv_fluxPathNonlinearRemainder_translate {n : ℕ} {κ m : ℝ} (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ)
    {W : FluxPath} (hW : sonicFluxPath n m + W ∈ FluxPathGaussianDomain n κ)
    (s : ℝ) (V : FluxPath) :
    fderiv ℝ (fluxPathNonlinearRemainder κ hκ J (sonicFluxPath n m)) (fluxTranslateL s W)
        (fluxTranslateL s V) =
      collisionTranslateL n s (fderiv ℝ (fluxPathNonlinearRemainder κ hκ J (sonicFluxPath n m)) W V) := by
  have ht : sonicFluxPath n m + fluxTranslateL s W = fluxTranslateL s (sonicFluxPath n m + W) := by
    rw [map_add, fluxTranslateL_sonicFluxPath]
  have hWt : sonicFluxPath n m + fluxTranslateL s W ∈ FluxPathGaussianDomain n κ := by
    rw [ht]
    exact fluxTranslateL_gaussianDomain hW s
  rw [(hasFDerivAt_fluxPathNonlinearRemainder hκ J _ hWt).fderiv,
    (hasFDerivAt_fluxPathNonlinearRemainder hκ J _ hW).fderiv]
  simp only [sub_apply, map_sub]
  rw [ht, fderiv_fullFluxPathMomentOperator_translate hκ J hW]
  have he := fderiv_fullFluxPathMomentOperator_translate hκ J hA s V
  rw [fluxTranslateL_sonicFluxPath] at he
  rw [he]

theorem sonicSignedSolverL_translate {n : ℕ} {m : ℝ} (hm : 0 < m)
    (V : CollisionMomentPaths n) (s : ℝ) :
    sonicSignedSolverL (n := n) hm (collisionTranslateL n s V) =
      fluxTranslateL s (sonicSignedSolverL (n := n) hm V) := by
  simp only [sonicSignedSolverL_apply, fluxTranslateL_apply, sonicCenterSolverL_translate,
    sonicSlaveSolverL_translate, map_neg]

/-- Every kernel vector of the actual longitudinal moment derivative
satisfies the signed linear sonic equation on bounded continuous paths. -/
theorem sonic_linearized_zero_signed_equation {n : ℕ} {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ) {W : FluxPath}
    (hW : sonicFluxPath n m + W ∈ FluxPathGaussianDomain n κ) (V : FluxPath)
    (hz : longitudinalMomentPathL n
      (fderiv ℝ (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)) (sonicFluxPath n m + W) V) = 0) :
    V - sonicSignedSolverL hm
        (fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)) W V) =
      (transportPathL (-1) V.1, 0) := by
  have hz' : sonicFullSolverL hm
      (fderiv ℝ (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)) (sonicFluxPath n m + W) V) = 0 :=
    (sonicFullSolverL_eq_zero_iff hκ hm hA _).mpr hz
  have he : sonicFullSolverL hm
      (fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)) W V) =
      -fluxCenterResolventL V := by
    rw [(hasFDerivAt_fluxPathNonlinearRemainder hκ _ _ hW).fderiv,
      sub_apply, map_sub, hz', sonicFullSolverL_derivative hκ hm hA, zero_sub]
  have hc := congrArg Prod.fst he
  have hs := congrArg Prod.snd he
  apply Prod.ext
  · change V.1 - sonicCenterSolverL hm _ = transportPathL (-1) V.1
    change sonicCenterSolverL hm _ = -(transportPathL (-1) V.1 - V.1) at hc
    rw [hc]
    abel
  · change V.2 - -sonicSlaveSolverL hm _ = 0
    have hs' : sonicSlaveSolverL hm
        (fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)) W V) = -V.2 := by
      simpa only [sonicSlaveSolverL, sonicFullSolverL, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', fluxCenterResolventL_apply, Prod.snd_neg] using hs
    rw [hs', neg_neg, sub_self]

/-- Every continuous decaying kernel vector of the actual weak flux-chart
moment derivative is C₀¹. Smoothness of the background translation orbit and
the quantitative smallness are explicit local inputs, not assumptions of
regularity of the kernel vector. -/
theorem exists_deriv_of_small_sonic_linearized_zero {n : ℕ} {κ m : ℝ}
    (hκ : 0 < κ) (hm : 0 < m)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ) {W W' : FluxPath}
    (hW : sonicFluxPath n m + W ∈ FluxPathGaussianDomain n κ)
    (hdW : HasDerivAt (fun s => fluxTranslateL s W) W' 0)
    (hsmall : ‖sonicSignedSolverL (n := n) hm‖ *
      ‖fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)) W‖ < 1)
    (V : FluxPath) (hV : FluxZeroEnds V)
    (hz : longitudinalMomentPathL n
      (fderiv ℝ (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)) (sonicFluxPath n m + W) V) = 0) :
    ∃ V' : FluxPath, HasDerivAt (fun s => fluxTranslateL s V) V' 0 ∧ FluxZeroEnds V' ∧
      (∀ x, HasDerivAt (fun y => fluxEvaluationL y V) (fluxEvaluationL x V') x) := by
  let N := fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)
  let S := sonicSignedSolverL (n := n) hm
  let A : ℝ → FluxPath →L[ℝ] FluxPath := fun s => 1 - S.comp (fderiv ℝ N (fluxTranslateL s W))
  have hbase : fluxTranslateL 0 W = W := by
    simp only [fluxTranslateL_apply, noncenterTranslateL_apply, pathTranslateL_zero]
  have hN : ContDiffAt ℝ ∞ N W := contDiffAt_fluxPathNonlinearRemainder hκ _ _ _ hW
  have hDN : DifferentiableAt ℝ (fderiv ℝ N) W :=
    (hN.fderiv_right (m := 1) (by simp)).differentiableAt (by norm_num)
  have hcoef : DifferentiableAt ℝ A 0 := by
    change DifferentiableAt ℝ (fun s => 1 - S.comp (fderiv ℝ N (fluxTranslateL s W))) 0
    apply DifferentiableAt.sub (differentiableAt_const (𝕜 := ℝ) (x := (0 : ℝ))
      (1 : FluxPath →L[ℝ] FluxPath))
    apply DifferentiableAt.clm_comp (differentiableAt_const (𝕜 := ℝ) (x := (0 : ℝ)) S)
    apply DifferentiableAt.comp 0 _ hdW.differentiableAt
    simpa only [hbase] using hDN
  have hi : (A 0).IsInvertible := by
    have hnorm : ‖S.comp (fderiv ℝ N W)‖ < 1 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt hsmall
    have hUnit : IsUnit (1 - S.comp (fderiv ℝ N W)) := IsUnit.one_sub_of_norm_lt_one (R := FluxPath →L[ℝ] FluxPath) hnorm
    obtain ⟨U, hU⟩ := hUnit
    refine ⟨ContinuousLinearEquiv.ofUnit U, ?_⟩
    apply ContinuousLinearMap.ext
    intro X
    change (U : FluxPath →L[ℝ] FluxPath) X = A 0 X
    rw [hU]
    simp only [A, hbase]
  have he0 := sonic_linearized_zero_signed_equation hκ hm hA hW V hz
  have he (s : ℝ) : A s (fluxTranslateL s V) =
      (pathTranslateL ℝ s (transportPathL (-1) V.1), 0) := by
    change fluxTranslateL s V - S (fderiv ℝ N (fluxTranslateL s W) (fluxTranslateL s V)) = _
    rw [fderiv_fluxPathNonlinearRemainder_translate hκ _ hA hW,
      sonicSignedSolverL_translate, ← map_sub, he0]
    simp only [fluxTranslateL_apply, map_zero]
  have hb : DifferentiableAt ℝ (fun s => (pathTranslateL ℝ s (transportPathL (-1) V.1),
      (0 : NoncenterPath))) 0 :=
    ((hasDerivAt_resolvent_translation_orbit V.1 hV.1.uniformContinuous).prodMk
      (hasDerivAt_const 0 (0 : NoncenterPath))).differentiableAt
  have hd := differentiableAt_of_invertible_coefficient hcoef hb hi (Filter.Eventually.of_forall he)
  let V' := deriv (fun s => fluxTranslateL s V) 0
  have hdV : HasDerivAt (fun s => fluxTranslateL s V) V' 0 := hd.hasDerivAt
  refine ⟨V', hdV, ?_, hasDerivAt_flux_of_orbit hdV⟩
  exact ⟨pathZeroEnds_of_translation_orbit_derivative V.1 V'.1 hV.1.1 hV.1.2 hdV.fst,
    pathZeroEnds_of_translation_orbit_derivative V.2.1 V'.2.1 hV.2.1.1 hV.2.1.2 hdV.snd.fst,
    pathZeroEnds_of_translation_orbit_derivative V.2.2 V'.2.2 hV.2.2.1 hV.2.2.2 hdV.snd.snd⟩

end BGK

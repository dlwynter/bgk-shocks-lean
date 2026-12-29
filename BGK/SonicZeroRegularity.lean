module

public import BGK.CaptureFluxEndpoints

/-! # Bounded spatial regularity of arbitrary small actual BGK zeros

The inverse-function theorem is applied to the exact sonic inverse equation
on bounded continuous paths. Its image along the translation orbit is the
scalar transport resolvent, whose spatial derivative is already known.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology ContDiff BoundedContinuousFunction

def sonicSignedSolverL {n : ℕ} {m : ℝ} (hm : 0 < m) :
    CollisionMomentPaths n →L[ℝ] FluxPath :=
  (sonicCenterSolverL (n := n) hm).prod (-sonicSlaveSolverL (n := n) hm)

@[simp] theorem sonicSignedSolverL_apply {n : ℕ} {m : ℝ} (hm : 0 < m)
    (V : CollisionMomentPaths n) :
    sonicSignedSolverL hm V = (sonicCenterSolverL hm V, -sonicSlaveSolverL hm V) := rfl

theorem norm_sonicSignedSolverL_apply {n : ℕ} {m : ℝ} (hm : 0 < m)
    (V : CollisionMomentPaths n) : ‖sonicSignedSolverL hm V‖ = ‖sonicFullSolverL hm V‖ := by
  simp only [sonicSignedSolverL_apply, Prod.norm_def, norm_neg]
  rfl

theorem norm_sonicSignedSolverL_le {n : ℕ} {m : ℝ} (hm : 0 < m) :
    ‖sonicSignedSolverL (n := n) hm‖ ≤ ‖sonicFullSolverL (n := n) hm‖ := by
  apply (sonicSignedSolverL (n := n) hm).opNorm_le_bound
    (ContinuousLinearMap.opNorm_nonneg (sonicFullSolverL (n := n) hm))
  intro V
  rw [norm_sonicSignedSolverL_apply]
  exact (sonicFullSolverL hm).le_opNorm V

attribute [local irreducible] sonicSlaveSolverL fluxSonicPhysicalInverseL sonicFullSolverL

theorem transportPathL_translate (v s : ℝ) (f : ScalarPath) :
    transportPathL v (pathTranslateL ℝ s f) = pathTranslateL ℝ s (transportPathL v f) := by
  ext x
  exact transportAverage_translate v s x f

/-- The exact signed inverse equation, before any regularity is assumed. -/
theorem sonic_zero_signed_equation {n : ℕ} {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ) (W : FluxPath)
    (hz : fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m) (sonicFluxPath n m + W) = 0) :
    W - sonicSignedSolverL hm (amplitude (gasDimension n) m ^ 2 • sonicForcingPath n m +
      fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m) W) =
      (transportPathL (-1) W.1, 0) := by
  have hc := sonicCenterSolverL_equation hκ hm hA W
  rw [hz, map_zero] at hc
  have hs := (sonicSlave_equation_iff hκ hm hA W).mp
    (show sonicSlaveSolverL hm (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)
      (sonicFluxPath n m + W)) = 0 by rw [hz, map_zero])
  apply Prod.ext
  · change W.1 - sonicCenterSolverL hm _ = transportPathL (-1) W.1
    calc
      _ = transportPathL (-1) W.1 - (transportPathL (-1) W.1 - W.1 +
          sonicCenterSolverL hm (amplitude (gasDimension n) m ^ 2 • sonicForcingPath n m +
            fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m) W)) := by abel
      _ = _ := by rw [← hc, sub_zero]
  · change W.2 - -sonicSlaveSolverL hm _ = 0
    rw [hs, sub_self]

/-- Spatial differentiability follows from the actual zero equation and
the small Taylor derivative. These explicit local inputs are discharged for
all admissible weak profiles in the uniform capture theorem. -/
theorem exists_deriv_of_small_sonic_zero {n : ℕ} {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ) (W : FluxPath)
    (hAW : sonicFluxPath n m + W ∈ FluxPathGaussianDomain n κ)
    (hu : FluxUniformContinuous W)
    (hz : fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m) (sonicFluxPath n m + W) = 0)
    (hsmall : ‖sonicSignedSolverL (n := n) hm‖ *
      ‖fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)) W‖ < 1) :
    ∃ W' : FluxPath,
      HasDerivAt (fun s => fluxTranslateL s W) W' 0 ∧ FluxUniformContinuous W' ∧
      (∀ x, HasDerivAt (fun y => fluxEvaluationL y W) (fluxEvaluationL x W') x) ∧
      W' - sonicSignedSolverL hm
        (fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)) W W') =
          (transportPathL (-1) W.1 - W.1, 0) := by
  let N := fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)
  let S := sonicSignedSolverL (n := n) hm
  let b := amplitude (gasDimension n) m ^ 2 • sonicForcingPath n m
  let G : FluxPath → FluxPath := fun U => U - S (b + N U)
  have hN : ContDiffAt ℝ ∞ N W := contDiffAt_fluxPathNonlinearRemainder hκ _ _ _ hAW
  have hG : ContDiffAt ℝ ∞ G W :=
    contDiffAt_id.sub (S.contDiff.contDiffAt.comp W (contDiffAt_const.add hN))
  have hdG : HasFDerivAt G (1 - S.comp (fderiv ℝ N W)) W := by
    convert (hasFDerivAt_id W).sub
      (S.hasFDerivAt.comp W ((hasFDerivAt_const b W).add (hN.differentiableAt (by simp)).hasFDerivAt)) using 1
    · rfl
    · simp only [zero_add]
      rfl
  have hGs : ‖fderiv ℝ G W - 1‖ < 1 := by
    rw [hdG.fderiv]
    have he : (1 - S.comp (fderiv ℝ N W)) - 1 = -(S.comp (fderiv ℝ N W)) := by abel
    rw [he, ContinuousLinearMap.opNorm_neg]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt hsmall
  have he (s : ℝ) : G (fluxTranslateL s W) =
      (pathTranslateL ℝ s (transportPathL (-1) W.1), 0) := by
    have ht : fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)
        (sonicFluxPath n m + fluxTranslateL s W) = 0 := by
      have hh := fullFluxPathMomentOperator_translate hκ (shockCollisionFlux n m) hAW s
      rw [map_add, fluxTranslateL_sonicFluxPath, hz, map_zero] at hh
      exact hh
    have hh := sonic_zero_signed_equation hκ hm hA (fluxTranslateL s W) ht
    simpa only [fluxTranslateL_apply, transportPathL_translate] using hh
  have him : HasDerivAt (G ∘ fun s => fluxTranslateL s W)
      (transportPathL (-1) W.1 - W.1, 0) 0 := by
    simpa only [Function.comp_def, he] using
      (hasDerivAt_resolvent_translation_orbit W.1 hu.1).prodMk (hasDerivAt_const 0 (0 : NoncenterPath))
  have hbase : fluxTranslateL 0 W = W := by simp only [fluxTranslateL_apply, noncenterTranslateL_apply, pathTranslateL_zero]
  have hd : DifferentiableAt ℝ (fun s => fluxTranslateL s W) 0 :=
    differentiableAt_of_near_identity_image (by simpa only [hbase] using hG)
      (by simpa only [hbase] using hGs) hu.continuousAt_orbit him.differentiableAt
  let W' := deriv (fun s => fluxTranslateL s W) 0
  have hd' : HasDerivAt (fun s => fluxTranslateL s W) W' 0 := hd.hasDerivAt
  refine ⟨W', hd', hu.of_orbit_derivative hd', hasDerivAt_flux_of_orbit hd', ?_⟩
  have hchain := (show HasFDerivAt G (1 - S.comp (fderiv ℝ N W)) (fluxTranslateL 0 W) by
    simpa only [hbase] using hdG).comp_hasDerivAt 0 hd'
  exact hchain.unique him

end BGK

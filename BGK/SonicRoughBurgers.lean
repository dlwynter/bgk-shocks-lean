module

public import BGK.CaptureRoughDerivative

/-! # The approximate Burgers equation before amplitude capture -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology ContDiff BoundedContinuousFunction
attribute [local irreducible] sonicSlaveSolverL fluxSonicPhysicalInverseL sonicFullSolverL

local instance (n : ℕ) : NormedAddCommGroup (CollisionMomentPaths n →L[ℝ] ScalarPath) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)

theorem sonicSlowCenterSolverL_one {n : ℕ} {m : ℝ} (hm : 0 < m) :
    sonicSlowCenterSolverL (n := n) hm 1 = sonicCenterSolverL hm := by
  ext V x
  change pathScaleL ℝ (1 : ℝ)⁻¹ (sonicCenterSolverL hm (collisionScaleL n 1 V)) x = _
  have he : collisionScaleL n 1 V = V := by funext i; ext y; simp only [collisionScaleL_apply, one_mul]
  rw [inv_one, pathScaleL_one, he]

theorem sonicCenterTransportError_eq {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (m : ℝ) (α : ScalarPath) :
    sonicCenterTransportError (n := n) κ hκ m α =
      fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m) (centerPathL α) +
        sonicEnergyCoefficient n m • energyPathL n (α * α) := by
  funext i
  simp only [sonicCenterTransportError, Pi.add_apply, Pi.smul_apply, energyPathL_apply, smul_smul]

theorem sonic_zero_center_derivative_equation {n : ℕ} {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ) (W W' : FluxPath)
    (hAW : sonicFluxPath n m + W ∈ FluxPathGaussianDomain n κ)
    (hu : FluxUniformContinuous W)
    (hd : HasDerivAt (fun s => fluxTranslateL s W) W' 0)
    (hz : fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m) (sonicFluxPath n m + W) = 0) :
    W'.1 + sonicCenterSolverL hm (amplitude (gasDimension n) m ^ 2 • sonicForcingPath n m +
      fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m) W) -
      sonicCenterSolverL hm
        (fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)) W W') = 0 := by
  let N := fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)
  let B := sonicCenterSolverL (n := n) hm
  let b := amplitude (gasDimension n) m ^ 2 • sonicForcingPath n m
  have hN : HasFDerivAt N (fderiv ℝ N W) (fluxTranslateL 0 W) := by
    simpa only [fluxTranslateL_apply, noncenterTranslateL_apply, pathTranslateL_zero] using
      ((contDiffAt_fluxPathNonlinearRemainder hκ _ _ _ hAW).differentiableAt (by simp)).hasFDerivAt
  have hdf : HasDerivAt (fun s => (fluxTranslateL s W).1) W'.1 0 := hd.fst
  have hchain : HasDerivAt
      (fun s => (fluxTranslateL s W).1 - B (b + N (fluxTranslateL s W)))
      (W'.1 - B (fderiv ℝ N W W')) 0 := by
    simpa only [Function.comp_def, Pi.sub_def, Pi.add_def, zero_add] using hdf.sub
      (B.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 b).add (hN.comp_hasDerivAt 0 hd)))
  have he (s : ℝ) : (fluxTranslateL s W).1 - B (b + N (fluxTranslateL s W)) =
      pathTranslateL ℝ s (transportPathL (-1) W.1) := by
    have ht := fullFluxPathMomentOperator_translate hκ (shockCollisionFlux n m) hAW s
    rw [map_add, fluxTranslateL_sonicFluxPath, hz, map_zero] at ht
    have hh := congrArg Prod.fst (sonic_zero_signed_equation hκ hm hA (fluxTranslateL s W) ht)
    simpa only [fluxTranslateL_apply, Prod.fst_sub, sonicSignedSolverL_apply, transportPathL_translate] using hh
  have hd' : HasDerivAt (fun s => pathTranslateL ℝ s (transportPathL (-1) W.1))
      (W'.1 - B (fderiv ℝ N W W')) 0 := by
    simpa only [Function.comp_def, zero_add, he] using hchain
  have hder := hd'.unique (hasDerivAt_resolvent_translation_orbit W.1 hu.1)
  have hc := sonicCenterSolverL_equation hκ hm hA W
  rw [hz, map_zero] at hc
  change W'.1 + B (b + N W) - B (fderiv ℝ N W W') = 0
  calc
    _ = (W'.1 - B (fderiv ℝ N W W')) + B (b + N W) := by abel
    _ = _ := by rw [hder]; exact hc.symm

theorem sonicCenterSolverL_forcing {n : ℕ} {m : ℝ} (hm : 0 < m) :
    sonicCenterSolverL (n := n) hm (amplitude (gasDimension n) m ^ 2 • sonicForcingPath n m) =
      weakBurgersSpeed (gasDimension n) m •
        BoundedContinuousFunction.const ℝ (amplitude (gasDimension n) m ^ 2) := by
  have he : sonicForcingPath n m = energyPathL n (BoundedContinuousFunction.const ℝ (sonicEnergyCoefficient n m)) := by
    funext i; ext x
    change sonicEnergyCoefficient n m * collisionEnergyVector n i = collisionEnergyVector n i * sonicEnergyCoefficient n m
    ring
  rw [map_smul, he, sonicCenterSolverL_energy_const]
  ext x
  simp only [smul_apply, BoundedContinuousFunction.const_apply, smul_eq_mul,
    weakBurgersSpeed, sonicEnergyCoefficient, div_eq_mul_inv]
  ring

theorem sonic_zero_burgers_error_identity {n : ℕ} {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (W W' : FluxPath)
    (he : W'.1 + sonicCenterSolverL hm (amplitude (gasDimension n) m ^ 2 • sonicForcingPath n m +
      fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m) W) -
      sonicCenterSolverL hm
        (fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)) W W') = 0) :
    let N := fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)
    W'.1 + weakBurgersSpeed (gasDimension n) m •
      (BoundedContinuousFunction.const ℝ (amplitude (gasDimension n) m ^ 2) - W.1 * W.1) =
      sonicEnergyCoefficient n m • (sonicCenterSolverL hm (energyPathL n (W.1 * W.1)) -
        (weakDiffusion (gasDimension n) m)⁻¹ • (W.1 * W.1)) -
      sonicCenterSolverL hm (sonicCenterTransportError κ hκ m W.1 + (N W - N (centerPathL W.1))) +
      sonicCenterSolverL hm (fderiv ℝ N W W') := by
  dsimp only
  rw [sonicCenterTransportError_eq, map_add, map_add, map_sub, map_smul]
  have hcoef : weakBurgersSpeed (gasDimension n) m =
      sonicEnergyCoefficient n m * (weakDiffusion (gasDimension n) m)⁻¹ := by
    simp only [weakBurgersSpeed, sonicEnergyCoefficient, div_eq_mul_inv]
  have hh : W'.1 + (weakBurgersSpeed (gasDimension n) m •
      BoundedContinuousFunction.const ℝ (amplitude (gasDimension n) m ^ 2) +
      sonicCenterSolverL hm (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m) W)) -
      sonicCenterSolverL hm (fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)) W W') = 0 := by
    simpa only [map_add, sonicCenterSolverL_forcing] using he
  rw [smul_sub, smul_sub, smul_smul, ← hcoef]
  linear_combination hh

/-- A quantitative estimate retaining both noncenter and spatial errors.
The uniform analytic inputs are supplied by the subsequent theorem. -/
theorem sonic_zero_burgers_error_bound {n : ℕ} {κ m B C T E : ℝ}
    (hκ : 0 < κ) (hm : 0 < m) (W W' : FluxPath)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hT : 0 ≤ T) (hE : 0 ≤ E)
    (hcoef : |sonicEnergyCoefficient n m| ≤ E)
    (hBN : ‖sonicCenterSolverL (n := n) hm‖ ≤ B)
    (hDN : ‖fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)) W‖ ≤ C * ‖W‖)
    (hNC : ‖fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m) W -
      fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m) (centerPathL W.1)‖ ≤ C * ‖W‖ * ‖W.2‖)
    (hTr : ‖sonicCenterTransportError (n := n) κ hκ m W.1‖ ≤ T * ‖W.1‖ * ‖W'.1‖)
    (hEn : ‖sonicCenterSolverL hm (energyPathL n (W.1 * W.1)) -
      (weakDiffusion (gasDimension n) m)⁻¹ • (W.1 * W.1)‖ ≤ 2 * B * ‖W.1‖ * ‖W'.1‖)
    (he : W'.1 + sonicCenterSolverL hm (amplitude (gasDimension n) m ^ 2 • sonicForcingPath n m +
      fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m) W) -
      sonicCenterSolverL hm
        (fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)) W W') = 0) :
    ‖W'.1 + weakBurgersSpeed (gasDimension n) m •
      (BoundedContinuousFunction.const ℝ (amplitude (gasDimension n) m ^ 2) - W.1 * W.1)‖ ≤
      (2 * E * B + B * T + B * C) * (‖W‖ * ‖W.2‖ + ‖W‖ * ‖W'‖) := by
  rw [sonic_zero_burgers_error_identity hκ hm W W' he]
  let N := fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)
  have h1 : ‖sonicEnergyCoefficient n m • (sonicCenterSolverL hm (energyPathL n (W.1 * W.1)) -
      (weakDiffusion (gasDimension n) m)⁻¹ • (W.1 * W.1))‖ ≤ 2 * E * B * ‖W‖ * ‖W'‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ E * (2 * B * ‖W.1‖ * ‖W'.1‖) := mul_le_mul hcoef hEn (norm_nonneg _) hE
      _ ≤ E * (2 * B * ‖W‖ * ‖W'‖) := by gcongr <;> exact norm_fst_le _
      _ = _ := by ring
  have h2 : ‖sonicCenterSolverL hm (sonicCenterTransportError κ hκ m W.1 + (N W - N (centerPathL W.1)))‖ ≤
      B * T * ‖W‖ * ‖W'‖ + B * C * ‖W‖ * ‖W.2‖ := by
    calc
      _ ≤ B * ‖sonicCenterTransportError κ hκ m W.1 + (N W - N (centerPathL W.1))‖ :=
        (sonicCenterSolverL hm).le_of_opNorm_le hBN _
      _ ≤ B * (T * ‖W.1‖ * ‖W'.1‖ + C * ‖W‖ * ‖W.2‖) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hTr hNC)) hB
      _ ≤ B * (T * ‖W‖ * ‖W'‖ + C * ‖W‖ * ‖W.2‖) := by gcongr <;> exact norm_fst_le _
      _ = _ := by ring
  have h3 : ‖sonicCenterSolverL hm (fderiv ℝ N W W')‖ ≤ B * C * ‖W‖ * ‖W'‖ := by
    calc
      _ ≤ B * ‖fderiv ℝ N W W'‖ := (sonicCenterSolverL hm).le_of_opNorm_le hBN _
      _ ≤ B * (C * ‖W‖ * ‖W'‖) :=
        mul_le_mul_of_nonneg_left ((fderiv ℝ N W).le_of_opNorm_le hDN _) hB
      _ = _ := by ring
  apply ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
  have hh := add_le_add (add_le_add h1 h2) h3
  apply hh.trans
  have hp : 0 ≤ (2 * E * B + B * T) * (‖W‖ * ‖W.2‖) := by positivity
  nlinarith

end BGK

module

public import BGK.FluxSourceSpatial

/-! # The actual center remainder and its C1 small transport error

The exact Euler quadratic is subtracted before estimating transport.
The remaining source has spatial slope of order ||α|| ||α'||. No
quadratic Fourier approximation or assumed Gaussian domination is used.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology ContDiff BoundedContinuousFunction

local instance (n : ℕ) : NormedAddCommGroup (FluxPath →L[ℝ] GaussianSourceSpace n) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
local instance (n : ℕ) : NormedSpace ℝ (FluxPath →L[ℝ] GaussianSourceSpace n) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)

def centerPathL : ScalarPath →L[ℝ] FluxPath :=
  (ContinuousLinearMap.id ℝ ScalarPath).prod (0 : ScalarPath →L[ℝ] NoncenterPath)

@[simp] theorem centerPathL_apply (α : ScalarPath) : centerPathL α = (α, 0) := rfl

@[simp] theorem norm_centerPathL_apply (α : ScalarPath) : ‖centerPathL α‖ = ‖α‖ := by
  simp only [centerPathL_apply, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg α)]

def fullGaussianFluxErrorL {n : ℕ} (κ : ℝ) (hκ : 0 < κ) :
    GaussianSourceSpace n →L[ℝ] CollisionMomentPaths n :=
  ContinuousLinearMap.pi fun i => gaussianBGKMomentL κ hκ (collisionMomentIndex i) -
    gaussianConservativeFluxL κ hκ (collisionMomentIndex i)

def fullGaussianEulerErrorL {n : ℕ} (κ : ℝ) (hκ : 0 < κ) :
    GaussianSourceSpace n →L[ℝ] CollisionMomentPaths n :=
  ContinuousLinearMap.pi fun i => gaussianEulerErrorL κ hκ (collisionMomentIndex i)

theorem fullGaussianFluxErrorL_eq {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (F G : GaussianSourceSpace n)
    (hD : ∀ x ξ, HasDerivAt (fun y => F (y, ξ)) (G (x, ξ)) x) :
    fullGaussianFluxErrorL (n := n) κ hκ F = -fullGaussianEulerErrorL (n := n) κ hκ G := by
  funext i
  exact gaussianBGKMomentL_sub_flux hκ (collisionMomentIndex i) F G hD

/-- The actual nonlinear kinetic remainder plus its known Euler quadratic. -/
def sonicCenterTransportError {n : ℕ} (κ : ℝ) (hκ : 0 < κ) (m : ℝ) (α : ScalarPath) :
    CollisionMomentPaths n :=
  fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m) (centerPathL α) +
    fun i => (sonicEnergyCoefficient n m * collisionEnergyVector n i) • (α * α)

theorem sonicCenterTransportError_source {n : ℕ} {m κ : ℝ} (hκ : 0 < κ)
    (hm : m ≠ 0) (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ)
    {α : ScalarPath} (hα : sonicFluxPath n m + centerPathL α ∈ FluxPathGaussianDomain n κ) :
    sonicCenterTransportError (n := n) κ hκ m α = fullGaussianFluxErrorL (n := n) κ hκ
      (fluxPathSourceRemainder (n := n) κ hκ (sonicFluxPath n m) (centerPathL α)) := by
  funext i
  apply BoundedContinuousFunction.ext
  intro x
  change fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m) (centerPathL α) i x +
    (sonicEnergyCoefficient n m * collisionEnergyVector n i) * (α x * α x) =
      gaussianBGKMomentL κ hκ (collisionMomentIndex i) _ x -
        gaussianConservativeFluxL κ hκ (collisionMomentIndex i) _ x
  rw [fluxPathNonlinearRemainder_source hκ _ hA, centerPathL_apply,
    gaussianConservativeFluxL_sourceRemainder_center hκ hm hA α hα]
  ring

/-- Derivative of the actual center error, obtained by differentiating its
proved source identity in the physical open set. -/
theorem hasFDerivAt_sonicCenterTransportError {n : ℕ} {m κ : ℝ} (hκ : 0 < κ)
    (hm : m ≠ 0) (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ)
    {α : ScalarPath} (hα : sonicFluxPath n m + centerPathL α ∈ FluxPathGaussianDomain n κ) :
    HasFDerivAt (sonicCenterTransportError (n := n) κ hκ m)
      ((fullGaussianFluxErrorL (n := n) κ hκ).comp
        ((fderiv ℝ (fluxPathSourceRemainder (n := n) κ hκ (sonicFluxPath n m)) (centerPathL α)).comp centerPathL)) α := by
  have hf := (fullGaussianFluxErrorL (n := n) κ hκ).hasFDerivAt.comp α
    (((contDiffAt_fluxPathSourceRemainder hκ _ hα).differentiableAt (by simp)).hasFDerivAt.comp α
      centerPathL.hasFDerivAt)
  apply hf.congr_of_eventuallyEq
  have hn : ∀ᶠ β : ScalarPath in 𝓝 α, sonicFluxPath n m + centerPathL β ∈ FluxPathGaussianDomain n κ :=
    (continuous_const.add centerPathL.continuous).continuousAt.preimage_mem_nhds
      ((isOpen_fluxPathGaussianDomain n κ).mem_nhds hα)
  filter_upwards [hn] with β hβ
  exact sonicCenterTransportError_source hκ hm hA hβ

theorem sonicCenterTransportError_eq_slope {n : ℕ} {m κ : ℝ} (hκ : 0 < κ)
    (hm : m ≠ 0) (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ)
    {α : ScalarPath} (hα : sonicFluxPath n m + centerPathL α ∈ FluxPathGaussianDomain n κ)
    (α' : ScalarPath) (hd : ∀ x, HasDerivAt α (α' x) x) (hu : UniformContinuous α') :
    sonicCenterTransportError (n := n) κ hκ m α = -fullGaussianEulerErrorL (n := n) κ hκ
      (fderiv ℝ (fluxPathSourceRemainder (n := n) κ hκ (sonicFluxPath n m)) (centerPathL α) (centerPathL α')) := by
  rw [sonicCenterTransportError_source hκ hm hA hα]
  exact fullGaussianFluxErrorL_eq hκ _ _
    (hasDerivAt_fluxPathSourceRemainder_spatial hκ hA hα (hasDerivAt_centerTranslate_zero α α' hd hu))

theorem fderiv_sonicCenterTransportError_eq_slope {n : ℕ} {m κ : ℝ} (hκ : 0 < κ)
    (hm : m ≠ 0) (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ)
    {α : ScalarPath} (hα : sonicFluxPath n m + centerPathL α ∈ FluxPathGaussianDomain n κ)
    (α' v v' : ScalarPath) (hdα : ∀ x, HasDerivAt α (α' x) x) (huα : UniformContinuous α')
    (hdv : ∀ x, HasDerivAt v (v' x) x) (huv : UniformContinuous v') :
    fderiv ℝ (sonicCenterTransportError (n := n) κ hκ m) α v = -fullGaussianEulerErrorL (n := n) κ hκ
      (fderiv ℝ (fluxPathSourceRemainder (n := n) κ hκ (sonicFluxPath n m)) (centerPathL α) (centerPathL v') +
        fderiv ℝ (fderiv ℝ (fluxPathSourceRemainder (n := n) κ hκ (sonicFluxPath n m)))
          (centerPathL α) (centerPathL α') (centerPathL v)) := by
  rw [(hasFDerivAt_sonicCenterTransportError hκ hm hA hα).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact fullGaussianFluxErrorL_eq hκ _ _
    (hasDerivAt_fderiv_fluxPathSourceRemainder_spatial hκ hA hα
      (hasDerivAt_centerTranslate_zero α α' hdα huα) (hasDerivAt_centerTranslate_zero v v' hdv huv))

/-- Actual uniform C1 control of the center transport error and its total
derivative. The positive interval, radius and constants are all proved. -/
theorem exists_uniform_sonicCenterTransportError_bounds (n : ℕ) {κ : ℝ} (hκ : 0 < κ)
    (hA₀ : sonicFluxPath n (upstreamSpeed n 1) ∈ FluxPathGaussianDomain n κ) :
    ∃ δ r C : ℝ, 0 < δ ∧ 0 < r ∧ 0 < C ∧
      ∀ m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ),
        sonicFluxPath n m ∈ FluxPathGaussianDomain n κ ∧
        ∀ α α' : ScalarPath, ‖α‖ < r →
          (∀ x, HasDerivAt α (α' x) x) → UniformContinuous α' →
          sonicFluxPath n m + centerPathL α ∈ FluxPathGaussianDomain n κ ∧
          ‖sonicCenterTransportError (n := n) κ hκ m α‖ ≤ C * ‖α‖ * ‖α'‖ ∧
          ∀ v v' : ScalarPath, (∀ x, HasDerivAt v (v' x) x) → UniformContinuous v' →
            ‖fderiv ℝ (sonicCenterTransportError (n := n) κ hκ m) α v‖ ≤
              C * (‖α‖ * ‖v'‖ + ‖α'‖ * ‖v‖) := by
  obtain ⟨δ, r, C, hδ, hr, hC, hs⟩ := exists_sonic_fixed_chart_source_bounds n hκ hA₀
  let L := fullGaussianEulerErrorL (n := n) κ hκ
  let B := ‖L‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hLB : ‖L‖ ≤ B := le_add_of_nonneg_right zero_le_one
  refine ⟨δ, r, B * C, hδ, hr, mul_pos hB hC, fun m hm => ?_⟩
  have hmpos : 0 < m := (upstreamSpeed_sonic n).1.trans_le hm.1
  obtain ⟨hA, hb⟩ := hs m hm
  refine ⟨hA, fun α α' hα hd hu => ?_⟩
  obtain ⟨hαG, _, _, hDN, hDDN⟩ := hb (centerPathL α) (by simpa using hα)
  let f := fluxPathSourceRemainder (n := n) κ hκ (sonicFluxPath n m)
  have hfirst (β : ScalarPath) : ‖fderiv ℝ f (centerPathL α) (centerPathL β)‖ ≤ C * ‖α‖ * ‖β‖ := by
    simpa only [norm_centerPathL_apply] using
      (fderiv ℝ f (centerPathL α)).le_of_opNorm_le hDN (centerPathL β)
  refine ⟨hαG, ?_, ?_⟩
  · rw [sonicCenterTransportError_eq_slope hκ hmpos.ne' hA hαG α' hd hu, norm_neg]
    calc
      _ ≤ B * ‖fderiv ℝ f (centerPathL α) (centerPathL α')‖ := L.le_of_opNorm_le hLB _
      _ ≤ B * (C * ‖α‖ * ‖α'‖) := mul_le_mul_of_nonneg_left (hfirst α') hB.le
      _ = _ := by ring
  · intro v v' hdv huv
    rw [fderiv_sonicCenterTransportError_eq_slope hκ hmpos.ne' hA hαG α' v v' hd hu hdv huv, norm_neg]
    have hsecond : ‖fderiv ℝ (fderiv ℝ f) (centerPathL α) (centerPathL α') (centerPathL v)‖ ≤
        C * ‖α'‖ * ‖v‖ := by
      calc
        _ ≤ ‖fderiv ℝ (fderiv ℝ f) (centerPathL α) (centerPathL α')‖ * ‖centerPathL v‖ :=
          (fderiv ℝ (fderiv ℝ f) (centerPathL α) (centerPathL α')).le_opNorm _
        _ ≤ (C * ‖centerPathL α'‖) * ‖centerPathL v‖ :=
          mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ f) (centerPathL α)).le_of_opNorm_le hDDN _) (norm_nonneg _)
        _ = _ := by rw [norm_centerPathL_apply, norm_centerPathL_apply]
    calc
      _ ≤ B * ‖fderiv ℝ f (centerPathL α) (centerPathL v') +
        fderiv ℝ (fderiv ℝ f) (centerPathL α) (centerPathL α') (centerPathL v)‖ := L.le_of_opNorm_le hLB _
      _ ≤ B * (C * ‖α‖ * ‖v'‖ + C * ‖α'‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hfirst v') hsecond)) hB.le
      _ = _ := by ring

end BGK

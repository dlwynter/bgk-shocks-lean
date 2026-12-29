module

public import BGK.FluxPathEndpoints
public import BGK.GaussianTransportError

/-! # The actual flux-chart Gaussian source and its nonlinear remainder -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology ContDiff BoundedContinuousFunction

def fluxPathSource {n : ℕ} (κ : ℝ) (hκ : 0 < κ) (A : FluxPath) : GaussianSourceSpace n :=
  naturalSource κ hκ (fluxNaturalPath n A)

theorem contDiffAt_fluxPathSource {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {A : FluxPath} (hA : A ∈ FluxPathGaussianDomain n κ) :
    ContDiffAt ℝ ∞ (fluxPathSource (n := n) κ hκ) A :=
  ((contDiffOn_naturalSource hκ).contDiffAt ((isOpen_naturalPathInterior κ).mem_nhds hA.2)).comp A
    (contDiffAt_fluxNaturalPath n hA.1)

def fluxPathSourceRemainder {n : ℕ} (κ : ℝ) (hκ : 0 < κ) (A W : FluxPath) : GaussianSourceSpace n :=
  fluxPathSource κ hκ (A + W) - fluxPathSource κ hκ A -
    fderiv ℝ (fluxPathSource (n := n) κ hκ) A W

theorem hasFDerivAt_fluxPathSourceRemainder {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (A : FluxPath)
    {W : FluxPath} (hW : A + W ∈ FluxPathGaussianDomain n κ) :
    HasFDerivAt (fluxPathSourceRemainder (n := n) κ hκ A)
      (fderiv ℝ (fluxPathSource κ hκ) (A + W) - fderiv ℝ (fluxPathSource κ hκ) A) W := by
  have hF := (contDiffAt_fluxPathSource hκ hW).differentiableAt (by simp)
  convert ((hF.hasFDerivAt.comp W ((hasFDerivAt_id W).const_add A)).sub_const
    (fluxPathSource κ hκ A)).sub (fderiv ℝ (fluxPathSource (n := n) κ hκ) A).hasFDerivAt using 1
  · rfl
  · ext V z <;> rfl

theorem contDiffAt_fluxPathSourceRemainder {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (A : FluxPath)
    {W : FluxPath} (hW : A + W ∈ FluxPathGaussianDomain n κ) :
    ContDiffAt ℝ ∞ (fluxPathSourceRemainder (n := n) κ hκ A) W :=
  (((contDiffAt_fluxPathSource hκ hW).comp W
    (contDiffAt_const.add contDiffAt_id)).sub contDiffAt_const).sub
      (fderiv ℝ (fluxPathSource (n := n) κ hκ) A).contDiff.contDiffAt

theorem fderiv_fullFluxPathMomentOperator_source {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) {A : FluxPath} (hA : A ∈ FluxPathGaussianDomain n κ)
    (W : FluxPath) (i : CollisionIndex n) :
    fderiv ℝ (fullFluxPathMomentOperator κ hκ J) A W i =
      gaussianBGKMomentL κ hκ (collisionMomentIndex i) (fderiv ℝ (fluxPathSource κ hκ) A W) := by
  have hF : HasFDerivAt (fullFluxPathMomentOperator κ hκ J)
      (ContinuousLinearMap.pi fun i => (gaussianBGKMomentL κ hκ (collisionMomentIndex i)).comp
        (fderiv ℝ (fluxPathSource κ hκ) A)) A := by
    apply hasFDerivAt_pi.mpr
    intro i
    exact ((gaussianBGKMomentL κ hκ (collisionMomentIndex i)).hasFDerivAt.comp A
      ((contDiffAt_fluxPathSource hκ hA).differentiableAt (by simp)).hasFDerivAt).sub_const _
  rw [hF.fderiv]
  rfl

/-- The actual nonlinear BGK remainder is the Gaussian moment of the source remainder. -/
theorem fluxPathNonlinearRemainder_source {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) {A : FluxPath} (hA : A ∈ FluxPathGaussianDomain n κ)
    (W : FluxPath) (i : CollisionIndex n) :
    fluxPathNonlinearRemainder κ hκ J A W i =
      gaussianBGKMomentL κ hκ (collisionMomentIndex i) (fluxPathSourceRemainder κ hκ A W) := by
  change fullFluxPathMomentOperator κ hκ J (A + W) i - fullFluxPathMomentOperator κ hκ J A i -
    fderiv ℝ (fullFluxPathMomentOperator κ hκ J) A W i = _
  rw [fderiv_fullFluxPathMomentOperator_source hκ J hA]
  unfold fluxPathSourceRemainder
  rw [map_sub, map_sub]
  change (_ - BoundedContinuousFunction.const ℝ (J i)) -
    (_ - BoundedContinuousFunction.const ℝ (J i)) - _ = _
  dsimp only [naturalMomentMap, fluxPathSource, fluxNaturalPath]
  abel

theorem gaussianConservativeFluxL_fluxPathSource {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {A : FluxPath} (hA : A ∈ FluxPathGaussianDomain n κ) (i : CollisionIndex n) (x : ℝ) :
    gaussianConservativeFluxL κ hκ (collisionMomentIndex i) (fluxPathSource κ hκ A) x =
      fluxChartCollisionFlux n (A.1 x) (A.2.1 x) (A.2.2 x) i := by
  rw [gaussianConservativeFluxL_apply]
  have he : gaussianProfile κ (fluxPathSource κ hκ A) x =
      naturalMaxwellian (fluxNaturalState n (fluxEvaluationL x A)) := by
    funext ξ
    rw [fluxPathSource, gaussianProfile_naturalSource hκ (naturalPathInterior_valid hA.2),
      fluxNaturalPath_eq_state hA.1]
  rw [he]
  have hy := positiveScalarPath_pos hA.1.1 x
  have ht : 0 < A.2.2 x * A.1 x - A.2.1 x ^ 2 * A.1 x ^ 2 := positiveScalarPath_pos hA.1.2 x
  have hp : A.2.1 x ^ 2 * A.1 x < A.2.2 x := by
    have hh : 0 < (A.2.2 x - A.2.1 x ^ 2 * A.1 x) * A.1 x := by nlinarith
    exact sub_pos.mp ((mul_pos_iff_of_pos_right hy).mp hh)
  exact kineticFlux_fluxNaturalState hy hp i

/-- The Euler derivative annihilates every bounded, spatially varying center direction. -/
theorem gaussianConservativeFluxL_fderiv_source_center {n : ℕ} {m κ : ℝ} (hκ : 0 < κ)
    (hm : m ≠ 0) (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ)
    (α : ScalarPath) (i : CollisionIndex n) :
    gaussianConservativeFluxL κ hκ (collisionMomentIndex i)
      (fderiv ℝ (fluxPathSource κ hκ) (sonicFluxPath n m) (α, 0)) = 0 := by
  let A := sonicFluxPath n m
  let L := gaussianConservativeFluxL κ hκ (collisionMomentIndex i)
  let W : FluxPath := (α, 0)
  have hshift : HasDerivAt (fun t : ℝ => A + t • W) W 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const W).const_add A
  have hs : HasFDerivAt (fluxPathSource (n := n) κ hκ)
      (fderiv ℝ (fluxPathSource κ hκ) A) (A + (0 : ℝ) • W) := by
    simpa using ((contDiffAt_fluxPathSource hκ hA).differentiableAt (by simp)).hasFDerivAt
  have hD := L.hasFDerivAt.comp_hasDerivAt 0 (hs.comp_hasDerivAt 0 hshift)
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, A + t • W ∈ FluxPathGaussianDomain n κ :=
    hshift.continuousAt.preimage_mem_nhds ((isOpen_fluxPathGaussianDomain n κ).mem_nhds (by simpa using hA))
  apply BoundedContinuousFunction.ext
  intro x
  have hDx := (BoundedContinuousFunction.evalCLM ℝ x (β := ℝ)).hasFDerivAt.comp_hasDerivAt 0 hD
  have hp : HasDerivAt (fun t : ℝ => L (fluxPathSource κ hκ A) x +
      (-(sonicEnergyCoefficient n m * (t * α x) ^ 2)) * collisionEnergyVector n i) 0 0 := by
    convert ((((hasDerivAt_id (0 : ℝ)).mul_const (α x)).pow 2).const_mul
      (sonicEnergyCoefficient n m)).neg.mul_const (collisionEnergyVector n i) |>.const_add
        (L (fluxPathSource κ hκ A) x) using 1 <;> simp
  have heq : (fun t : ℝ => L (fluxPathSource κ hκ (A + t • W)) x) =ᶠ[𝓝 0]
      (fun t : ℝ => L (fluxPathSource κ hκ A) x +
        (-(sonicEnergyCoefficient n m * (t * α x) ^ 2)) * collisionEnergyVector n i) := by
    filter_upwards [hnear] with t ht
    dsimp only [L]
    rw [gaussianConservativeFluxL_fluxPathSource hκ ht,
      gaussianConservativeFluxL_fluxPathSource hκ hA]
    change fluxChartCollisionFlux n (sonicVolume (gasDimension n) m + t * α x)
      (m + t * 0) (momentumFlux m + t * 0) i = _
    simp only [mul_zero, add_zero]
    exact (sub_eq_iff_eq_add.mp (fluxChartCollisionFlux_center_difference hm (t * α x) i)).trans (add_comm _ _)
  exact hDx.unique (hp.congr_of_eventuallyEq heq)

/-- Exact Euler center quadratic for arbitrary bounded center paths. -/
theorem gaussianConservativeFluxL_sourceRemainder_center {n : ℕ} {m κ : ℝ} (hκ : 0 < κ)
    (hm : m ≠ 0) (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ)
    (α : ScalarPath) (hα : sonicFluxPath n m + (α, 0) ∈ FluxPathGaussianDomain n κ)
    (i : CollisionIndex n) (x : ℝ) :
    gaussianConservativeFluxL κ hκ (collisionMomentIndex i)
      (fluxPathSourceRemainder κ hκ (sonicFluxPath n m) (α, 0)) x =
        -(sonicEnergyCoefficient n m * α x ^ 2) * collisionEnergyVector n i := by
  unfold fluxPathSourceRemainder
  rw [map_sub, map_sub, gaussianConservativeFluxL_fderiv_source_center hκ hm hA,
    sub_zero, sub_apply, gaussianConservativeFluxL_fluxPathSource hκ hα,
    gaussianConservativeFluxL_fluxPathSource hκ hA]
  simpa only [sonicFluxPath, constantFluxPath, Prod.fst_add, Prod.snd_add,
    Prod.fst_zero, Prod.snd_zero, add_apply, zero_apply, add_zero,
    BoundedContinuousFunction.const_apply] using fluxChartCollisionFlux_center_difference hm (α x) i

end BGK

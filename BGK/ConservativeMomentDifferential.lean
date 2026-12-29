module

public import BGK.ConservativeEndpointInverse
public import BGK.GaussianLocalizedCompactness

/-! # The actual conservative BGK derivative is transport minus identity -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter MeasureTheory
open scoped Topology ContDiff ZeroAtInfty BoundedContinuousFunction

def gaussianLongitudinalMomentL {n : ℕ} (κ : ℝ) (hκ : 0 < κ) :
    GaussianSourceSpace n →L[ℝ] FluxPath :=
  (gaussianConservativeMomentL κ hκ .mass).prod
    ((gaussianConservativeMomentL κ hκ (.momentum 0)).prod
      (gaussianConservativeMomentL κ hκ .energy))

def gaussianLongitudinalTransportL {n : ℕ} (κ : ℝ) (hκ : 0 < κ) :
    GaussianSourceSpace n →L[ℝ] FluxPath :=
  let T (i : MomentIndex n) :=
    (gaussianConservativeFluxL κ hκ i + gaussianConservativeMomentL κ hκ i).comp
      (gaussianTransportL n)
  (T .mass).prod ((T (.momentum 0)).prod (T .energy))

def conservativePathSource {n : ℕ} (κ : ℝ) (hκ : 0 < κ) (U : FluxPath) :
    GaussianSourceSpace n := fluxPathSource κ hκ (conservativeFluxPath (gasDimension n) U)

theorem gaussianProfile_fluxPathSource {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {A : FluxPath} (hA : A ∈ FluxPathGaussianDomain n κ) (x : ℝ) :
    gaussianProfile κ (fluxPathSource κ hκ A) x =
      fluxChartMaxwellian n (A.1 x) (A.2.1 x) (A.2.2 x) := by
  funext ξ
  rw [fluxPathSource, gaussianProfile_naturalSource hκ (naturalPathInterior_valid hA.2),
    fluxNaturalPath_eq_state hA.1]
  exact naturalMaxwellian_physicalToNatural (one_div_pos.mpr (positiveScalarPath_pos hA.1.1 x))
    (positiveScalarPath_pos hA.1.2 x) _ ξ

/-- The conservative coordinates are exactly the three Gaussian source moments. -/
theorem gaussianLongitudinalMomentL_fluxPathSource {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {A : FluxPath} (hA : A ∈ FluxPathGaussianDomain n κ) :
    gaussianLongitudinalMomentL (n := n) κ hκ (fluxPathSource κ hκ A) =
      fluxConservativePath (gasDimension n) A := by
  have he (x : ℝ) : fluxEvaluationL x (gaussianLongitudinalMomentL (n := n) κ hκ (fluxPathSource κ hκ A)) =
      fluxEvaluationL x (fluxConservativePath (gasDimension n) A) := by
    have hy := positiveScalarPath_pos hA.1.1 x
    have ht : 0 < A.2.2 x * A.1 x - A.2.1 x ^ 2 * A.1 x ^ 2 := positiveScalarPath_pos hA.1.2 x
    have hp : A.2.1 x ^ 2 * A.1 x < A.2.2 x := by
      have hh : 0 < (A.2.2 x - A.2.1 x ^ 2 * A.1 x) * A.1 x := by nlinarith
      exact sub_pos.mp ((mul_pos_iff_of_pos_right hy).mp hh)
    change (gaussianConservativeMomentL κ hκ .mass _ x,
      (gaussianConservativeMomentL κ hκ (.momentum 0) _ x,
        gaussianConservativeMomentL κ hκ .energy _ x)) = _
    simp only [gaussianConservativeMomentL_apply, gaussianProfile_fluxPathSource hκ hA]
    rw [show fluxEvaluationL x (fluxConservativePath (gasDimension n) A) =
      (1 / A.1 x, (A.2.1 x, fluxChartEnergy (gasDimension n) (A.1 x) (A.2.1 x) (A.2.2 x))) from
        fluxConservativePath_apply _ hA.1 x]
    apply Prod.ext
    · exact (kineticMoment_mass _).trans (fluxChartMaxwellian_density hy hp)
    · exact Prod.ext (fluxChartMaxwellian_mass_flux hy hp) (fluxChartMaxwellian_energy hy hp)
  apply Prod.ext
  · apply BoundedContinuousFunction.ext; intro x; exact congrArg Prod.fst (he x)
  · apply Prod.ext
    · apply BoundedContinuousFunction.ext; intro x; exact congrArg (fun a : FluxState => a.2.1) (he x)
    · apply BoundedContinuousFunction.ext; intro x; exact congrArg (fun a : FluxState => a.2.2) (he x)

theorem contDiffAt_conservativePathSource {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {U : FluxPath} (hU : U.1 ∈ PositiveScalarPaths)
    (hA : conservativeFluxPath (gasDimension n) U ∈ FluxPathGaussianDomain n κ) :
    ContDiffAt ℝ ∞ (conservativePathSource (n := n) κ hκ) U :=
  (contDiffAt_fluxPathSource hκ hA).comp U (contDiffAt_conservativeFluxPath _ hU)

theorem gaussianLongitudinalMomentL_conservativePathSource {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {U : FluxPath} (hU : U.1 ∈ PositiveScalarPaths)
    (hA : conservativeFluxPath (gasDimension n) U ∈ FluxPathGaussianDomain n κ) :
    gaussianLongitudinalMomentL (n := n) κ hκ (conservativePathSource (n := n) κ hκ U) = U := by
  rw [conservativePathSource, gaussianLongitudinalMomentL_fluxPathSource hκ hA,
    conservativeFluxPath_right_inverse (lt_of_lt_of_le zero_lt_one (gasDimension_ge_one n)).ne' hU]

theorem gaussianLongitudinalMomentL_fderiv_conservativePathSource {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {U : FluxPath} (hU : U.1 ∈ PositiveScalarPaths)
    (hA : conservativeFluxPath (gasDimension n) U ∈ FluxPathGaussianDomain n κ) :
    (gaussianLongitudinalMomentL (n := n) κ hκ).comp (fderiv ℝ (conservativePathSource (n := n) κ hκ) U) =
      ContinuousLinearMap.id ℝ FluxPath := by
  have hD := (gaussianLongitudinalMomentL (n := n) κ hκ).hasFDerivAt.comp U
    ((contDiffAt_conservativePathSource hκ hU hA).differentiableAt (by simp)).hasFDerivAt
  have he : (fun V : FluxPath => V) =ᶠ[𝓝 U]
      (fun V => gaussianLongitudinalMomentL (n := n) κ hκ (conservativePathSource (n := n) κ hκ V)) := by
    have hb := (contDiffAt_conservativeFluxPath (gasDimension n) hU).continuousAt.eventually
      ((isOpen_fluxPathGaussianDomain n κ).mem_nhds hA)
    filter_upwards [(isOpen_positiveScalarPaths.preimage continuous_fst).mem_nhds hU, hb] with V hV hB
    exact (gaussianLongitudinalMomentL_conservativePathSource hκ hV hB).symm
  exact (hD.congr_of_eventuallyEq he).unique (hasFDerivAt_id U)

theorem fderiv_fullConservativePathMomentOperator_source {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) {U : FluxPath} (hU : U.1 ∈ PositiveScalarPaths)
    (hA : conservativeFluxPath (gasDimension n) U ∈ FluxPathGaussianDomain n κ)
    (W : FluxPath) (i : CollisionIndex n) :
    fderiv ℝ (fullConservativePathMomentOperator κ hκ J) U W i =
      gaussianBGKMomentL κ hκ (collisionMomentIndex i) (fderiv ℝ (conservativePathSource (n := n) κ hκ) U W) := by
  have hS := ((contDiffAt_fluxPathSource hκ hA).differentiableAt (by simp)).hasFDerivAt.comp U
    ((contDiffAt_conservativeFluxPath (gasDimension n) hU).differentiableAt (by simp)).hasFDerivAt
  rw [fderiv_fullConservativePathMomentOperator hκ J hU hA,
    ContinuousLinearMap.comp_apply, fderiv_fullFluxPathMomentOperator_source hκ J hA]
  change _ = gaussianBGKMomentL κ hκ (collisionMomentIndex i)
    (fderiv ℝ (fluxPathSource κ hκ ∘ conservativeFluxPath (gasDimension n)) U W)
  rw [hS.fderiv]
  rfl

/-- Exact identity on arbitrary bounded continuous perturbations. The only
local term is minus the identity; no spatial differentiability is needed. -/
theorem conservativeMomentDerivative_transport_sub_id {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) {U : FluxPath} (hU : U.1 ∈ PositiveScalarPaths)
    (hA : conservativeFluxPath (gasDimension n) U ∈ FluxPathGaussianDomain n κ) :
    (longitudinalMomentPathL n).comp (fderiv ℝ (fullConservativePathMomentOperator κ hκ J) U) =
      (gaussianLongitudinalTransportL (n := n) κ hκ).comp (fderiv ℝ (conservativePathSource (n := n) κ hκ) U) -
        ContinuousLinearMap.id ℝ FluxPath := by
  rw [← gaussianLongitudinalMomentL_fderiv_conservativePathSource hκ hU hA]
  apply ContinuousLinearMap.ext
  intro W
  apply Prod.ext
  · exact fderiv_fullConservativePathMomentOperator_source hκ J hU hA W none
  · apply Prod.ext
    · exact fderiv_fullConservativePathMomentOperator_source hκ J hU hA W (some (some 0))
    · exact fderiv_fullConservativePathMomentOperator_source hκ J hU hA W (some none)

end BGK

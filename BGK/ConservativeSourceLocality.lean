module

public import BGK.BorderedDerivativeTransport
public import BGK.GaussianCommutatorCompactness

/-! # Pointwise locality of the actual conservative Maxwellian derivative -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction

@[simp] theorem fluxEvaluationL_constantFluxPathL (b : FluxState) (x : ℝ) :
    fluxEvaluationL x (constantFluxPathL b) = b := by rw [constantFluxPathL_apply]; rfl

theorem constantFluxPathL_gaussian_of_eval {n : ℕ} {κ : ℝ} {A : FluxPath}
    (hA : A ∈ FluxPathGaussianDomain n κ) (x : ℝ) :
    constantFluxPathL (fluxEvaluationL x A) ∈ FluxPathGaussianDomain n κ := by
  have hy := positiveScalarPath_pos hA.1.1 x
  have ht : 0 < A.2.2 x * A.1 x - A.2.1 x ^ 2 * A.1 x ^ 2 := positiveScalarPath_pos hA.1.2 x
  have hp : A.2.1 x ^ 2 * A.1 x < A.2.2 x := by
    have hh : 0 < (A.2.2 x - A.2.1 x ^ 2 * A.1 x) * A.1 x := by nlinarith
    exact sub_pos.mp ((mul_pos_iff_of_pos_right hy).mp hh)
  rw [constantFluxPathL_apply]
  refine ⟨constantFluxPath_mem hy hp, ?_⟩
  obtain ⟨δ, hδ, hN⟩ := hA.2
  refine ⟨δ, hδ, fun y => ?_⟩
  rw [fluxNaturalPath_constant (constantFluxPath_mem hy hp)]
  have hh := hN x
  rw [fluxNaturalPath_eq_state hA.1] at hh
  exact hh

theorem conservativeFluxPath_constant_state (d : ℝ) {b : ConservativeState} (hρ : 0 < b.1) :
    conservativeFluxPath d (constantFluxPathL b) = constantFluxPathL (conservativeFluxState d b) := by
  have hU : (constantFluxPathL b).1 ∈ PositiveScalarPaths := ⟨b.1, hρ, fun _ => by simp only [constantFluxPathL_apply, constantFluxPath]; exact le_rfl⟩
  have he (x : ℝ) := conservativeFluxPath_eval d hU x
  simp only [fluxEvaluationL_constantFluxPathL] at he
  rw [constantFluxPathL_apply (conservativeFluxState d b)]
  apply Prod.ext
  · apply BoundedContinuousFunction.ext; intro x; exact congrArg Prod.fst (he x)
  · apply Prod.ext
    · apply BoundedContinuousFunction.ext; intro x; exact congrArg (fun a : FluxState => a.2.1) (he x)
    · apply BoundedContinuousFunction.ext; intro x; exact congrArg (fun a : FluxState => a.2.2) (he x)

theorem constantConservativeGaussian_of_eval {n : ℕ} {κ : ℝ} {U : FluxPath}
    (hU : U.1 ∈ PositiveScalarPaths)
    (hA : conservativeFluxPath (gasDimension n) U ∈ FluxPathGaussianDomain n κ) (x : ℝ) :
    conservativeFluxPath (gasDimension n) (constantFluxPathL (fluxEvaluationL x U)) ∈
      FluxPathGaussianDomain n κ := by
  rw [conservativeFluxPath_constant_state _ (positiveScalarPath_pos hU x), ← conservativeFluxPath_eval _ hU x]
  exact constantFluxPathL_gaussian_of_eval hA x

theorem conservativePathSource_apply {n : ℕ} {κ : ℝ} (hκ : 0 < κ) {U : FluxPath}
    (hU : U.1 ∈ PositiveScalarPaths)
    (hA : conservativeFluxPath (gasDimension n) U ∈ FluxPathGaussianDomain n κ) (x : ℝ) (ξ : Velocity n) :
    conservativePathSource κ hκ U (x, ξ) =
      naturalMaxwellian (fluxNaturalState n (conservativeFluxState (gasDimension n) (fluxEvaluationL x U))) ξ *
        Real.exp (κ * squaredSpeed ξ) := by
  rw [conservativePathSource, fluxPathSource, naturalSource_apply hκ (naturalPathInterior_valid hA.2),
    fluxNaturalPath_eq_state hA.1, conservativeFluxPath_eval _ hU x]

def constantConservativeSource {n : ℕ} (κ : ℝ) (hκ : 0 < κ) (b : ConservativeState) : GaussianSourceSpace n :=
  conservativePathSource κ hκ (constantFluxPathL b)

def conservativeSourceCoefficient {n : ℕ} (κ : ℝ) (hκ : 0 < κ) (b : ConservativeState) :
    ConservativeState →L[ℝ] GaussianSourceSpace n :=
  fderiv ℝ (constantConservativeSource (n := n) κ hκ) b

theorem contDiffAt_constantConservativeSource {n : ℕ} {κ : ℝ} (hκ : 0 < κ) {b : ConservativeState}
    (hρ : 0 < b.1)
    (hA : conservativeFluxPath (gasDimension n) (constantFluxPathL b) ∈ FluxPathGaussianDomain n κ) :
    ContDiffAt ℝ ∞ (constantConservativeSource (n := n) κ hκ) b :=
  (contDiffAt_conservativePathSource hκ ⟨b.1, hρ, fun _ => by simp only [constantFluxPathL_apply, constantFluxPath]; exact le_rfl⟩ hA).comp b
    constantFluxPathL.contDiff.contDiffAt

theorem continuousAt_conservativeSourceCoefficient {n : ℕ} {κ : ℝ} (hκ : 0 < κ) {b : ConservativeState}
    (hρ : 0 < b.1)
    (hA : conservativeFluxPath (gasDimension n) (constantFluxPathL b) ∈ FluxPathGaussianDomain n κ) :
    ContinuousAt (conservativeSourceCoefficient (n := n) κ hκ) b :=
  ((contDiffAt_constantConservativeSource hκ hρ hA).fderiv_right (m := 1) (by simp)).continuousAt

/-- A pointwise formula with a coefficient valued in the weighted Gaussian
supremum-norm space. In particular coefficient convergence below controls
all velocities simultaneously, not merely each individual velocity. -/
theorem fderiv_conservativePathSource_coefficient {n : ℕ} {κ : ℝ} (hκ : 0 < κ) {U : FluxPath}
    (hU : U.1 ∈ PositiveScalarPaths)
    (hA : conservativeFluxPath (gasDimension n) U ∈ FluxPathGaussianDomain n κ)
    (W : FluxPath) (x : ℝ) (ξ : Velocity n) :
    fderiv ℝ (conservativePathSource κ hκ) U W (x, ξ) =
      conservativeSourceCoefficient κ hκ (fluxEvaluationL x U) (fluxEvaluationL x W) (0, ξ) := by
  let b := fluxEvaluationL x U
  have hB := constantConservativeGaussian_of_eval hU hA x
  have hρ : 0 < b.1 := positiveScalarPath_pos hU x
  have hleft := (BoundedContinuousFunction.evalCLM ℝ (x, ξ) (β := ℝ)).hasFDerivAt.comp U
    ((contDiffAt_conservativePathSource hκ hU hA).differentiableAt (by simp)).hasFDerivAt
  have hright := ((BoundedContinuousFunction.evalCLM ℝ (0, ξ) (β := ℝ)).hasFDerivAt.comp b
    ((contDiffAt_constantConservativeSource hκ hρ hB).differentiableAt (by simp)).hasFDerivAt).comp U
      (fluxEvaluationL x).hasFDerivAt
  have he : (fun V : FluxPath => constantConservativeSource κ hκ (fluxEvaluationL x V) (0, ξ)) =ᶠ[𝓝 U]
      (fun V => conservativePathSource κ hκ V (x, ξ)) := by
    have hb := (contDiffAt_conservativeFluxPath (gasDimension n) hU).continuousAt.eventually
      ((isOpen_fluxPathGaussianDomain n κ).mem_nhds hA)
    filter_upwards [(isOpen_positiveScalarPaths.preimage continuous_fst).mem_nhds hU, hb] with V hV hVB
    have hC := constantConservativeGaussian_of_eval hV hVB x
    have hVp : (constantFluxPathL (fluxEvaluationL x V)).1 ∈ PositiveScalarPaths :=
      ⟨V.1 x, positiveScalarPath_pos hV x, fun _ => by simp only [constantFluxPathL_apply, constantFluxPath]; exact le_rfl⟩
    rw [constantConservativeSource, conservativePathSource_apply hκ hVp hC,
      conservativePathSource_apply hκ hV hVB, fluxEvaluationL_constantFluxPathL]
  exact congrArg (fun L : FluxPath →L[ℝ] ℝ => L W)
    ((hleft.congr_of_eventuallyEq he).unique hright)

theorem fderiv_conservativePathSource_spatialMultiply {n : ℕ} {κ : ℝ} (hκ : 0 < κ) {U : FluxPath}
    (hU : U.1 ∈ PositiveScalarPaths)
    (hA : conservativeFluxPath (gasDimension n) U ∈ FluxPathGaussianDomain n κ) (χ : ScalarPath) :
    (fderiv ℝ (conservativePathSource (n := n) κ hκ) U).comp (scalarMultiplyFluxPathL χ) =
      (gaussianSpatialMultiplyL n χ).comp (fderiv ℝ (conservativePathSource κ hκ) U) := by
  apply ContinuousLinearMap.ext
  intro W
  apply BoundedContinuousFunction.ext
  rintro ⟨x, ξ⟩
  change fderiv ℝ (conservativePathSource κ hκ) U (scalarMultiplyFluxPathL χ W) (x, ξ) =
    χ x * fderiv ℝ (conservativePathSource κ hκ) U W (x, ξ)
  rw [fderiv_conservativePathSource_coefficient hκ hU hA,
    fderiv_conservativePathSource_coefficient hκ hU hA]
  rw [show fluxEvaluationL x (scalarMultiplyFluxPathL χ W) = χ x • fluxEvaluationL x W from rfl,
    map_smul]
  rfl

end BGK

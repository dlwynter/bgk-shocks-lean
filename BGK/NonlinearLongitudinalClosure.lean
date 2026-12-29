module

public import BGK.SonicCenterEquation

/-! # Transverse cancellation for the actual nonlinear flux-chart equation -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

theorem gaussianTransportL_reflection {n : ℕ} {j : Fin (n + 1)} (hj : j ≠ 0)
    (F : GaussianSourceSpace n)
    (hF : ∀ x ξ, F (x, velocityReflection j ξ) = F (x, ξ)) (x : ℝ) (ξ : Velocity n) :
    gaussianTransportL n F (x, velocityReflection j ξ) = gaussianTransportL n F (x, ξ) := by
  simp only [gaussianTransportL_apply, velocityReflection_apply, ite_eq_right (Ne.symm hj), hF]

theorem gaussianBGKMomentL_transverse_zero {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {j : Fin (n + 1)} (hj : j ≠ 0) (F : GaussianSourceSpace n)
    (hF : ∀ x ξ, F (x, velocityReflection j ξ) = F (x, ξ)) :
    gaussianBGKMomentL κ hκ (.momentum j) F = 0 := by
  ext x
  rw [gaussianBGKMomentL_combined hκ]
  let g := fun ξ : Velocity n => ξ j * ((1 + ξ 0) *
    gaussianProfile κ (gaussianTransportL n F) x ξ - gaussianProfile κ F x ξ)
  have hg (ξ : Velocity n) : g (velocityReflection j ξ) = -g ξ := by
    simp only [g, gaussianProfile, squaredSpeed_velocityReflection,
      gaussianTransportL_reflection hj F hF, hF, velocityReflection_apply,
      ite_true, ite_eq_right (Ne.symm hj)]
    ring
  have hh := (velocityReflection_measurePreserving j).integral_comp' g
  simp_rw [hg, integral_neg] at hh
  change (∫ ξ, g ξ ∂velocityMeasure n) = 0
  linarith

theorem fluxPathSource_reflection {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {A : FluxPath} (hA : A ∈ FluxPathGaussianDomain n κ)
    {j : Fin (n + 1)} (hj : j ≠ 0) (x : ℝ) (ξ : Velocity n) :
    fluxPathSource κ hκ A (x, velocityReflection j ξ) = fluxPathSource κ hκ A (x, ξ) := by
  have hη : (fluxNaturalPath n A x).2.1 j = 0 := by
    rw [fluxNaturalPath_apply hA.1]
    simp [physicalToNatural, normalMean, hj]
  simp only [fluxPathSource, naturalSource_apply hκ (naturalPathInterior_valid hA.2),
    squaredSpeed_velocityReflection, naturalMaxwellian_velocityReflection hη]

theorem fullFluxPathMomentOperator_transverse_zero {n : ℕ} {κ m : ℝ} (hκ : 0 < κ)
    {A : FluxPath} (hA : A ∈ FluxPathGaussianDomain n κ)
    {j : Fin (n + 1)} (hj : j ≠ 0) :
    fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m) A (some (some j)) = 0 := by
  change gaussianBGKMomentL κ hκ (.momentum j) (fluxPathSource κ hκ A) -
    BoundedContinuousFunction.const ℝ (shockCollisionFlux n m (some (some j))) = 0
  rw [gaussianBGKMomentL_transverse_zero hκ hj _ (fluxPathSource_reflection hκ hA hj)]
  simp [shockCollisionFlux, hj]
  rfl

/-- For arbitrary paths in the physical flux chart, all transverse equations
vanish by Gaussian reflection. Thus the three retained equations are exhaustive. -/
theorem fullFluxPathMomentOperator_zero_iff_longitudinal {n : ℕ} {κ m : ℝ} (hκ : 0 < κ)
    {A : FluxPath} (hA : A ∈ FluxPathGaussianDomain n κ) :
    fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m) A = 0 ↔
      longitudinalMomentPathL n (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m) A) = 0 := by
  constructor
  · intro h; rw [h, map_zero]
  · intro h
    have hm := congrArg Prod.fst h
    have hp := congrArg (fun z : FluxPath => z.2.1) h
    have hE := congrArg (fun z : FluxPath => z.2.2) h
    funext i
    rcases i with _ | (_ | j)
    · exact hm
    · exact hE
    · by_cases hj : j = 0
      · subst j; exact hp
      · exact fullFluxPathMomentOperator_transverse_zero hκ hA hj

theorem sonic_full_equation_iff_center {n : ℕ} {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ) (W : FluxPath)
    (hW : sonicFluxPath n m + W ∈ FluxPathGaussianDomain n κ)
    (hslave : sonicSlaveSolverL (n := n) hm
      (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m) (sonicFluxPath n m + W)) = 0) :
    fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m) (sonicFluxPath n m + W) = 0 ↔
      transportPathL (-1) W.1 - W.1 + sonicCenterSolverL (n := n) hm
        (amplitude (gasDimension n) m ^ 2 • sonicForcingPath n m +
          fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m) W) = 0 := by
  rw [fullFluxPathMomentOperator_zero_iff_longitudinal hκ hW]
  exact sonic_longitudinal_equation_iff_center hκ hm hA W hslave

end BGK

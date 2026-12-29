module

public import BGK.BGKConvolutionAction
public import BGK.SonicConvolutionPath

/-! # The sonic path inverse solves the actual characteristic transport operator

The formula below holds for every bounded continuous coefficient path.
 It identifies the already inverted spatial convolution operator with the
 Gaussian velocity-integrated characteristic formula, without appealing
 only to its values on Fourier modes.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction

def collisionCoordinatePath {n : ℕ} (f : ℝ →ᵇ CollisionCoefficients n)
    (j : CollisionIndex n) : ℝ →ᵇ ℂ :=
  (ContinuousLinearMap.proj j : CollisionCoefficients n →L[ℂ] ℂ).compLeftContinuousBounded ℝ f

@[simp] theorem collisionCoordinatePath_apply {n : ℕ} (f : ℝ →ᵇ CollisionCoefficients n)
    (j : CollisionIndex n) (x : ℝ) : collisionCoordinatePath f j x = f x j := rfl

theorem sonicConvolutionKernel_path_integrable {n : ℕ} (η : NaturalState n)
    (hc : 0 < η.2.2) (a : CollisionCoefficients n) (i : CollisionIndex n)
    (q : ℝ →ᵇ ℂ) (x : ℝ) :
    Integrable (fun r => sonicConvolutionKernel η hc a i r * q (x - r)) := by
  have h := (velocityConvolutionKernel_path_integrable
    (continuous_bgkConvolutionWeight η 1 (a - fluxKernelProjection η hc a) i)
    (bgkConvolutionWeight_norm_integrable hc 1 (a - fluxKernelProjection η hc a) i) q x).sub
      (velocityConvolutionKernel_path_integrable
        (continuous_bgkConvolutionWeight η 2 (fluxKernelProjection η hc a) i)
        (bgkConvolutionWeight_norm_integrable hc 2 (fluxKernelProjection η hc a) i) q x)
  change Integrable (fun r =>
    velocityConvolutionKernel (bgkConvolutionWeight η 1 (a - fluxKernelProjection η hc a) i) r * q (x - r) -
    velocityConvolutionKernel (bgkConvolutionWeight η 2 (fluxKernelProjection η hc a) i) r * q (x - r)) at h
  simpa only [sonicConvolutionKernel, sub_mul] using h

theorem sonicConvolutionKernel_action {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) (i : CollisionIndex n) (q : ℝ →ᵇ ℂ) (x : ℝ) :
    (∫ r, sonicConvolutionKernel η hc a i r * q (x - r)) =
      (∫ ξ, bgkConvolutionWeight η 1 (a - fluxKernelProjection η hc a) i ξ *
        complexTransportAverage (ξ 0) q x ∂velocityMeasure n) -
      ∫ ξ, bgkConvolutionWeight η 2 (fluxKernelProjection η hc a) i ξ *
        complexTransportAverage (ξ 0) q x ∂velocityMeasure n := by
  simp only [sonicConvolutionKernel, sub_mul]
  rw [integral_sub
    (velocityConvolutionKernel_path_integrable
      (continuous_bgkConvolutionWeight η 1 (a - fluxKernelProjection η hc a) i)
      (bgkConvolutionWeight_norm_integrable hc 1 (a - fluxKernelProjection η hc a) i) q x)
    (velocityConvolutionKernel_path_integrable
      (continuous_bgkConvolutionWeight η 2 (fluxKernelProjection η hc a) i)
      (bgkConvolutionWeight_norm_integrable hc 2 (fluxKernelProjection η hc a) i) q x),
    bgkConvolutionKernel_action hc, bgkConvolutionKernel_action hc]

/-- The characteristic expression for the regularized BGK moment operator. -/
def sonicCharacteristicMoment {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (f : ℝ →ᵇ CollisionCoefficients n) (x : ℝ) (i : CollisionIndex n) : ℂ :=
  sonicInfinityEquiv η hc (f x) i + ∑ j,
    ((∫ ξ, bgkConvolutionWeight η 1 (Pi.single j 1 - fluxKernelProjection η hc (Pi.single j 1)) i ξ *
      complexTransportAverage (ξ 0) (collisionCoordinatePath f j) x ∂velocityMeasure n) -
    ∫ ξ, bgkConvolutionWeight η 2 (fluxKernelProjection η hc (Pi.single j 1)) i ξ *
      complexTransportAverage (ξ 0) (collisionCoordinatePath f j) x ∂velocityMeasure n)

/-- Equality on every bounded continuous path between the actual Gaussian
characteristic operator and the certified invertible convolution operator. -/
theorem sonicConvolutionPath_characteristic {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (f : ℝ →ᵇ CollisionCoefficients n) (x : ℝ) (i : CollisionIndex n) :
    sonicConvolutionPathL η hc f x i = sonicCharacteristicMoment η hc f x i := by
  change (sonicInfinityEquiv η hc (f x) +
    ∫ r, sonicConvolutionOperator η hc r (f (x - r))) i = _
  simp only [Pi.add_apply, sonicCharacteristicMoment]
  congr 1
  have hint := (ContinuousLinearMap.proj i : CollisionCoefficients n →L[ℂ] ℂ).integral_comp_comm
    (operatorKernel_path_integrable (sonicConvolutionOperator_integrable η hc) f x)
  change (∫ r, sonicConvolutionOperator η hc r (f (x - r)) i) =
    (∫ r, sonicConvolutionOperator η hc r (f (x - r))) i at hint
  rw [← hint]
  change (∫ r, sonicConvolutionOperator η hc r (f (x - r)) i) = _
  simp only [sonicConvolutionOperator_apply]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    exact sonicConvolutionKernel_action η hc (Pi.single j 1) i (collisionCoordinatePath f j) x
  · intro j _
    exact sonicConvolutionKernel_path_integrable η hc (Pi.single j 1) i (collisionCoordinatePath f j) x

/-- The actual characteristic moment equation has exactly one bounded
continuous solution for every bounded continuous forcing. -/
theorem existsUnique_sonicCharacteristicMoment {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (g : ℝ →ᵇ CollisionCoefficients n) :
    ∃! f : ℝ →ᵇ CollisionCoefficients n, ∀ x i, sonicCharacteristicMoment η hc f x i = g x i := by
  obtain ⟨f, hf, huniq⟩ := existsUnique_sonicConvolutionPath η hc g
  refine ⟨f, ?_, ?_⟩
  · intro x i
    rw [← sonicConvolutionPath_characteristic, hf]
  · intro h hh
    apply huniq
    ext x i
    rw [sonicConvolutionPath_characteristic, hh]

end BGK

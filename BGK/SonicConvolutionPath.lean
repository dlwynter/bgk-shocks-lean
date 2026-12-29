module

public import BGK.ConvolutionPathOperator
public import BGK.BGKConvolutionInverse

/-! # The actual sonic factor is invertible on bounded continuous paths -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory
open scoped BoundedContinuousFunction

def sonicConvolutionPathL {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :
    (ℝ →ᵇ CollisionCoefficients n) →L[ℂ] (ℝ →ᵇ CollisionCoefficients n) :=
  unitizedKernelPathL (sonicInfinityEquiv η hc) (sonicConvolutionOperator_integrable η hc)

def sonicInverseConvolutionPathL {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :
    (ℝ →ᵇ CollisionCoefficients n) →L[ℂ] (ℝ →ᵇ CollisionCoefficients n) :=
  unitizedKernelPathL (sonicInfinityEquiv η hc).symm (sonicInverseConvolutionOperator_integrable η hc)

/-- This inverse uses the constructed BGK density. No inverse estimate,
Fourier theorem, or pathwise solvability is assumed in the statement. -/
def sonicConvolutionPathEquiv {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :
    (ℝ →ᵇ CollisionCoefficients n) ≃L[ℂ] (ℝ →ᵇ CollisionCoefficients n) :=
  unitizedKernelPathEquiv (sonicInfinityEquiv η hc) (sonicInfinityEquiv η hc).symm
    (sonicConvolutionOperator_integrable η hc) (sonicInverseConvolutionOperator_integrable η hc)
    (by ext a : 1; exact (sonicInfinityEquiv η hc).apply_symm_apply a)
    (by ext a : 1; exact (sonicInfinityEquiv η hc).symm_apply_apply a)
    (sonicConvolution_actual_two_sided_inverse η hc).1
    (sonicConvolution_actual_two_sided_inverse η hc).2

@[simp] theorem sonicConvolutionPathEquiv_apply {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (f : ℝ →ᵇ CollisionCoefficients n) (x : ℝ) :
    sonicConvolutionPathEquiv η hc f x = sonicInfinityEquiv η hc (f x) +
      ∫ t, sonicConvolutionOperator η hc t (f (x - t)) := rfl

@[simp] theorem sonicConvolutionPathEquiv_symm_apply {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (f : ℝ →ᵇ CollisionCoefficients n) (x : ℝ) :
    (sonicConvolutionPathEquiv η hc).symm f x = (sonicInfinityEquiv η hc).symm (f x) +
      ∫ t, sonicInverseConvolutionOperator η hc t (f (x - t)) := rfl

theorem sonicConvolutionPath_right_inverse {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (f : ℝ →ᵇ CollisionCoefficients n) :
    sonicConvolutionPathL η hc (sonicInverseConvolutionPathL η hc f) = f :=
  (sonicConvolutionPathEquiv η hc).apply_symm_apply f

theorem sonicConvolutionPath_left_inverse {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (f : ℝ →ᵇ CollisionCoefficients n) :
    sonicInverseConvolutionPathL η hc (sonicConvolutionPathL η hc f) = f :=
  (sonicConvolutionPathEquiv η hc).symm_apply_apply f

theorem existsUnique_sonicConvolutionPath {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (f : ℝ →ᵇ CollisionCoefficients n) :
    ∃! u : ℝ →ᵇ CollisionCoefficients n, sonicConvolutionPathL η hc u = f := by
  refine ⟨sonicInverseConvolutionPathL η hc f, sonicConvolutionPath_right_inverse η hc f, ?_⟩
  intro u hu
  rw [← hu, sonicConvolutionPath_left_inverse]

end BGK

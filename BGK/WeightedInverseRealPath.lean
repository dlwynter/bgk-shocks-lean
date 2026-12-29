module

public import BGK.WeightedInverseReality
public import BGK.SonicConvolutionPath

/-! # Real bounded continuous paths for the actual sonic convolution inverse -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter
open scoped Topology ComplexConjugate BoundedContinuousFunction

def collisionConjRealCLM {n : ℕ} : CollisionCoefficients n →L[ℝ] CollisionCoefficients n :=
  ContinuousLinearMap.pi fun i => Complex.conjCLE.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj i)

@[simp] theorem collisionConjRealCLM_apply {n : ℕ} (a : CollisionCoefficients n) :
    collisionConjRealCLM a = collisionConj a := rfl

theorem collisionConj_integral {n : ℕ} {f : ℝ → CollisionCoefficients n} (hf : Integrable f) :
    collisionConj (∫ x, f x) = ∫ x, collisionConj (f x) :=
  (collisionConjRealCLM.integral_comp_comm hf).symm

/-- Conjugation symmetry of both the constant and density preserves real paths. -/
theorem unitizedKernelPathL_preserves_reality {n : ℕ} (A : CollisionOperator n)
    {K : ℝ → CollisionOperator n} (hK : Integrable K)
    (hA : ∀ a, A (collisionConj a) = collisionConj (A a))
    (hKreal : ∀ᵐ t, ∀ a, K t (collisionConj a) = collisionConj (K t a))
    (f : ℝ →ᵇ CollisionCoefficients n) (hf : ∀ x, collisionConj (f x) = f x) (x : ℝ) :
    collisionConj (unitizedKernelPathL A hK f x) = unitizedKernelPathL A hK f x := by
  rw [unitizedKernelPathL_apply, collisionConj_add,
    collisionConj_integral (operatorKernel_path_integrable hK f x), ← hA, hf]
  congr 1
  apply integral_congr_ae
  filter_upwards [hKreal] with t ht
  rw [← ht, hf]

theorem sonicConvolutionPath_preserves_reality {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (f : ℝ →ᵇ CollisionCoefficients n) (hf : ∀ x, collisionConj (f x) = f x) (x : ℝ) :
    collisionConj (sonicConvolutionPathL η hc f x) = sonicConvolutionPathL η hc f x :=
  unitizedKernelPathL_preserves_reality _ (sonicConvolutionOperator_integrable η hc)
    (sonicInfinityEquiv_conj η hc)
    (Eventually.of_forall fun t => sonicConvolutionOperator_conj η hc t) f hf x

theorem sonicInverseConvolutionPath_preserves_reality {n : ℕ} (η : NaturalState n)
    (hc : 0 < η.2.2) (f : ℝ →ᵇ CollisionCoefficients n)
    (hf : ∀ x, collisionConj (f x) = f x) (x : ℝ) :
    collisionConj (sonicInverseConvolutionPathL η hc f x) =
      sonicInverseConvolutionPathL η hc f x :=
  unitizedKernelPathL_preserves_reality _ (sonicInverseConvolutionOperator_integrable η hc)
    (sonicInfinityInverse_conj η hc) (sonicInverseConvolutionOperator_conj η hc) f hf x

/-- Real data have one and only one real bounded continuous solution for the actual sonic
factor, with no Fourier or convolution-inversion hypotheses. -/
theorem existsUnique_real_sonicConvolutionPath {n : ℕ} (η : NaturalState n)
    (hc : 0 < η.2.2) (f : ℝ →ᵇ CollisionCoefficients n)
    (hf : ∀ x, collisionConj (f x) = f x) :
    ∃! u : {u : ℝ →ᵇ CollisionCoefficients n // ∀ x, collisionConj (u x) = u x},
      sonicConvolutionPathL η hc u.val = f := by
  refine ⟨⟨sonicInverseConvolutionPathL η hc f,
    sonicInverseConvolutionPath_preserves_reality η hc f hf⟩,
    sonicConvolutionPath_right_inverse η hc f, ?_⟩
  intro u hu
  apply Subtype.ext
  change u.val = sonicInverseConvolutionPathL η hc f
  rw [← hu, sonicConvolutionPath_left_inverse]

end BGK

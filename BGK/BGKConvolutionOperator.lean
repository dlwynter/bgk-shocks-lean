module

public import BGK.BGKConvolutionCertification
public import BGK.SonicSymbolInverse

/-! # The actual forward kernel as a bounded collision operator

Finite-dimensional packaging preserves the actual scalar densities and all
 polynomial weighted L1 estimates, while placing the kernel in the Banach
 algebra of continuous collision operators.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory FourierTransform
open scoped Topology

/-- Assemble columns into a bounded collision operator. -/
def collisionOperatorFromColumns {n : ℕ} :
    (CollisionIndex n → CollisionCoefficients n) ≃L[ℂ]
      (CollisionCoefficients n →L[ℂ] CollisionCoefficients n) :=
  (ContinuousLinearEquiv.piRing (CollisionIndex n)).symm

@[simp] theorem collisionOperatorFromColumns_basis {n : ℕ}
    (K : CollisionIndex n → CollisionCoefficients n) (j : CollisionIndex n) :
    collisionOperatorFromColumns K (Pi.single j 1) = K j := by
  have h := (collisionOperatorFromColumns (n := n)).symm_apply_apply K
  exact congrFun h j

theorem collisionOperatorFromColumns_apply {n : ℕ}
    (K : CollisionIndex n → CollisionCoefficients n) (a : CollisionCoefficients n) :
    collisionOperatorFromColumns K a = ∑ j, a j • K j := by
  exact LinearEquiv.piRing_symm_apply ℂ K a

def sonicConvolutionOperator {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (r : ℝ) :
    CollisionCoefficients n →L[ℂ] CollisionCoefficients n :=
  collisionOperatorFromColumns (fun j i => sonicConvolutionMatrix η hc r i j)

@[simp] theorem sonicConvolutionOperator_basis {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (r : ℝ) (j : CollisionIndex n) :
    sonicConvolutionOperator η hc r (Pi.single j 1) =
      (fun i => sonicConvolutionKernel η hc (Pi.single j 1) i r) := by
  exact collisionOperatorFromColumns_basis _ _

theorem sonicConvolutionOperator_apply {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (r : ℝ) (a : CollisionCoefficients n) (i : CollisionIndex n) :
    sonicConvolutionOperator η hc r a i =
      ∑ j, sonicConvolutionKernel η hc (Pi.single j 1) i r * a j := by
  rw [sonicConvolutionOperator, collisionOperatorFromColumns_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sonicConvolutionMatrix, mul_comm]

theorem sonicConvolutionOperator_weighted_integrable {n : ℕ} (η : NaturalState n)
    (hc : 0 < η.2.2) (m : ℕ) :
    Integrable (fun r => ((1 + |r|) ^ m : ℝ) • sonicConvolutionOperator η hc r) := by
  have h : Integrable (fun r => fun j i =>
      ((1 + |r|) ^ m : ℝ) • sonicConvolutionMatrix η hc r i j) := by
    apply integrable_pi_iff.mpr
    intro j
    apply integrable_pi_iff.mpr
    intro i
    change Integrable (fun r => ((1 + |r|) ^ m : ℝ) • sonicConvolutionKernel η hc (Pi.single j 1) i r)
    simpa only [Complex.real_smul, mul_comm] using
      sonicConvolutionKernel_weighted_integrable η hc (Pi.single j 1) i m
  convert (collisionOperatorFromColumns.toContinuousLinearMap.restrictScalars ℝ).integrable_comp h using 1
  funext r
  exact ((collisionOperatorFromColumns.toContinuousLinearMap.restrictScalars ℝ).map_smul
    ((1 + |r|) ^ m) (fun j i => sonicConvolutionMatrix η hc r i j)).symm

theorem sonicConvolutionOperator_integrable {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :
    Integrable (sonicConvolutionOperator η hc) := by
  simpa only [pow_zero, one_smul] using sonicConvolutionOperator_weighted_integrable η hc 0

theorem sonicConvolutionOperator_weighted_norm_integrable {n : ℕ} (η : NaturalState n)
    (hc : 0 < η.2.2) (m : ℕ) :
    Integrable (fun r => ‖sonicConvolutionOperator η hc r‖ * (1 + |r|) ^ m) := by
  have he (r : ℝ) : |(1 + |r|) ^ m| = (1 + |r|) ^ m := abs_of_nonneg (by positivity)
  simpa only [norm_smul, Real.norm_eq_abs, he, mul_comm] using
    (sonicConvolutionOperator_weighted_integrable η hc m).norm

/-- Operator-valued Fourier representation, with Mathlib's frequency convention. -/
theorem sonicConvolutionOperator_fourier {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (k : ℝ) :
    (sonicInfinityEquiv η hc : CollisionCoefficients n →L[ℂ] CollisionCoefficients n) +
      𝓕 (sonicConvolutionOperator η hc) k = sonicSymbolCLM η hc (2 * Real.pi * k) := by
  apply (ContinuousLinearEquiv.piRing (CollisionIndex n)).injective
  funext j i
  let ev : (CollisionCoefficients n →L[ℂ] CollisionCoefficients n) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℂ (CollisionCoefficients n) (Pi.single j 1))
  have hf := fourier_continuousLinearMap ev (sonicConvolutionOperator_integrable η hc) k
  change 𝓕 (fun r => sonicConvolutionOperator η hc r (Pi.single j 1) i) k =
    (𝓕 (sonicConvolutionOperator η hc) k) (Pi.single j 1) i at hf
  change sonicInfinityEquiv η hc (Pi.single j 1) i +
    (𝓕 (sonicConvolutionOperator η hc) k) (Pi.single j 1) i = _
  rw [← hf]
  simp only [sonicConvolutionOperator_basis]
  rw [fourier_eq_angularFrequency]
  exact (sonicSymbol_convolution_representation η hc (2 * Real.pi * k) (Pi.single j 1) i).symm

end BGK

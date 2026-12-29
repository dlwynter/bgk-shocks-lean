module

public import BGK.BGKConvolutionOperator
public import BGK.WeightedInverseScaling

/-! # The actual BGK sonic convolution inverse

This assembles the constructed scalar inverse densities into an integrable
 operator-valued kernel and proves both spatial convolution product identities.
 All frequency invertibility and integrability hypotheses are discharged for
 the actual Gaussian BGK operator.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory FourierTransform
open scoped Topology

/-- Scalar multiplication commutes with composition of collision operators. -/
instance collisionOperator_scalarTower {n : ℕ} :
    IsScalarTower ℂ (CollisionOperator n) (CollisionOperator n) where
  smul_assoc c A B := by ext a : 1; rfl

instance collisionOperator_scalarComm {n : ℕ} :
    SMulCommClass ℂ (CollisionOperator n) (CollisionOperator n) where
  smul_comm c A B := by
    ext a : 1
    exact (A.map_smul c (B a)).symm

def sonicInverseConvolutionOperator {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (r : ℝ) :
    CollisionOperator n :=
  collisionOperatorFromColumns (fun j i => sonicInverseKernelEntry η hc (Pi.single j 1) i r)

@[simp] theorem sonicInverseConvolutionOperator_basis {n : ℕ} (η : NaturalState n)
    (hc : 0 < η.2.2) (r : ℝ) (j : CollisionIndex n) :
    sonicInverseConvolutionOperator η hc r (Pi.single j 1) =
      (fun i => sonicInverseKernelEntry η hc (Pi.single j 1) i r) :=
  collisionOperatorFromColumns_basis _ _

theorem sonicInverseConvolutionOperator_integrable {n : ℕ} (η : NaturalState n)
    (hc : 0 < η.2.2) : Integrable (sonicInverseConvolutionOperator η hc) := by
  have h : Integrable (fun r => fun j i => sonicInverseKernelEntry η hc (Pi.single j 1) i r) := by
    exact integrable_pi_iff.mpr fun j => integrable_pi_iff.mpr fun i =>
      sonicInverseKernelEntry_integrable η hc (Pi.single j 1) i
  exact collisionOperatorFromColumns.toContinuousLinearMap.integrable_comp h

/-- The actual inverse density has the actual inverse symbol as its Fourier transform. -/
theorem sonicInverseConvolutionOperator_fourier {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (k : ℝ) :
    ((sonicInfinityEquiv η hc).symm : CollisionOperator n) +
      𝓕 (sonicInverseConvolutionOperator η hc) k = sonicSymbolInverseCLM η hc (2 * Real.pi * k) := by
  apply (ContinuousLinearEquiv.piRing (CollisionIndex n)).injective
  funext j i
  let ev : CollisionOperator n →L[ℂ] ℂ := collisionOperatorEntry (Pi.single j 1) i
  have hf := fourier_continuousLinearMap ev (sonicInverseConvolutionOperator_integrable η hc) k
  change 𝓕 (fun r => sonicInverseConvolutionOperator η hc r (Pi.single j 1) i) k =
    (𝓕 (sonicInverseConvolutionOperator η hc) k) (Pi.single j 1) i at hf
  change (sonicInfinityEquiv η hc).symm (Pi.single j 1) i +
    (𝓕 (sonicInverseConvolutionOperator η hc) k) (Pi.single j 1) i = _
  rw [← hf]
  simp only [sonicInverseConvolutionOperator_basis]
  rw [sonicInverseKernelEntry_fourier]
  change (sonicInfinityEquiv η hc).symm (Pi.single j 1) i +
    (sonicSymbolInverseCLM η hc _ (Pi.single j 1) i -
      (sonicInfinityEquiv η hc).symm (Pi.single j 1) i) =
    sonicSymbolInverseCLM η hc (2 * Real.pi * k) (Pi.single j 1) i
  ring

/-- Both products of the actual forward and inverse BGK convolution kernels
have zero density. Together with the inverse constant parts this is the
actual two-sided inverse in the unitized `L1` convolution algebra. -/
theorem sonicConvolution_actual_two_sided_inverse {n : ℕ} (η : NaturalState n)
    (hc : 0 < η.2.2) :
    (∀ᵐ r, convolutionProductDensity
      (sonicInfinityEquiv η hc : CollisionOperator n)
      ((sonicInfinityEquiv η hc).symm : CollisionOperator n)
      (sonicConvolutionOperator η hc) (sonicInverseConvolutionOperator η hc) r = 0) ∧
    (∀ᵐ r, convolutionProductDensity
      ((sonicInfinityEquiv η hc).symm : CollisionOperator n)
      (sonicInfinityEquiv η hc : CollisionOperator n)
      (sonicInverseConvolutionOperator η hc) (sonicConvolutionOperator η hc) r = 0) := by
  apply convolutionProductDensity_two_sided_inverse
    (sonicInfinityEquiv η hc : CollisionOperator n)
    ((sonicInfinityEquiv η hc).symm : CollisionOperator n)
    (sonicConvolutionOperator_integrable η hc) (sonicInverseConvolutionOperator_integrable η hc)
  · ext a : 1
    exact (sonicInfinityEquiv η hc).apply_symm_apply a
  · ext a : 1
    exact (sonicInfinityEquiv η hc).symm_apply_apply a
  · intro k
    rw [sonicConvolutionOperator_fourier, sonicInverseConvolutionOperator_fourier]
    ext a : 1
    exact sonicSymbolInverse_right η hc (2 * Real.pi * k) a
  · intro k
    rw [sonicConvolutionOperator_fourier, sonicInverseConvolutionOperator_fourier]
    ext a : 1
    exact sonicSymbolInverse_left η hc (2 * Real.pi * k) a

end BGK

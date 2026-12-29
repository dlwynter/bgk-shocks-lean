module

public import BGK.BGKConvolutionInverse
public import BGK.WeightedInverseMoments

/-! # Weighted inversion for the actual BGK sonic operator

The actual two-sided convolution inverse has every polynomially weighted
 integrable operator norm. This closes the spatial weighted-kernel existence
 and inverse certification step for each fixed physical Gaussian state.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory
open scoped Topology

theorem sonicInverseConvolutionOperator_weighted_integrable {n : ℕ} (η : NaturalState n)
    (hc : 0 < η.2.2) (m : ℕ) :
    Integrable (fun r => ((1 + |r|) ^ m : ℝ) • sonicInverseConvolutionOperator η hc r) := by
  have h : Integrable (fun r => fun j i =>
      ((1 + |r|) ^ m : ℝ) • sonicInverseKernelEntry η hc (Pi.single j 1) i r) := by
    exact integrable_pi_iff.mpr fun j => integrable_pi_iff.mpr fun i =>
      sonicInverseKernelEntry_weighted_integrable η hc (Pi.single j 1) i m
  convert (collisionOperatorFromColumns.toContinuousLinearMap.restrictScalars ℝ).integrable_comp h using 1
  funext r
  exact ((collisionOperatorFromColumns.toContinuousLinearMap.restrictScalars ℝ).map_smul
    ((1 + |r|) ^ m) (fun j i => sonicInverseKernelEntry η hc (Pi.single j 1) i r)).symm

theorem sonicInverseConvolutionOperator_weighted_norm_integrable {n : ℕ} (η : NaturalState n)
    (hc : 0 < η.2.2) (m : ℕ) :
    Integrable (fun r => ‖sonicInverseConvolutionOperator η hc r‖ * (1 + |r|) ^ m) := by
  have he (r : ℝ) : |(1 + |r|) ^ m| = (1 + |r|) ^ m := abs_of_nonneg (by positivity)
  simpa only [norm_smul, Real.norm_eq_abs, he, mul_comm] using
    (sonicInverseConvolutionOperator_weighted_integrable η hc m).norm

/-- Existence and two-sided certification of the actual weighted convolution
inverse, with all analytic hypotheses discharged for Gaussian BGK. -/
theorem exists_sonic_weighted_convolution_inverse {n : ℕ} (η : NaturalState n)
    (hc : 0 < η.2.2) :
    ∃ J : ℝ → CollisionOperator n,
      Integrable J ∧
      (∀ m : ℕ, Integrable (fun r => ‖J r‖ * (1 + |r|) ^ m)) ∧
      (∀ᵐ r, convolutionProductDensity
        (sonicInfinityEquiv η hc : CollisionOperator n)
        ((sonicInfinityEquiv η hc).symm : CollisionOperator n)
        (sonicConvolutionOperator η hc) J r = 0) ∧
      (∀ᵐ r, convolutionProductDensity
        ((sonicInfinityEquiv η hc).symm : CollisionOperator n)
        (sonicInfinityEquiv η hc : CollisionOperator n)
        J (sonicConvolutionOperator η hc) r = 0) :=
  ⟨sonicInverseConvolutionOperator η hc,
    sonicInverseConvolutionOperator_integrable η hc,
    sonicInverseConvolutionOperator_weighted_norm_integrable η hc,
    sonicConvolution_actual_two_sided_inverse η hc⟩

end BGK

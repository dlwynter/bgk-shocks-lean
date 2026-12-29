module

public import BGK.ConvolutionSlowScale
public import BGK.BGKConvolutionWeightedInverse

/-! # The actual BGK inverse on the slow spatial scale -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory FourierTransform
open scoped Topology BoundedContinuousFunction

theorem sonicInverseConvolutionOperator_first_moment {n : ℕ} (η : NaturalState n)
    (hc : 0 < η.2.2) : Integrable (fun t => ‖sonicInverseConvolutionOperator η hc t‖ * |t|) := by
  have hi := (sonicInverseConvolutionOperator_weighted_norm_integrable η hc 1).sub
    (sonicInverseConvolutionOperator_integrable η hc).norm
  convert hi using 1
  funext t
  simp only [Pi.sub_apply, pow_one]
  ring

theorem sonicInverseConvolutionOperator_mass {n : ℕ} (η : NaturalState n)
    (hc : 0 < η.2.2) :
    ((sonicInfinityEquiv η hc).symm : CollisionOperator n) +
      (∫ t, sonicInverseConvolutionOperator η hc t) = sonicSymbolInverseCLM η hc 0 := by
  have hh := sonicInverseConvolutionOperator_fourier η hc 0
  simpa [Real.fourier_eq] using hh

/-- The finite first moment constant for the actual BGK inverse. -/
def sonicInverseFirstMoment {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) : ℝ :=
  ∫ t, ‖sonicInverseConvolutionOperator η hc t‖ * |t|

theorem sonicInverseFirstMoment_nonneg {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :
    0 ≤ sonicInverseFirstMoment η hc := integral_nonneg fun t => mul_nonneg (norm_nonneg _) (abs_nonneg t)

/-- The slow-scale inverse differs from its zero-frequency matrix by `O(a)`.
The constant is an actual finite moment of the constructed inverse kernel. -/
theorem sonicInverse_slow_error {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (f f' : ℝ →ᵇ CollisionCoefficients n) (hd : ∀ x, HasDerivAt f (f' x) x) (a z : ℝ) :
    ‖(sonicInfinityEquiv η hc).symm (f z) +
        (∫ t, sonicInverseConvolutionOperator η hc t (f (z - a * t))) -
        sonicSymbolInverseCLM η hc 0 (f z)‖ ≤
      |a| * sonicInverseFirstMoment η hc * ‖f'‖ := by
  have hm := congrArg (fun A : CollisionOperator n => A (f z))
    (sonicInverseConvolutionOperator_mass η hc)
  change (sonicInfinityEquiv η hc).symm (f z) +
    (∫ t, sonicInverseConvolutionOperator η hc t) (f z) =
      sonicSymbolInverseCLM η hc 0 (f z) at hm
  rw [← hm]
  have he : (sonicInfinityEquiv η hc).symm (f z) +
      (∫ t, sonicInverseConvolutionOperator η hc t (f (z - a * t))) -
      ((sonicInfinityEquiv η hc).symm (f z) + (∫ t, sonicInverseConvolutionOperator η hc t) (f z)) =
      (∫ t, sonicInverseConvolutionOperator η hc t (f (z - a * t))) -
        (∫ t, sonicInverseConvolutionOperator η hc t) (f z) := by abel
  rw [he]
  exact operatorKernel_slow_error_of_hasDerivAt
    (sonicInverseConvolutionOperator_integrable η hc)
    (sonicInverseConvolutionOperator_first_moment η hc) f f' hd a z

end BGK

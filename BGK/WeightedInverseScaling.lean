module

public import BGK.WeightedInverseKernel
public import BGK.FourierDistributionIdentity

/-! # Reflection and normalization of the inverse Fourier representative -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory FourierTransform
open scoped Topology ENNReal

/-- Normalize an inverse Fourier representative to angular frequency. -/
def angularInverseKernel (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  (2 * Real.pi)⁻¹ • g (-x / (2 * Real.pi))

theorem integrable_angularInverseKernel {g : ℝ → ℂ} (hg : Integrable g) :
    Integrable (angularInverseKernel g) := by
  have hc : (2 * Real.pi) ≠ 0 := by positivity
  exact ((hg.comp_div hc).comp_neg).smul ((2 * Real.pi)⁻¹ : ℝ)

theorem fourier_normalized_div (g : ℝ → ℂ) {c : ℝ} (hc : 0 < c) (k : ℝ) :
    𝓕 (fun x => c⁻¹ • g (x / c)) k = 𝓕 g (c * k) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  calc
    _ = c⁻¹ • ∫ x : ℝ,
        Complex.exp (((-2 * Real.pi * (x / c) * (c * k) : ℝ) : ℂ) * Complex.I) • g (x / c) := by
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards [] with x
      rw [smul_comm]
      congr 2
      congr 2
      field_simp
    _ = c⁻¹ • (|c| • ∫ x : ℝ,
        Complex.exp (((-2 * Real.pi * x * (c * k) : ℝ) : ℂ) * Complex.I) • g x) := by
      congr 1
      exact Measure.integral_comp_div
        (fun x : ℝ => Complex.exp (((-2 * Real.pi * x * (c * k) : ℝ) : ℂ) * Complex.I) • g x) c
    _ = _ := by rw [abs_of_pos hc, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

theorem fourier_angularInverseKernel (g : ℝ → ℂ) (k : ℝ) :
    𝓕 (angularInverseKernel g) k = 𝓕⁻ g ((2 * Real.pi) * k) := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  have he : angularInverseKernel g = (fun x => (2 * Real.pi)⁻¹ • g (-(x / (2 * Real.pi)))) := by
    funext x
    simp only [angularInverseKernel, neg_div]
  rw [he]
  exact fourier_normalized_div (fun x => g (-x)) (by positivity : 0 < 2 * Real.pi) k

def sonicInverseKernelEntry {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) (i : CollisionIndex n) : ℝ → ℂ :=
  angularInverseKernel (sonicInverseFourierEntry η hc a i)

theorem sonicInverseKernelEntry_integrable {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) (i : CollisionIndex n) :
    Integrable (sonicInverseKernelEntry η hc a i) :=
  integrable_angularInverseKernel (sonicInverseFourierEntry_integrable η hc a i)

theorem sonicInverseFourierEntry_inverse {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) (i : CollisionIndex n) :
    (fun k => sonicInverseRemainder η hc k a i) =
      𝓕⁻ (sonicInverseFourierEntry η hc a i : ℝ → ℂ) := by
  apply continuous_eq_fourierInv_of_fourier_distribution_eq
    (continuous_iff_continuousAt.mpr fun k =>
      (hasDerivAt_sonicInverseRemainder_entry η hc a i k).continuousAt)
    (sonicInverseRemainder_entry_memLp_two η hc a i)
  exact sonicInverseFourierEntry_spec η hc a i

/-- Exact classical Fourier identity for the actual integrable inverse kernel. -/
theorem sonicInverseKernelEntry_fourier {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) (i : CollisionIndex n) (k : ℝ) :
    𝓕 (sonicInverseKernelEntry η hc a i) k =
      sonicInverseRemainder η hc ((2 * Real.pi) * k) a i := by
  rw [sonicInverseKernelEntry, fourier_angularInverseKernel,
    ← sonicInverseFourierEntry_inverse]

end BGK

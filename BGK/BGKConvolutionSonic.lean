module

public import BGK.BGKConvolutionFourier
public import BGK.SonicSymbol
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Matrix.Normed

/-! # The actual sonic factor is a constant plus a weighted L1 kernel

This constructs the density whose Fourier transform is the regularized
sonic symbol minus its invertible constant part. Inversion of this density
in the weighted convolution algebra is established in `BGKConvolutionWeightedInverse`.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology Matrix.Norms.Elementwise

def sonicConvolutionKernel {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) (i : CollisionIndex n) (r : ℝ) : ℂ :=
  velocityConvolutionKernel (bgkConvolutionWeight η 1 (a - fluxKernelProjection η hc a) i) r -
    velocityConvolutionKernel (bgkConvolutionWeight η 2 (fluxKernelProjection η hc a) i) r

theorem sonicConvolutionKernel_all_moments {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) (i : CollisionIndex n) (m : ℕ) :
    Integrable (fun r => sonicConvolutionKernel η hc a i r * (|r| ^ m : ℝ)) := by
  have hh := (bgkConvolutionKernel_all_moments hc 1 m (a - fluxKernelProjection η hc a) i).sub
    (bgkConvolutionKernel_all_moments hc 2 m (fluxKernelProjection η hc a) i)
  change Integrable (fun r => velocityConvolutionKernel (bgkConvolutionWeight η 1 (a - fluxKernelProjection η hc a) i) r * (|r| ^ m : ℝ) -
    velocityConvolutionKernel (bgkConvolutionWeight η 2 (fluxKernelProjection η hc a) i) r * (|r| ^ m : ℝ)) at hh
  simpa only [sonicConvolutionKernel, sub_mul, Pi.sub_apply] using hh

theorem sonicConvolutionKernel_fourier_integrable {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) (i : CollisionIndex n) (k : ℝ) :
    Integrable (fun r => sonicConvolutionKernel η hc a i r * complexMode k (-r)) := by
  have hh := (velocityConvolutionKernel_fourier_integrable
    (continuous_bgkConvolutionWeight η 1 (a - fluxKernelProjection η hc a) i)
    (bgkConvolutionWeight_norm_integrable hc 1 (a - fluxKernelProjection η hc a) i) k).sub
      (velocityConvolutionKernel_fourier_integrable (continuous_bgkConvolutionWeight η 2 (fluxKernelProjection η hc a) i)
        (bgkConvolutionWeight_norm_integrable hc 2 (fluxKernelProjection η hc a) i) k)
  change Integrable (fun r => velocityConvolutionKernel (bgkConvolutionWeight η 1 (a - fluxKernelProjection η hc a) i) r * complexMode k (-r) -
    velocityConvolutionKernel (bgkConvolutionWeight η 2 (fluxKernelProjection η hc a) i) r * complexMode k (-r)) at hh
  simpa only [sonicConvolutionKernel, sub_mul, Pi.sub_apply] using hh

theorem sonicInfinity_apply_decomposition {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) :
    sonicInfinityEquiv η hc a = -velocityMomentSymbol η 0 (a - fluxKernelProjection η hc a) +
      velocityMomentSymbol η 0 (fluxKernelProjection η hc a) := by
  change (velocityMomentSymbolL η hc 0) ((2 : ℂ) • fluxKernelProjection η hc a - a) =
    -(velocityMomentSymbolL η hc 0) (a - fluxKernelProjection η hc a) +
      (velocityMomentSymbolL η hc 0) (fluxKernelProjection η hc a)
  rw [map_sub, map_sub, map_smul]
  funext i
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- Exact constant-plus-density representation of the actual sonic symbol. -/
theorem sonicSymbol_convolution_representation {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (k : ℝ) (a : CollisionCoefficients n) (i : CollisionIndex n) :
    sonicSymbolL η hc k a i = sonicInfinityEquiv η hc a i +
      ∫ r, sonicConvolutionKernel η hc a i r * complexMode k (-r) := by
  rw [sonicSymbolL_apply, Pi.add_apply, kineticSymbol_convolution_representation hc,
    centerSymbol_convolution_representation hc, fluxKernelProjection_zero_flux,
    Pi.zero_apply, add_zero, sonicInfinity_apply_decomposition]
  simp only [sonicConvolutionKernel, sub_mul, Pi.add_apply, Pi.neg_apply]
  rw [integral_sub
    (velocityConvolutionKernel_fourier_integrable (continuous_bgkConvolutionWeight η 1 (a - fluxKernelProjection η hc a) i)
      (bgkConvolutionWeight_norm_integrable hc 1 (a - fluxKernelProjection η hc a) i) k)
    (velocityConvolutionKernel_fourier_integrable (continuous_bgkConvolutionWeight η 2 (fluxKernelProjection η hc a) i)
      (bgkConvolutionWeight_norm_integrable hc 2 (fluxKernelProjection η hc a) i) k)]
  ring

theorem integrable_polynomial_weight_of_moments {f : ℝ → ℂ}
    (hf : ∀ m : ℕ, Integrable (fun r => f r * (|r| ^ m : ℝ))) (m : ℕ) :
    Integrable (fun r => f r * ((1 + |r|) ^ m : ℝ)) := by
  have hi := integrable_finsetSum (Finset.range (m + 1))
    (fun j _ => (hf j).mul_const ((m.choose j : ℕ) : ℂ))
  convert hi using 1
  funext r
  simp only [Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_one]
  rw [add_comm (1 : ℂ), add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [one_pow, mul_one]
  ring

theorem sonicConvolutionKernel_weighted_integrable {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) (i : CollisionIndex n) (m : ℕ) :
    Integrable (fun r => sonicConvolutionKernel η hc a i r * ((1 + |r|) ^ m : ℝ)) :=
  integrable_polynomial_weight_of_moments (sonicConvolutionKernel_all_moments η hc a i) m

theorem sonicConvolutionKernel_weighted_norm_integrable {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) (i : CollisionIndex n) (m : ℕ) :
    Integrable (fun r => ‖sonicConvolutionKernel η hc a i r‖ * (1 + |r|) ^ m) := by
  have he (r : ℝ) : |(1 + |r|) ^ m| = (1 + |r|) ^ m := abs_of_nonneg (by positivity)
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, he] using
    (sonicConvolutionKernel_weighted_integrable η hc a i m).norm

def sonicConvolutionMatrix {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (r : ℝ) :
    Matrix (CollisionIndex n) (CollisionIndex n) ℂ :=
  fun i j => sonicConvolutionKernel η hc (Pi.single j 1) i r

theorem sonicConvolutionMatrix_weighted_integrable {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (m : ℕ) : Integrable (fun r => ((1 + |r|) ^ m : ℝ) • sonicConvolutionMatrix η hc r) := by
  apply integrable_pi_iff.mpr
  intro i
  apply integrable_pi_iff.mpr
  intro j
  change Integrable (fun r => ((1 + |r|) ^ m : ℝ) • sonicConvolutionKernel η hc (Pi.single j 1) i r)
  simpa only [Complex.real_smul, mul_comm] using
    sonicConvolutionKernel_weighted_integrable η hc (Pi.single j 1) i m

theorem sonicConvolutionMatrix_weighted_norm_integrable {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (m : ℕ) : Integrable (fun r => ‖sonicConvolutionMatrix η hc r‖ * (1 + |r|) ^ m) := by
  have he (r : ℝ) : |(1 + |r|) ^ m| = (1 + |r|) ^ m := abs_of_nonneg (by positivity)
  simpa only [norm_smul, Real.norm_eq_abs, he, mul_comm] using
    (sonicConvolutionMatrix_weighted_integrable η hc m).norm

theorem sonicConvolutionMatrix_fourier_entry {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (k : ℝ) (i j : CollisionIndex n) :
    sonicSymbolL η hc k (Pi.single j 1) i = sonicInfinityEquiv η hc (Pi.single j 1) i +
      ∫ r, sonicConvolutionMatrix η hc r i j * complexMode k (-r) :=
  sonicSymbol_convolution_representation η hc k (Pi.single j 1) i

end BGK

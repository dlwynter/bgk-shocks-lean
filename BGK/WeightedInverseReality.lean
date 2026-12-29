module

public import BGK.WeightedInverseScaling
public import BGK.SonicSymbolReality
public import BGK.BGKConvolutionInverse

/-! # Reality of the constructed spatial sonic kernels -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory FourierTransform Filter
open scoped Topology ComplexConjugate

theorem sonicInfinityEquiv_conj {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) :
    sonicInfinityEquiv η hc (collisionConj a) = collisionConj (sonicInfinityEquiv η hc a) := by
  change velocityMomentSymbol η 0 ((2 : ℂ) • fluxKernelProjection η hc (collisionConj a) - collisionConj a) =
    collisionConj (velocityMomentSymbol η 0 ((2 : ℂ) • fluxKernelProjection η hc a - a))
  rw [← velocityMomentSymbol_conj, fluxKernelProjection_conj]
  congr 1
  ext i
  norm_num [collisionConj]
  left
  exact (map_ofNat (starRingEnd ℂ) 2).symm

theorem sonicInfinityInverse_conj {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) :
    (sonicInfinityEquiv η hc).symm (collisionConj a) =
      collisionConj ((sonicInfinityEquiv η hc).symm a) := by
  apply (sonicInfinityEquiv η hc).injective
  rw [(sonicInfinityEquiv η hc).apply_symm_apply, sonicInfinityEquiv_conj,
    (sonicInfinityEquiv η hc).apply_symm_apply]

theorem sonicInverseRemainder_conj {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) (k : ℝ) :
    sonicInverseRemainder η hc (-k) (collisionConj a) =
      collisionConj (sonicInverseRemainder η hc k a) := by
  change sonicSymbolInverseCLM η hc (-k) (collisionConj a) -
    (sonicInfinityEquiv η hc).symm (collisionConj a) =
    collisionConj (sonicSymbolInverseCLM η hc k a - (sonicInfinityEquiv η hc).symm a)
  rw [sonicSymbolInverse_conj, sonicInfinityInverse_conj, collisionConj_sub]

theorem fourier_conj_neg (f : ℝ → ℂ) (k : ℝ) :
    𝓕 (fun x => conj (f x)) k = conj (𝓕 f (-k)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
  congr 2
  simp only [Complex.ofReal_neg, Complex.ofReal_mul]
  ring

theorem integrable_ae_eq_of_fourier_eq {f g : ℝ → ℂ}
    (hf : Integrable f) (hg : Integrable g) (heq : ∀ k, 𝓕 f k = 𝓕 g k) :
    f =ᵐ[volume] g := by
  have hz := integrable_ae_zero_of_fourier_zero (hf.sub hg) (fun k => ?_)
  · exact hz.mono fun x hx => sub_eq_zero.mp hx
  rw [Real.fourier_eq]
  simp only [Pi.sub_apply, smul_sub]
  rw [integral_sub ((Real.fourierIntegral_convergent_iff k).2 hf)
    ((Real.fourierIntegral_convergent_iff k).2 hg)]
  exact sub_eq_zero.mpr (heq k)

/-- Conjugation commutes almost everywhere with the actual inverse density. -/
theorem sonicInverseKernelEntry_conj {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) (i : CollisionIndex n) :
    sonicInverseKernelEntry η hc (collisionConj a) i =ᵐ[volume]
      (fun x => conj (sonicInverseKernelEntry η hc a i x)) := by
  apply integrable_ae_eq_of_fourier_eq
    (sonicInverseKernelEntry_integrable η hc (collisionConj a) i)
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp (sonicInverseKernelEntry_integrable η hc a i))
  intro k
  change 𝓕 (sonicInverseKernelEntry η hc (collisionConj a) i) k =
    𝓕 (fun x => conj (sonicInverseKernelEntry η hc a i x)) k
  rw [sonicInverseKernelEntry_fourier, fourier_conj_neg, sonicInverseKernelEntry_fourier]
  have h := congrFun (sonicInverseRemainder_conj η hc a (-(2 * Real.pi * k))) i
  simpa only [collisionConj, neg_neg, mul_neg] using h

theorem velocityConvolutionKernel_conj {n : ℕ} (w : Velocity n → ℂ) (r : ℝ) :
    velocityConvolutionKernel (fun ξ => conj (w ξ)) r = conj (velocityConvolutionKernel w r) := by
  rw [velocityConvolutionKernel, velocityConvolutionKernel, ← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall fun ξ => by simp only [map_mul, Complex.conj_ofReal]

theorem bgkConvolutionWeight_conj {n : ℕ} (η : NaturalState n) (p : ℕ)
    (a : CollisionCoefficients n) (i : CollisionIndex n) :
    bgkConvolutionWeight η p (collisionConj a) i =
      fun ξ => conj (bgkConvolutionWeight η p a i ξ) := by
  funext ξ
  simp only [bgkConvolutionWeight, collisionPolynomial_conj, map_mul, map_pow,
    map_add, map_one, Complex.conj_ofReal]

theorem sonicConvolutionKernel_conj {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) (i : CollisionIndex n) (r : ℝ) :
    sonicConvolutionKernel η hc (collisionConj a) i r =
      conj (sonicConvolutionKernel η hc a i r) := by
  simp only [sonicConvolutionKernel, fluxKernelProjection_conj, ← collisionConj_sub,
    bgkConvolutionWeight_conj, velocityConvolutionKernel_conj, map_sub]

@[simp] theorem collisionConj_basis {n : ℕ} (j : CollisionIndex n) :
    collisionConj (Pi.single j (1 : ℂ)) = Pi.single j 1 := by
  ext i
  by_cases h : i = j
  · subst i; simp [collisionConj]
  · simp [collisionConj, Pi.single_eq_of_ne h]

theorem collisionOperator_conj_of_basis {n : ℕ} (A : CollisionOperator n)
    (hA : ∀ j : CollisionIndex n,
      collisionConj (A (Pi.single j 1)) = A (Pi.single j 1)) (a : CollisionCoefficients n) :
    A (collisionConj a) = collisionConj (A a) := by
  have hrep (b : CollisionCoefficients n) : b = ∑ j, b j • (Pi.single j (1 : ℂ)) := by
    symm
    calc
      _ = ∑ j, Pi.single j (b j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← Pi.single_smul' j]
        simp only [smul_eq_mul, mul_one]
      _ = b := Finset.univ_sum_single b
  have hcoord (b : CollisionCoefficients n) (i : CollisionIndex n) :
      A b i = ∑ j, b j * A (Pi.single j 1) i := by
    conv_lhs => rw [hrep b, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  ext i
  change A (collisionConj a) i = conj (A a i)
  rw [hcoord, hcoord]
  simp only [collisionConj, map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [show conj (A (Pi.single j 1) i) = A (Pi.single j 1) i from congrFun (hA j) i]

theorem sonicConvolutionOperator_conj {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (r : ℝ) (a : CollisionCoefficients n) :
    sonicConvolutionOperator η hc r (collisionConj a) =
      collisionConj (sonicConvolutionOperator η hc r a) := by
  apply collisionOperator_conj_of_basis
  intro j
  ext i
  simp only [sonicConvolutionOperator_basis, collisionConj]
  have hh := sonicConvolutionKernel_conj η hc (Pi.single j 1) i r
  rw [collisionConj_basis] at hh
  exact hh.symm

/-- A single null set works for every coefficient vector. -/
theorem sonicInverseConvolutionOperator_conj {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :
    ∀ᵐ r, ∀ a : CollisionCoefficients n,
      sonicInverseConvolutionOperator η hc r (collisionConj a) =
        collisionConj (sonicInverseConvolutionOperator η hc r a) := by
  have hall : ∀ᵐ r, ∀ j i : CollisionIndex n,
      sonicInverseKernelEntry η hc (Pi.single j 1) i r =
        conj (sonicInverseKernelEntry η hc (Pi.single j 1) i r) := by
    apply ae_all_iff.mpr
    intro j
    apply ae_all_iff.mpr
    intro i
    change sonicInverseKernelEntry η hc (Pi.single j 1) i =ᵐ[volume]
      (fun x => conj (sonicInverseKernelEntry η hc (Pi.single j 1) i x))
    simpa only [collisionConj_basis] using sonicInverseKernelEntry_conj η hc (Pi.single j 1) i
  filter_upwards [hall] with r hr
  intro a
  apply collisionOperator_conj_of_basis
  intro j
  ext i
  simp only [sonicInverseConvolutionOperator_basis, collisionConj]
  exact (hr j i).symm

end BGK

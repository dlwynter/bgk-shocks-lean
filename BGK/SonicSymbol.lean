module

public import BGK.CenterSymbol
public import BGK.VelocityMomentHermitian
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # A regularized kinetic symbol invertible at every frequency

Project onto the actual kernel of the Gaussian flux matrix, along its range.
The resulting factor has no zero-frequency singularity.
Hermitian symmetry of the flux matrix and strict positivity of the second
velocity moment prove its invertibility at zero. This supplies the spectral
part of sonic factorization; it does not assert a Wiener convolution inverse.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set Bornology
open scoped Topology

theorem fluxKernel_isCompl_range {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :
    IsCompl (LinearMap.ker (velocityMomentSymbolL η hc 1))
      (LinearMap.range (velocityMomentSymbolL η hc 1)) := by
  apply (Submodule.isCompl_iff_disjoint _ _ ?_).mpr
  · apply Submodule.disjoint_def.mpr
    intro a ha hrange
    obtain ⟨b, hb⟩ := hrange
    have hh := velocityMoment_pair_kernel hc 1 ha b
    change velocityMomentSymbol η 1 b = a at hb
    rw [hb] at hh
    exact collisionPair_self_eq_zero hh
  · have he := (velocityMomentSymbolL η hc 1).finrank_range_add_finrank_ker
    omega

def fluxKernelProjection {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :
    CollisionCoefficients n →ₗ[ℂ] CollisionCoefficients n :=
  (LinearMap.ker (velocityMomentSymbolL η hc 1)).projection
    (LinearMap.range (velocityMomentSymbolL η hc 1)) (fluxKernel_isCompl_range η hc)

theorem fluxKernelProjection_zero_flux {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) :
    velocityMomentSymbol η 1 (fluxKernelProjection η hc a) = 0 := by
  have hm : fluxKernelProjection η hc a ∈ LinearMap.ker (velocityMomentSymbolL η hc 1) :=
    Submodule.projection_apply_mem _ a
  exact hm

theorem fluxKernelProjection_on_kernel {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    {a : CollisionCoefficients n} (ha : velocityMomentSymbol η 1 a = 0) :
    fluxKernelProjection η hc a = a :=
  Submodule.projection_apply_of_mem_left _ (LinearMap.mem_ker.mpr ha)

theorem fluxKernelProjection_idempotent {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) :
    fluxKernelProjection η hc (fluxKernelProjection η hc a) = fluxKernelProjection η hc a :=
  fluxKernelProjection_on_kernel η hc (fluxKernelProjection_zero_flux η hc a)

theorem fluxKernelProjection_on_range {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) : fluxKernelProjection η hc (velocityMomentSymbol η 1 a) = 0 :=
  (Submodule.projection_apply_eq_zero_iff (fluxKernel_isCompl_range η hc)).mpr ⟨a, rfl⟩

theorem fluxKernelProjection_conj {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) :
    fluxKernelProjection η hc (collisionConj a) = collisionConj (fluxKernelProjection η hc a) := by
  have hker : velocityMomentSymbol η 1 (collisionConj (fluxKernelProjection η hc a)) = 0 := by
    rw [velocityMomentSymbol_conj, fluxKernelProjection_zero_flux, collisionConj_zero]
  have hQ : a - fluxKernelProjection η hc a ∈ LinearMap.range (velocityMomentSymbolL η hc 1) :=
    Submodule.sub_projection_mem (fluxKernel_isCompl_range η hc) a
  obtain ⟨b, hb⟩ := hQ
  change velocityMomentSymbol η 1 b = a - fluxKernelProjection η hc a at hb
  have he : collisionConj a = collisionConj (fluxKernelProjection η hc a) +
      velocityMomentSymbol η 1 (collisionConj b) := by
    rw [velocityMomentSymbol_conj, hb, collisionConj_sub]
    abel
  rw [he, map_add, fluxKernelProjection_on_kernel η hc hker, fluxKernelProjection_on_range, add_zero]

def sonicSymbolL {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (k : ℝ) :
    CollisionCoefficients n →ₗ[ℂ] CollisionCoefficients n :=
  (kineticSymbolL η hc k).comp (LinearMap.id - fluxKernelProjection η hc) +
    (centerSymbolL η hc k).comp (fluxKernelProjection η hc)

theorem sonicSymbolL_apply {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (k : ℝ) (a : CollisionCoefficients n) :
    sonicSymbolL η hc k a = kineticSymbol η k (a - fluxKernelProjection η hc a) +
      centerSymbol η k (fluxKernelProjection η hc a) := rfl

/-- The exact Fourier factorization, without division by the frequency.
At nonzero frequency this is `H = L (Q + (1-ik)/(ik) P)`. -/
theorem sonicSymbol_identity {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (k : ℝ) (a : CollisionCoefficients n) :
    (Complex.I * (k : ℂ)) • sonicSymbolL η hc k a =
      kineticSymbolL η hc k ((Complex.I * (k : ℂ)) • (a - fluxKernelProjection η hc a) +
        (1 - Complex.I * (k : ℂ)) • fluxKernelProjection η hc a) := by
  have hh := centerSymbol_identity hc k (fluxKernelProjection η hc a)
  rw [fluxKernelProjection_zero_flux, sub_zero] at hh
  rw [map_add, map_smul, map_smul, sonicSymbolL_apply, smul_add]
  change _ + (Complex.I * (k : ℂ)) • centerSymbol η k (fluxKernelProjection η hc a) =
    _ + (1 - Complex.I * (k : ℂ)) • kineticSymbol η k (fluxKernelProjection η hc a)
  rw [hh]
  rfl

theorem sonicSymbol_zero {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) :
    sonicSymbolL η hc 0 a = velocityMomentSymbol η 1 a -
      velocityMomentSymbol η 2 (fluxKernelProjection η hc a) := by
  rw [sonicSymbolL_apply, kineticSymbol_zero, centerSymbol_zero hc]
  have hs : velocityMomentSymbol η 1 (a - fluxKernelProjection η hc a) =
      velocityMomentSymbol η 1 a - velocityMomentSymbol η 1 (fluxKernelProjection η hc a) :=
    (velocityMomentSymbolL η hc 1).map_sub _ _
  rw [hs, fluxKernelProjection_zero_flux]
  simp only [zero_add, sub_eq_add_neg, neg_zero, add_zero]

theorem sonicSymbol_nonzero_kernel {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    {k : ℝ} (hk : k ≠ 0) {a : CollisionCoefficients n} (ha : sonicSymbolL η hc k a = 0) : a = 0 := by
  have hh := sonicSymbol_identity η hc k a
  rw [ha, smul_zero] at hh
  have hb := kineticSymbol_kernel_eq_zero hc hk hh.symm
  have hP := congrArg (fluxKernelProjection η hc) hb
  simp only [map_add, map_smul, map_sub, fluxKernelProjection_idempotent,
    sub_self, smul_zero, zero_add, map_zero] at hP
  have hPa : fluxKernelProjection η hc a = 0 :=
    (smul_eq_zero.mp hP).resolve_left (kineticSymbolPrefactor_ne k)
  rw [hPa, sub_zero, smul_zero, add_zero] at hb
  exact (smul_eq_zero.mp hb).resolve_left (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hk))

/-- Strict Gaussian diffusion removes the complete zero-frequency kernel,
including a possible kernel of dimension greater than one. -/
theorem sonicSymbol_zero_kernel {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    {a : CollisionCoefficients n} (ha : sonicSymbolL η hc 0 a = 0) : a = 0 := by
  rw [sonicSymbol_zero] at ha
  have he := sub_eq_zero.mp ha
  have hp := velocityMoment_pair_kernel hc 1 (fluxKernelProjection_zero_flux η hc a) a
  rw [he] at hp
  have hPa : fluxKernelProjection η hc a = 0 := velocityEvenMoment_quadratic_eq_zero hc 1 hp
  have hAa : velocityMomentSymbol η 1 a = 0 := by
    rw [he, hPa]
    exact (velocityMomentSymbolL η hc 2).map_zero
  have hfix := fluxKernelProjection_on_kernel η hc hAa
  rw [hPa] at hfix
  exact hfix.symm

theorem sonicSymbolL_bijective {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (k : ℝ) :
    Function.Bijective (sonicSymbolL η hc k) := by
  have hinj : Function.Injective (sonicSymbolL η hc k) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    by_cases hk : k = 0
    · subst k
      exact sonicSymbol_zero_kernel η hc ha
    · exact sonicSymbol_nonzero_kernel η hc hk ha
  exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

/-- An actual inverse of the regularized finite-dimensional symbol at
every real frequency, including zero. No spectral assumption is supplied. -/
def sonicSymbolEquiv {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (k : ℝ) :
    CollisionCoefficients n ≃L[ℂ] CollisionCoefficients n :=
  (LinearEquiv.ofBijective (sonicSymbolL η hc k) (sonicSymbolL_bijective η hc k)).toContinuousLinearEquiv

theorem sonicSymbolEquiv_apply {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (k : ℝ) (a : CollisionCoefficients n) : sonicSymbolEquiv η hc k a = sonicSymbolL η hc k a := rfl

theorem continuous_sonicSymbol {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) : Continuous (fun k => sonicSymbolL η hc k a) :=
  (continuous_kineticSymbol hc _).add (continuous_centerSymbol hc _)

def sonicReflectionL {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :
    CollisionCoefficients n →ₗ[ℂ] CollisionCoefficients n :=
  (2 : ℂ) • fluxKernelProjection η hc - LinearMap.id

theorem sonicReflection_involutive {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :
    Function.Involutive (sonicReflectionL η hc) := by
  intro a
  change (2 : ℂ) • fluxKernelProjection η hc ((2 : ℂ) • fluxKernelProjection η hc a - a) -
    ((2 : ℂ) • fluxKernelProjection η hc a - a) = a
  rw [map_sub, map_smul, fluxKernelProjection_idempotent]
  funext i
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

def sonicInfinityEquiv {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :
    CollisionCoefficients n ≃L[ℂ] CollisionCoefficients n :=
  ((LinearEquiv.ofBijective (sonicReflectionL η hc)
    (sonicReflection_involutive η hc).bijective).toContinuousLinearEquiv).trans
      (velocityEvenMomentEquiv η hc 0)

theorem sonicSymbol_tendsto_infinity {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) :
    Tendsto (fun k => sonicSymbolL η hc k a) (cobounded ℝ) (𝓝 (sonicInfinityEquiv η hc a)) := by
  have ht := (kineticSymbol_tendsto_infinity hc (a - fluxKernelProjection η hc a)).add
    (centerSymbol_tendsto_infinity hc (fluxKernelProjection η hc a))
  rw [fluxKernelProjection_zero_flux, add_zero] at ht
  have he : -velocityMomentSymbol η 0 (a - fluxKernelProjection η hc a) +
      velocityMomentSymbol η 0 (fluxKernelProjection η hc a) = sonicInfinityEquiv η hc a := by
    change -(velocityMomentSymbolL η hc 0) (a - fluxKernelProjection η hc a) +
      (velocityMomentSymbolL η hc 0) (fluxKernelProjection η hc a) =
        (velocityMomentSymbolL η hc 0) ((2 : ℂ) • fluxKernelProjection η hc a - a)
    rw [map_sub, map_sub, map_smul]
    funext i
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, Pi.add_apply, smul_eq_mul]
    ring
  simpa only [sonicSymbolL_apply, he] using ht

end BGK

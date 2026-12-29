module

public import BGK.ConservativeCoordinateDerivative
public import BGK.EndpointFluxInverse

/-! # Actual constant BGK derivatives in conservative C₀ coordinates -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter
open scoped Topology ContDiff ZeroAtInfty BoundedContinuousFunction

def fullConservativePathMomentOperator {n : ℕ} (κ : ℝ) (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) (U : FluxPath) : CollisionMomentPaths n :=
  fullFluxPathMomentOperator κ hκ J (conservativeFluxPath (gasDimension n) U)

theorem conservativeFluxPath_constant {d : ℝ} (hd : d ≠ 0) {b : FluxState}
    (hy : 0 < b.1) :
    conservativeFluxPath d (constantFluxPath (fluxConservativeState d b).1
      (fluxConservativeState d b).2.1 (fluxConservativeState d b).2.2) =
        constantFluxPath b.1 b.2.1 b.2.2 := by
  have hρ : (constantFluxPath (fluxConservativeState d b).1
      (fluxConservativeState d b).2.1 (fluxConservativeState d b).2.2).1 ∈ PositiveScalarPaths :=
    ⟨_, one_div_pos.mpr hy, fun _ => le_rfl⟩
  have he (x : ℝ) := (conservativeFluxPath_eval d hρ x).trans (conservativeFluxState_left_inverse hd hy.ne')
  apply Prod.ext
  · apply BoundedContinuousFunction.ext; intro x; exact congrArg Prod.fst (he x)
  · apply Prod.ext
    · rfl
    · apply BoundedContinuousFunction.ext; intro x; exact congrArg (fun a : FluxState => a.2.2) (he x)

theorem fderiv_fullConservativePathMomentOperator {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) {U : FluxPath} (hU : U.1 ∈ PositiveScalarPaths)
    (hA : conservativeFluxPath (gasDimension n) U ∈ FluxPathGaussianDomain n κ) :
    fderiv ℝ (fullConservativePathMomentOperator κ hκ J) U =
      (fderiv ℝ (fullFluxPathMomentOperator κ hκ J) (conservativeFluxPath (gasDimension n) U)).comp
        (fderiv ℝ (conservativeFluxPath (gasDimension n)) U) := by
  exact (((contDiffAt_fullFluxPathMomentOperator hκ J hA).differentiableAt (by simp)).hasFDerivAt.comp U
    ((contDiffAt_conservativeFluxPath (gasDimension n) hU).differentiableAt (by simp)).hasFDerivAt).fderiv

def nonsonicConservativeC0Equiv {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {b : FluxState} (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hj : b.2.1 ≠ 0)
    (hY : fluxEnergyY n b ≠ 0)
    (hA : constantFluxPath b.1 b.2.1 b.2.2 ∈ FluxPathGaussianDomain n κ) :
    ConservativeDeviation ≃L[ℝ] ConservativeDeviation :=
  (conservativeFluxC0DerivativeEquiv (lt_of_lt_of_le zero_lt_one (gasDimension_ge_one n)).ne' hy.ne').trans
    (nonsonicPhysicalFluxC0Equiv hκ hy hp hj hY hA)

/-- The isomorphism is the original conservative-coordinate derivative on
all C₀ inputs, with the actual BGK equation on the right. -/
theorem nonsonicConservativeC0Equiv_actual {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {b : FluxState} (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hj : b.2.1 ≠ 0)
    (hY : fluxEnergyY n b ≠ 0)
    (hA : constantFluxPath b.1 b.2.1 b.2.2 ∈ FluxPathGaussianDomain n κ)
    (J : CollisionIndex n → ℝ) (w : ConservativeDeviation) :
    splitConservativePathL (nonsonicConservativeC0Equiv hκ hy hp hj hY hA w).toBCF =
      longitudinalMomentPathL n (fderiv ℝ (fullConservativePathMomentOperator κ hκ J)
        (constantFluxPath (fluxConservativeState (gasDimension n) b).1
          (fluxConservativeState (gasDimension n) b).2.1 (fluxConservativeState (gasDimension n) b).2.2)
        (splitConservativePathL w.toBCF)) := by
  let d := gasDimension n
  have hd : d ≠ 0 := (lt_of_lt_of_le zero_lt_one (gasDimension_ge_one n)).ne'
  have hρ : (constantFluxPath (fluxConservativeState d b).1
      (fluxConservativeState d b).2.1 (fluxConservativeState d b).2.2).1 ∈ PositiveScalarPaths :=
    ⟨_, one_div_pos.mpr hy, fun _ => le_rfl⟩
  have hG : conservativeFluxPath d (constantFluxPath (fluxConservativeState d b).1
      (fluxConservativeState d b).2.1 (fluxConservativeState d b).2.2) ∈ FluxPathGaussianDomain n κ := by
    rw [conservativeFluxPath_constant hd hy]
    exact hA
  rw [fderiv_fullConservativePathMomentOperator hκ J hρ hG,
    conservativeFluxPath_constant hd hy]
  change splitConservativePathL (nonsonicPhysicalFluxC0Equiv hκ hy hp hj hY hA
    (conservativeFluxC0DerivativeEquiv hd hy.ne' w)).toBCF = _
  rw [nonsonicPhysicalFluxC0Equiv_actual hκ hy hp hj hY hA J,
    conservativeFluxC0DerivativeEquiv_actual hd hy]
  rfl

/-- Existence of the actual conservative endpoint inverse. All analytic
Gaussian-band hypotheses are constructed from the physical state. -/
theorem exists_nonsonicConservativeC0_isomorphism (n : ℕ) {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hj : b.2.1 ≠ 0)
    (hY : fluxEnergyY n b ≠ 0) :
    ∃ (κ : ℝ) (hκ : 0 < κ),
      constantFluxPath b.1 b.2.1 b.2.2 ∈ FluxPathGaussianDomain n κ ∧
      ∃ E : ConservativeDeviation ≃L[ℝ] ConservativeDeviation,
        ∀ (J : CollisionIndex n → ℝ) (w : ConservativeDeviation),
          splitConservativePathL (E w).toBCF = longitudinalMomentPathL n
            (fderiv ℝ (fullConservativePathMomentOperator κ hκ J)
              (constantFluxPath (fluxConservativeState (gasDimension n) b).1
                (fluxConservativeState (gasDimension n) b).2.1 (fluxConservativeState (gasDimension n) b).2.2)
              (splitConservativePathL w.toBCF)) := by
  obtain ⟨κ, hκ, hA⟩ := exists_constantFluxGaussianBand n hy hp
  exact ⟨κ, hκ, hA, nonsonicConservativeC0Equiv hκ hy hp hj hY hA,
    nonsonicConservativeC0Equiv_actual hκ hy hp hj hY hA⟩

end BGK

module

public import BGK.TransverseReduction

/-! # Transverse symmetry of the canonical BGK shock

The canonical reconstruction depends on velocity only through its normal
component and squared speed. This states transverse rotation invariance
without imposing any symmetry on the admissible-profile definition.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter

theorem squaredSpeed_sub_normalMean {n : ℕ} (ξ : Velocity n) (u : ℝ) :
    squaredSpeed (ξ - normalMean n u) = squaredSpeed ξ - 2 * u * ξ 0 + u ^ 2 := by
  simp only [squaredSpeed, Pi.sub_apply, normalMean, Fin.sum_univ_succ,
    ite_true, Fin.succ_ne_zero, ite_false, sub_zero]
  ring

namespace CompactMaxwellianPath

variable {n : ℕ} {p : CompactMaxwellianPath n} {Ma : ℝ}

theorem IsShockMomentPath.mean_normal (hp : p.IsShockMomentPath Ma) (x : ℝ) :
    p.mean x = normalMean n (p.mean x 0) := by
  funext i
  by_cases hi : i = 0
  · simp only [hi, normalMean, ite_true]
  · simpa only [normalMean, ite_eq_right hi, Pi.zero_apply] using congrFun (hp.transverse_mean_zero i hi) x

theorem IsShockMomentPath.source_isotropic (hp : p.IsShockMomentPath Ma) (x : ℝ)
    {ξ η : Velocity n} (hv : ξ 0 = η 0) (hE : squaredSpeed ξ = squaredSpeed η) :
    p.source x ξ = p.source x η := by
  unfold source maxwellian
  rw [hp.mean_normal x, squaredSpeed_sub_normalMean, squaredSpeed_sub_normalMean, hv, hE]

theorem IsShockMomentPath.reconstruct_isotropic (hp : p.IsShockMomentPath Ma) (x : ℝ)
    {ξ η : Velocity n} (hv : ξ 0 = η 0) (hE : squaredSpeed ξ = squaredSpeed η) :
    p.reconstruct x ξ = p.reconstruct x η := by
  unfold reconstruct transportAverage exponentialAverage
  apply integral_congr_ae
  exact Eventually.of_forall fun s => by
    change Real.exp (-s) * p.source (x - ξ 0 * s) ξ = Real.exp (-s) * p.source (x - η 0 * s) η
    rw [hv, hp.source_isotropic _ hv hE]

end CompactMaxwellianPath

/-- Every admissible shock has an admissible representative with full
pointwise transverse rotation invariance. -/
theorem AdmissibleProfile.exists_transversely_isotropic_representative
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma) :
    ∃ g : ℝ → Velocity n → ℝ, AdmissibleProfile n Ma g ∧
      (∀ x, f x =ᵐ[velocityMeasure n] g x) ∧
      ∀ x ξ η, ξ 0 = η 0 → squaredSpeed ξ = squaredSpeed η → g x ξ = g x η := by
  obtain ⟨p, hp, he⟩ := hf.exists_shockMomentPath hMa
  exact ⟨p.reconstruct, hp.admissible hMa, he, fun x _ _ hv hE => hp.reconstruct_isotropic x hv hE⟩

end BGK

module

public import BGK.FiniteMachPhysicalBounds

/-! # Canonical representatives with one common physical range -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

/-- The constants stored in the reconstruction domain can be chosen
uniformly over the entire admissible class on a fixed finite Mach interval. This makes the
Gaussian envelopes genuinely common across sequences and translations. -/
theorem exists_uniform_finiteMach_canonical_paths (n : ℕ) {Ma₀ Ma₁ : ℝ}
    (hMa₀ : 1 < Ma₀) (horder : Ma₀ ≤ Ma₁) :
    ∃ H θ A : ℝ, 0 < H ∧ 0 < θ ∧ 0 < A ∧
      ∀ Ma ∈ Icc Ma₀ Ma₁, ∀ f : ℝ → Velocity n → ℝ,
        AdmissibleProfile n Ma f → ∃ p : CompactMaxwellianPath n,
          p.IsShockMomentPath Ma ∧
          p.densityCeiling = H ∧ p.speedSquaredCeiling = A ∧
          p.temperatureFloor = θ ∧ p.temperatureCeiling = A ∧
          (∀ x, (1 : ℝ) / 2 ≤ p.rho x) ∧
          (∀ x, f x =ᵐ[velocityMeasure n] p.reconstruct x) := by
  obtain ⟨H, θ, A, hH, hθ, hA, hb⟩ := exists_uniform_finiteMach_physical_bounds n hMa₀ horder
  refine ⟨H, θ, A, hH, hθ, hA, fun Ma hMI f hf => ?_⟩
  have hMa : 1 < Ma := hMa₀.trans_le hMI.1
  obtain ⟨p, hp, he⟩ := hf.exists_shockMomentPath hMa
  have hρ (x : ℝ) : density (f x) = p.rho x :=
    (density_congr_ae (he x)).trans (hp.momentsMatch.density_eq x)
  have hu (x : ℝ) : meanVelocity (f x) = p.mean x :=
    (meanVelocity_congr_ae (he x)).trans (hp.momentsMatch.mean_eq x)
  have ht (x : ℝ) : temperature (f x) = p.temp x :=
    (temperature_congr_ae (he x)).trans (hp.momentsMatch.temperature_eq x)
  have hh (x : ℝ) : (1 : ℝ) / 2 ≤ p.rho x ∧ p.rho x ≤ H ∧ squaredSpeed (p.mean x) ≤ A ∧
      θ ≤ p.temp x ∧ p.temp x ≤ A := by
    simpa only [hρ, hu, ht] using hb Ma hMI f hf x
  let q : CompactMaxwellianPath n :=
    { p with
      densityCeiling := H
      speedSquaredCeiling := A
      temperatureFloor := θ
      temperatureCeiling := A
      floor_pos := hθ
      rho_le := fun x => (hh x).2.1
      speed_le := fun x => (hh x).2.2.1
      floor_le := fun x => (hh x).2.2.2.1
      temp_le := fun x => (hh x).2.2.2.2 }
  have hq : q.IsShockMomentPath Ma := by
    constructor
    · exact ⟨hp.1.rho_minus, hp.1.mean_minus, hp.1.temp_minus,
        hp.1.rho_plus, hp.1.mean_plus, hp.1.temp_plus⟩
    · intro x i
      have hs : q.source = p.source := by funext y ξ; rfl
      have hr : q.reconstruct = p.reconstruct := by
        funext y ξ
        unfold CompactMaxwellianPath.reconstruct
        rw [hs]
      unfold CompactMaxwellianPath.momentOperator
      rw [hs, hr]
      exact hp.2 x i
  have hr : q.reconstruct = p.reconstruct := by
    funext y ξ
    rfl
  refine ⟨q, hq, rfl, rfl, rfl, rfl, fun x => (hh x).1, ?_⟩
  simpa only [hr] using he

end BGK

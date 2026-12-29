module

public import BGK.ConservativeChartKernel

/-! # Actual weak starting zeros and injectivity in the original C₀ space -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology BoundedContinuousFunction ZeroAtInfty

namespace FluxShockData
variable {n : ℕ} {κ : ℝ} {hκ : 0 < κ} {Ma : ℝ}

theorem conservativeChartPath_deviation (q : FluxShockData n κ hκ (upstreamSpeed n Ma)) :
    conservativeChartPath n (Ma, q.compactPath_isShockMomentPath.conservativeDeviation) = q.path := by
  let z : ℝ × ConservativeDeviation := (Ma, q.compactPath_isShockMomentPath.conservativeDeviation)
  have hs : splitConservativePathL (conservativeStatePathBCF n z) =
      fluxConservativePath (gasDimension n) q.path := by
    apply fluxPath_eq_of_evaluation
    intro x
    change conservativeStatePath n z x = _
    rw [conservativeStatePath_eq_of_deviation q.compactPath_isShockMomentPath rfl]
    simp only [fluxEvaluationL_apply]
    rw [fluxConservativePath_apply _ q.physical.1 x]
    change conservativePhysicalState ((fluxCompactPath q.path q.physical.1).physicalState x) = _
    rw [show (fluxCompactPath q.path q.physical.1).physicalState x =
      fluxPhysicalState n (fluxEvaluationL x q.path) from fluxCompactPath_state q.physical.1 x]
    exact conservativePhysicalState_fluxPhysicalState n
      (b := fluxEvaluationL x q.path) (positiveScalarPath_pos q.physical.1.1 x).ne'
  change conservativeFluxPath (gasDimension n) (splitConservativePathL (conservativeStatePathBCF n z)) = _
  rw [hs, conservativeFluxPath_left_inverse
    (lt_of_lt_of_le zero_lt_one (gasDimension_ge_one n)).ne' q.physical.1.1]

theorem bordered_zero_of_phase (q : FluxShockData n κ hκ (upstreamSpeed n Ma))
    (hMa : 1 < Ma) (hp : q.path.1 0 = sonicVolume (gasDimension n) (upstreamSpeed n Ma)) :
    (Ma, q.compactPath_isShockMomentPath.conservativeDeviation) ∈ ConservativeContinuationDomain n ∧
      borderedBGKMap n (Ma, q.compactPath_isShockMomentPath.conservativeDeviation) = 0 := by
  apply mem_complete_borderedBGKMap_zero hMa (Ma₁ := Ma)
  apply (mem_completePhasedBGKZeroSet_iff_moment hMa _).mpr
  refine ⟨⟨le_rfl, le_rfl⟩, q.compactPath, q.compactPath_isShockMomentPath, ?_, rfl⟩
  have hs := congrArg Prod.fst (fluxCompactPath_state (n := n) q.physical.1 0)
  change q.compactPath.rho 0 = 1 / q.path.1 0 at hs
  rw [hs, one_div_one_div, hp]

end FluxShockData

/-- In every dimension a nontrivial weak Mach interval has actual phased
BGK zeros whose bordered derivatives are injective on the original full
continuous C₀ space. Surjectivity is not asserted by this theorem. -/
theorem exists_uniform_weak_bordered_injective (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Ma : ℝ, 1 < Ma → Ma < 1 + δ →
      ∃ w : ConservativeDeviation,
        (Ma, w) ∈ ConservativeContinuationDomain n ∧
        borderedBGKMap n (Ma, w) = 0 ∧
        Function.Injective (borderedBGKDerivative n (Ma, w)) := by
  obtain ⟨κ, hκ, δ, hδ, hshock⟩ := exists_uniform_BGK_phase_kernel_shock n
  have hms := (upstreamSpeed_sonic n).1
  refine ⟨δ / upstreamSpeed n 1, div_pos hδ hms, fun Ma hMa hMaδ => ?_⟩
  have he : upstreamSpeed n Ma = upstreamSpeed n 1 * Ma := by simp only [upstreamSpeed, mul_one]
  have hl : upstreamSpeed n 1 < upstreamSpeed n Ma := by rw [he]; nlinarith
  have hr := (upstreamSpeed_mem_sonic_interval hMa.le hMaδ.le).2
  obtain ⟨q, hp, hk⟩ := hshock (upstreamSpeed n Ma) ⟨hl, hr⟩
  obtain ⟨hz, heq⟩ := q.bordered_zero_of_phase hMa hp
  refine ⟨q.compactPath_isShockMomentPath.conservativeDeviation, hz, heq, ?_⟩
  apply borderedBGKDerivative_injective_of_flux_kernel hκ hz
  · rw [q.conservativeChartPath_deviation]
    exact q.physical
  · rw [q.conservativeChartPath_deviation]
    exact hk

end BGK

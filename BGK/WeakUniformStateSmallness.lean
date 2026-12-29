module

public import BGK.SonicCompactness
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Uniform sonic smallness for every original admissible weak shock

Failure of uniform smallness would give translated profiles staying away
from the sonic state at the origin. The proved common range, compactness,
BGK closure and sonic classification contradict this.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

/-- The physical state of EVERY admissible weak shock tends uniformly in
space to the sonic upstream state. No proximity, regularity, or contraction
ball hypothesis is added to admissibility. -/
theorem exists_uniform_weak_state_smallness (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Ma : ℝ, 1 < Ma → Ma < 1 + δ →
      ∀ f : ℝ → Velocity n → ℝ, AdmissibleProfile n Ma f → ∀ x : ℝ,
        ‖(density (f x), (meanVelocity (f x), temperature (f x))) - sonicUpstreamPhysicalState n‖ < ε := by
  classical
  obtain ⟨δ₀, H, θ, hδ₀, _, _, hc⟩ := exists_uniform_weak_canonical_paths n
  by_contra h
  push Not at h
  have hbad (k : ℕ) : ∃ (Ma : ℝ) (f : ℝ → Velocity n → ℝ) (x : ℝ),
      1 < Ma ∧ Ma < 1 + δ₀ ∧ Ma < 1 + 1 / ((k : ℝ) + 1) ∧ AdmissibleProfile n Ma f ∧
        ε ≤ ‖(density (f x), (meanVelocity (f x), temperature (f x))) - sonicUpstreamPhysicalState n‖ := by
    obtain ⟨Ma, hMa, hMδ, f, hf, x, hx⟩ := h (min δ₀ (1 / ((k : ℝ) + 1))) (lt_min hδ₀ (by positivity))
    exact ⟨Ma, f, x, hMa, hMδ.trans_le (add_le_add le_rfl (min_le_left _ _)),
      hMδ.trans_le (add_le_add le_rfl (min_le_right _ _)), hf, hx⟩
  choose Ma f x hMa hMδ hMsmall hf hlarge using hbad
  choose p hp hpρ hpu hpl hpt hpf he using fun k => hc (Ma k) (hMa k) (hMδ k) (f k) (hf k)
  let q : ℕ → CompactMaxwellianPath n := fun k => (p k).translated (x k)
  have hq (k : ℕ) : (q k).IsShockMomentPath (Ma k) := (hp k).translated (x k)
  have hqρ (k : ℕ) : (q k).densityCeiling = (q 0).densityCeiling := (hpρ k).trans (hpρ 0).symm
  have hqu (k : ℕ) : (q k).speedSquaredCeiling = (q 0).speedSquaredCeiling := (hpu k).trans (hpu 0).symm
  have hql (k : ℕ) : (q k).temperatureFloor = (q 0).temperatureFloor := (hpl k).trans (hpl 0).symm
  have hqt (k : ℕ) : (q k).temperatureCeiling = (q 0).temperatureCeiling := (hpt k).trans (hpt 0).symm
  have hqf (k : ℕ) (y : ℝ) : (1 : ℝ) / 2 ≤ (q k).rho y := hpf k (y + x k)
  have hsonic : Tendsto Ma atTop (𝓝 1) := by
    have hz : Tendsto (fun k => Ma k - 1) atTop (𝓝 0) :=
      squeeze_zero (fun k => sub_nonneg.mpr (hMa k).le) (fun k => by linarith [hMsmall k])
        tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [sub_add_cancel, zero_add] using hz.add_const 1
  obtain ⟨φ, _, hlim⟩ := CompactMaxwellianPath.exists_sonic_physical_subsequence q Ma hq hMa hsonic
    (by norm_num : (0 : ℝ) < 1 / 2) hqf hqρ hqu hql hqt
  have hstate (k : ℕ) :
      (density (f k (x k)), (meanVelocity (f k (x k)), temperature (f k (x k)))) = (q k).physicalState 0 := by
    rw [density_congr_ae (he k (x k)), meanVelocity_congr_ae (he k (x k)), temperature_congr_ae (he k (x k)),
      (hp k).momentsMatch.density_eq, (hp k).momentsMatch.mean_eq, (hp k).momentsMatch.temperature_eq]
    simp only [q, CompactMaxwellianPath.physicalState, CompactMaxwellianPath.translated, zero_add]
  have hlarge' (k : ℕ) : ε ≤ ‖(q k).physicalState 0 - sonicUpstreamPhysicalState n‖ := by
    rw [← hstate k]
    exact hlarge k
  have hz : Tendsto (fun k => ‖(q (φ k)).physicalState 0 - sonicUpstreamPhysicalState n‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using ((hlim 0).sub_const (sonicUpstreamPhysicalState n)).norm
  exact (not_le_of_gt hε) (ge_of_tendsto' hz (fun k => hlarge' (φ k)))

end BGK

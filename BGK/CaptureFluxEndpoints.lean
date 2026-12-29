module

public import BGK.PathOrbitRegularity

/-! # Flux-chart endpoints and uniform continuity of every shock path -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology BoundedContinuousFunction

theorem physicalFluxCoordinates_fluxPhysicalState (n : ℕ) (b : FluxState)
    (hb : b.1 ≠ 0) : physicalFluxCoordinates (fluxPhysicalState n b) = b := by
  rcases b with ⟨v, j, P⟩
  simp only [physicalFluxCoordinates, fluxPhysicalState, normalMean, ↓reduceIte,
    one_div_one_div, fluxChartTemperature]
  refine Prod.ext rfl ?_
  apply Prod.ext <;> dsimp at * <;> field_simp [hb] <;> ring

namespace CompactMaxwellianPath
variable {n : ℕ} {p : CompactMaxwellianPath n} {Ma : ℝ}

theorem captureFluxPath_tendsto_of_state_tendsto {l : Filter ℝ} {b : NaturalState n}
    {r : ℝ} (hr : 0 < r) (hf : ∀ x, r ≤ p.rho x) (hb : 0 < b.1)
    (hlim : Tendsto p.physicalState l (𝓝 b)) :
    Tendsto (fun x => fluxEvaluationL x p.captureFluxPath) l
      (𝓝 (physicalFluxCoordinates b)) := by
  simp only [p.captureFluxPath_apply hr hf]
  exact (contDiffAt_physicalFluxCoordinates hb).continuousAt.tendsto.comp hlim

theorem IsShockMomentPath.captureFluxPath_limits (hp : p.IsShockMomentPath Ma) (hMa : 1 < Ma) :
    Tendsto (fun x => fluxEvaluationL x p.captureFluxPath) atBot
      (𝓝 (1, (upstreamSpeed n Ma, momentumFlux (upstreamSpeed n Ma)))) ∧
    Tendsto (fun x => fluxEvaluationL x p.captureFluxPath) atTop
      (𝓝 (downstreamVolume (gasDimension n) (upstreamSpeed n Ma),
        (upstreamSpeed n Ma, momentumFlux (upstreamSpeed n Ma)))) := by
  obtain ⟨r, hr, hf⟩ := hp.density_floor hMa
  have hl := captureFluxPath_tendsto_of_state_tendsto hr hf (by norm_num : (0 : ℝ) < 1)
    (hp.1.rho_minus.prodMk_nhds (hp.1.mean_minus.prodMk_nhds hp.1.temp_minus))
  have hy := downstream_volume_pos (gasDimension_ge_one n) (upstream_supersonic n hMa).1
  have ht := captureFluxPath_tendsto_of_state_tendsto hr hf (one_div_pos.mpr hy)
    (hp.1.rho_plus.prodMk_nhds (hp.1.mean_plus.prodMk_nhds hp.1.temp_plus))
  constructor
  · simpa [physicalFluxCoordinates, normalMean, momentumFlux] using hl
  · have he := physicalFluxCoordinates_fluxPhysicalState n
      (downstreamVolume (gasDimension n) (upstreamSpeed n Ma),
        (upstreamSpeed n Ma, momentumFlux (upstreamSpeed n Ma))) hy.ne'
    change physicalFluxCoordinates
      (1 / downstreamVolume (gasDimension n) (upstreamSpeed n Ma),
        (normalMean n (upstreamSpeed n Ma * downstreamVolume (gasDimension n) (upstreamSpeed n Ma)),
          fluxTemperature (upstreamSpeed n Ma) (downstreamVolume (gasDimension n) (upstreamSpeed n Ma)))) = _ at he
    rw [he] at ht
    exact ht

theorem IsShockMomentPath.captureFluxPath_uniformContinuous
    (hp : p.IsShockMomentPath Ma) (hMa : 1 < Ma) : FluxUniformContinuous p.captureFluxPath := by
  obtain ⟨hl, hr⟩ := hp.captureFluxPath_limits hMa
  exact ⟨uniformContinuous_of_path_two_limits _ hl.fst_nhds hr.fst_nhds,
    uniformContinuous_of_path_two_limits _ hl.snd_nhds.fst_nhds hr.snd_nhds.fst_nhds,
    uniformContinuous_of_path_two_limits _ hl.snd_nhds.snd_nhds hr.snd_nhds.snd_nhds⟩

theorem IsShockMomentPath.captureDeviation_uniformContinuous
    (hp : p.IsShockMomentPath Ma) (hMa : 1 < Ma) :
    FluxUniformContinuous (p.captureFluxPath - sonicFluxPath n (upstreamSpeed n Ma)) :=
  (hp.captureFluxPath_uniformContinuous hMa).sub (fluxUniformContinuous_sonicFluxPath _ _)

end CompactMaxwellianPath
end BGK

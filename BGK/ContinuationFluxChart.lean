module

public import BGK.ConservativeSourcePath
public import BGK.CaptureFluxEndpoints

/-! # Identification of continuation sources with the actual Gaussian flux chart -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter MeasureTheory
open scoped Topology ZeroAtInfty BoundedContinuousFunction

theorem continuationSourcePath_density_floor {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) :
    ∃ r : ℝ, 0 < r ∧ ∀ x, r ≤ (continuationSourcePath hz).rho x := by
  let p := continuationSourcePath hz
  have he := continuationSourcePath_endpoints hz
  exact positive_lower_bound_of_two_limits p.continuous_rho p.positive_rho zero_lt_one
    (one_div_pos.mpr (downstream_volume_pos (gasDimension_ge_one n) (upstream_supersonic n hz.1).1))
    he.rho_minus he.rho_plus

theorem continuationSourcePath_normal {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) (x : ℝ) :
    (continuationSourcePath hz).mean x = normalMean n ((continuationSourcePath hz).mean x 0) := by
  have h := continuationSourcePath_mean_normal hz x
  have h0 := congrFun h 0
  simp only [normalMean, ite_true] at h0
  rw [h0]
  exact h

def continuationFluxPath {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) : FluxPath := (continuationSourcePath hz).captureFluxPath

theorem continuationFluxPath_mem {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) : continuationFluxPath hz ∈ FluxPathDomain := by
  obtain ⟨r, hr, hf⟩ := continuationSourcePath_density_floor hz
  exact (continuationSourcePath hz).captureFluxPath_mem hr hf

theorem continuationFluxPath_physical {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) (x : ℝ) :
    fluxPhysicalState n (fluxEvaluationL x (continuationFluxPath hz)) =
      (continuationSourcePath hz).physicalState x := by
  obtain ⟨r, hr, hf⟩ := continuationSourcePath_density_floor hz
  exact (continuationSourcePath hz).captureFluxPath_physical hr hf (continuationSourcePath_normal hz) x

theorem exists_continuationGaussianBand {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) :
    ∃ κ : ℝ, 0 < κ ∧ continuationFluxPath hz ∈ FluxPathGaussianDomain n κ := by
  obtain ⟨κ, hκ, hA⟩ := physicalNaturalPath_exists_interior
    (fluxPhysicalComponents_mem (n := n) (continuationFluxPath_mem hz))
  exact ⟨κ, hκ, continuationFluxPath_mem hz, hA⟩

theorem fullFluxPathMomentOperator_eq_compact {n : ℕ} {κ Ma : ℝ} (hκ : 0 < κ)
    (p : CompactMaxwellianPath n) {A : FluxPath} (hA : A ∈ FluxPathGaussianDomain n κ)
    (hphy : ∀ x, fluxPhysicalState n (fluxEvaluationL x A) = p.physicalState x)
    (i : CollisionIndex n) (x : ℝ) :
    fullFluxPathMomentOperator κ hκ (shockCollisionFlux n (upstreamSpeed n Ma)) A i x =
      p.momentOperator (upstreamFlux n Ma) x (collisionMomentIndex i) := by
  change naturalMomentOperator κ hκ (collisionMomentIndex i)
    (shockCollisionFlux n (upstreamSpeed n Ma) i) (fluxNaturalPath n A) x = _
  rw [← upstreamFlux_collision n Ma i]
  apply naturalMomentOperator_eq_physical hκ p (naturalPathInterior_valid hA.2)
  intro y
  rw [fluxNaturalPath_eq_state hA.1]
  unfold fluxNaturalState
  rw [hphy y]
  rfl

theorem continuationFluxPath_limits {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) :
    Tendsto (fun x => fluxEvaluationL x (continuationFluxPath hz)) atBot
      (𝓝 (1, (upstreamSpeed n z.1, momentumFlux (upstreamSpeed n z.1)))) ∧
    Tendsto (fun x => fluxEvaluationL x (continuationFluxPath hz)) atTop
      (𝓝 (downstreamVolume (gasDimension n) (upstreamSpeed n z.1),
        (upstreamSpeed n z.1, momentumFlux (upstreamSpeed n z.1)))) := by
  obtain ⟨r, hr, hf⟩ := continuationSourcePath_density_floor hz
  let p := continuationSourcePath hz
  have he := continuationSourcePath_endpoints hz
  have hm := p.captureFluxPath_tendsto_of_state_tendsto hr hf zero_lt_one
    (he.rho_minus.prodMk_nhds (he.mean_minus.prodMk_nhds he.temp_minus))
  have hy := downstream_volume_pos (gasDimension_ge_one n) (upstream_supersonic n hz.1).1
  have hp := p.captureFluxPath_tendsto_of_state_tendsto hr hf (one_div_pos.mpr hy)
    (he.rho_plus.prodMk_nhds (he.mean_plus.prodMk_nhds he.temp_plus))
  constructor
  · simpa [physicalFluxCoordinates, normalMean, momentumFlux, continuationFluxPath, p] using hm
  · have hh := physicalFluxCoordinates_fluxPhysicalState n
      (downstreamVolume (gasDimension n) (upstreamSpeed n z.1),
        (upstreamSpeed n z.1, momentumFlux (upstreamSpeed n z.1))) hy.ne'
    change physicalFluxCoordinates (1 / downstreamVolume (gasDimension n) (upstreamSpeed n z.1),
      (normalMean n (upstreamSpeed n z.1 * downstreamVolume (gasDimension n) (upstreamSpeed n z.1)),
        fluxTemperature (upstreamSpeed n z.1) (downstreamVolume (gasDimension n) (upstreamSpeed n z.1)))) = _ at hh
    rw [hh] at hp
    exact hp

theorem continuationMoment_zero_ends {n : ℕ} {κ : ℝ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) (hκ : 0 < κ)
    (hA : continuationFluxPath hz ∈ FluxPathGaussianDomain n κ) (i : CollisionIndex n) :
    PathZeroEnds (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n (upstreamSpeed n z.1))
      (continuationFluxPath hz) i) := by
  have hm := (upstream_supersonic n hz.1).1
  have he := continuationFluxPath_limits hz
  have hlo := fullFluxPathMomentOperator_tendsto_atBot hκ (shockCollisionFlux n (upstreamSpeed n z.1)) hA he.1 i
  have hhi := fullFluxPathMomentOperator_tendsto_atTop hκ (shockCollisionFlux n (upstreamSpeed n z.1)) hA he.2 i
  have hleft := fluxChartCollisionFlux_shock_center (n := n) hm.ne'
    (amplitude (gasDimension n) (upstreamSpeed n z.1)) i
  have hright := fluxChartCollisionFlux_shock_center (n := n) hm.ne'
    (-amplitude (gasDimension n) (upstreamSpeed n z.1)) i
  have hys : sonicVolume (gasDimension n) (upstreamSpeed n z.1) +
      amplitude (gasDimension n) (upstreamSpeed n z.1) = 1 := by unfold sonicVolume amplitude; ring
  have hya : sonicVolume (gasDimension n) (upstreamSpeed n z.1) +
      -amplitude (gasDimension n) (upstreamSpeed n z.1) =
      downstreamVolume (gasDimension n) (upstreamSpeed n z.1) := by unfold sonicVolume amplitude; ring
  simp only [hys, sub_self, mul_zero, zero_mul] at hleft
  simp only [hya, neg_sq, sub_self, mul_zero, zero_mul] at hright
  exact ⟨hleft ▸ hlo, hright ▸ hhi⟩

end BGK

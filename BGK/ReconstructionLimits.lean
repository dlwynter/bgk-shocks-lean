module

public import BGK.PhysicalMomentLimit

/-! # Closure of the actual BGK reconstruction under physical state limits

All velocity and characteristic-time limits use the common Gaussian
envelope. Moment consistency is a conclusion, not a hypothesis on the limit.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

namespace CompactMaxwellianPath
variable {n : ℕ}

theorem envelope_eq_of_bounds (p q : CompactMaxwellianPath n)
    (hρ : p.densityCeiling = q.densityCeiling) (hu : p.speedSquaredCeiling = q.speedSquaredCeiling)
    (hl : p.temperatureFloor = q.temperatureFloor) (ht : p.temperatureCeiling = q.temperatureCeiling) :
    p.envelope = q.envelope := by
  funext ξ
  simp only [envelope, envelopeCoefficient, envelopeRate, hρ, hu, hl, ht]

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (p : CompactMaxwellianPath n) (q : ι → CompactMaxwellianPath n)

theorem source_tendsto_of_state_tendsto
    (hρ : ∀ x, Tendsto (fun k => (q k).rho x) l (𝓝 (p.rho x)))
    (hu : ∀ x, Tendsto (fun k => (q k).mean x) l (𝓝 (p.mean x)))
    (hT : ∀ x, Tendsto (fun k => (q k).temp x) l (𝓝 (p.temp x))) (x : ℝ) (ξ : Velocity n) :
    Tendsto (fun k => (q k).source x ξ) l (𝓝 (p.source x ξ)) := by
  have hd := (((hT x).const_mul (2 * Real.pi)).sqrt).pow (n + 1)
  have hdn : Real.sqrt (2 * Real.pi * p.temp x) ^ (n + 1) ≠ 0 :=
    pow_ne_zero _ (ne_of_gt (Real.sqrt_pos.mpr (by positivity [p.temp_pos x])))
  have hs := continuous_squaredSpeed.continuousAt.tendsto.comp
    (tendsto_const_nhds.sub (hu x) : Tendsto (fun k => ξ - (q k).mean x) l (𝓝 (ξ - p.mean x)))
  exact ((hρ x).div hd hdn).mul
    (Real.continuous_exp.continuousAt.tendsto.comp
      (hs.neg.div ((hT x).const_mul 2) (by positivity [p.temp_pos x])))

theorem reconstruct_tendsto_of_state_tendsto
    (he : ∀ k, (q k).envelope = p.envelope)
    (hρ : ∀ x, Tendsto (fun k => (q k).rho x) l (𝓝 (p.rho x)))
    (hu : ∀ x, Tendsto (fun k => (q k).mean x) l (𝓝 (p.mean x)))
    (hT : ∀ x, Tendsto (fun k => (q k).temp x) l (𝓝 (p.temp x))) (x : ℝ) (ξ : Velocity n) :
    Tendsto (fun k => (q k).reconstruct x ξ) l (𝓝 (p.reconstruct x ξ)) := by
  apply tendsto_exponentialAverage (C := p.envelope ξ)
  · intro k
    exact ((q k).continuous_source_spatial ξ).comp
      (continuous_const.sub (continuous_const.mul continuous_id))
  · intro k s
    simpa only [he k] using (q k).abs_source_le_envelope (x - ξ 0 * s) ξ
  · intro s
    exact p.source_tendsto_of_state_tendsto q hρ hu hT _ ξ

theorem weighted_reconstruct_tendsto_of_state_tendsto
    (he : ∀ k, (q k).envelope = p.envelope)
    (hρ : ∀ x, Tendsto (fun k => (q k).rho x) l (𝓝 (p.rho x)))
    (hu : ∀ x, Tendsto (fun k => (q k).mean x) l (𝓝 (p.mean x)))
    (hT : ∀ x, Tendsto (fun k => (q k).temp x) l (𝓝 (p.temp x))) (x : ℝ) :
    Tendsto (fun k => weightedL1Distance ((q k).reconstruct x) (p.reconstruct x)) l (𝓝 0) := by
  apply tendsto_weightedL1Distance_of_dominated
    (fun k => ((q k).continuous_reconstruct_velocity x).measurable)
    (p.continuous_reconstruct_velocity x).measurable p.weighted_envelope_integrable
    (fun k ξ => by simpa only [he k] using (q k).abs_reconstruct_le_envelope x ξ)
    (p.abs_reconstruct_le_envelope x)
    (p.reconstruct_tendsto_of_state_tendsto q he hρ hu hT x)

theorem weighted_velocity_integral_tendsto
    {w : Velocity n → ℝ} (hw : Continuous w)
    (hi : Integrable (fun ξ => |w ξ| * p.envelope ξ) (velocityMeasure n))
    (he : ∀ k, (q k).envelope = p.envelope)
    (hρ : ∀ x, Tendsto (fun k => (q k).rho x) l (𝓝 (p.rho x)))
    (hu : ∀ x, Tendsto (fun k => (q k).mean x) l (𝓝 (p.mean x)))
    (hT : ∀ x, Tendsto (fun k => (q k).temp x) l (𝓝 (p.temp x))) (x : ℝ) :
    Tendsto (fun k => ∫ ξ, w ξ * (q k).reconstruct x ξ ∂velocityMeasure n) l
      (𝓝 (∫ ξ, w ξ * p.reconstruct x ξ ∂velocityMeasure n)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun ξ => |w ξ| * p.envelope ξ)
  · exact Eventually.of_forall fun k =>
      (hw.mul ((q k).continuous_reconstruct_velocity x)).aestronglyMeasurable
  · exact Eventually.of_forall fun k => Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa only [he k] using (q k).abs_reconstruct_le_envelope x ξ
  · exact hi
  · exact Eventually.of_forall fun ξ => tendsto_const_nhds.mul
      (p.reconstruct_tendsto_of_state_tendsto q he hρ hu hT x ξ)

theorem kineticFlux_tendsto_of_state_tendsto
    (he : ∀ k, (q k).envelope = p.envelope)
    (hρ : ∀ x, Tendsto (fun k => (q k).rho x) l (𝓝 (p.rho x)))
    (hu : ∀ x, Tendsto (fun k => (q k).mean x) l (𝓝 (p.mean x)))
    (hT : ∀ x, Tendsto (fun k => (q k).temp x) l (𝓝 (p.temp x))) (x : ℝ) (i : MomentIndex n) :
    Tendsto (fun k => kineticFlux i ((q k).reconstruct x)) l (𝓝 (kineticFlux i (p.reconstruct x))) :=
  p.weighted_velocity_integral_tendsto q ((continuous_apply 0).mul (continuous_momentWeight i))
    (p.flux_envelope_integrable i) he hρ hu hT x

theorem kineticMoment_tendsto_of_state_tendsto
    (he : ∀ k, (q k).envelope = p.envelope)
    (hρ : ∀ x, Tendsto (fun k => (q k).rho x) l (𝓝 (p.rho x)))
    (hu : ∀ x, Tendsto (fun k => (q k).mean x) l (𝓝 (p.mean x)))
    (hT : ∀ x, Tendsto (fun k => (q k).temp x) l (𝓝 (p.temp x))) (x : ℝ) (i : MomentIndex n) :
    Tendsto (fun k => kineticMoment i ((q k).reconstruct x)) l (𝓝 (kineticMoment i (p.reconstruct x))) :=
  p.weighted_velocity_integral_tendsto q (continuous_momentWeight i)
    (p.moment_envelope_integrable i) he hρ hu hT x

theorem source_moment_tendsto_of_state_tendsto
    (hρ : ∀ x, Tendsto (fun k => (q k).rho x) l (𝓝 (p.rho x)))
    (hu : ∀ x, Tendsto (fun k => (q k).mean x) l (𝓝 (p.mean x)))
    (hT : ∀ x, Tendsto (fun k => (q k).temp x) l (𝓝 (p.temp x))) (x : ℝ) (i : MomentIndex n) :
    Tendsto (fun k => kineticMoment i ((q k).source x)) l (𝓝 (kineticMoment i (p.source x))) := by
  cases i with
  | mass => simpa only [source_mass] using hρ x
  | momentum i =>
    simpa only [source_momentum, Function.comp_apply] using (hρ x).mul ((continuous_apply i).tendsto _ |>.comp (hu x))
  | energy =>
    simpa only [source_energy, Function.comp_def] using
      ((hρ x).mul ((continuous_squaredSpeed.continuousAt.tendsto.comp (hu x)).add
        ((hT x).const_mul (gasDimension n)))).div_const 2

theorem momentsMatch_of_state_tendsto [l.NeBot]
    (hm : ∀ k, (q k).MomentsMatch) (he : ∀ k, (q k).envelope = p.envelope)
    (hρ : ∀ x, Tendsto (fun k => (q k).rho x) l (𝓝 (p.rho x)))
    (hu : ∀ x, Tendsto (fun k => (q k).mean x) l (𝓝 (p.mean x)))
    (hT : ∀ x, Tendsto (fun k => (q k).temp x) l (𝓝 (p.temp x))) : p.MomentsMatch := by
  apply p.momentsMatch_of_collision_moments
  intro x i
  have hr := p.kineticMoment_tendsto_of_state_tendsto q he hρ hu hT x i
  simp only [(q _).collision_moments_of_momentsMatch (hm _)] at hr
  exact tendsto_nhds_unique hr (p.source_moment_tendsto_of_state_tendsto q hρ hu hT x i)

end CompactMaxwellianPath
end BGK

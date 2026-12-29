module

public import BGK.ReconstructionLimits

/-! # Uniform logarithmic domination on the common physical range -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

namespace CompactMaxwellianPath
variable {n : ℕ} (p : CompactMaxwellianPath n)

theorem physical_state_norm_bound (x : ℝ) :
    ‖(p.rho x, (p.mean x, p.temp x))‖ ≤
      p.densityCeiling + (1 + p.speedSquaredCeiling) + p.temperatureCeiling := by
  have hρ := p.densityCeiling_pos
  have hu := p.speedSquaredCeiling_nonneg
  have hT := p.temperatureCeiling_pos
  rw [Prod.norm_def, Prod.norm_def]
  apply max_le
  · rw [Real.norm_eq_abs, abs_of_pos (p.positive_rho x)]
    linarith [p.rho_le x]
  · apply max_le
    · apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤
        p.densityCeiling + (1 + p.speedSquaredCeiling) + p.temperatureCeiling)).2
      intro i
      rw [Real.norm_eq_abs]
      have hi := (abs_coordinate_le_one_add_sq (p.mean x) i).trans
        (add_le_add le_rfl ((coordinate_square_le_squaredSpeed (p.mean x) i).trans (p.speed_le x)))
      linarith
    · rw [Real.norm_eq_abs, abs_of_pos (p.temp_pos x)]
      linarith [p.temp_le x]

def entropyControlOfPhaseBound {C : ℝ} (hC : 0 < C)
    (hb : ∀ x ξ, |naturalPhase (physicalToNatural (p.rho x) (p.mean x) (p.temp x)) ξ| ≤
      C * (1 + squaredSpeed ξ)) : p.EntropyControl := by
  have hs (x : ℝ) (ξ : Velocity n) : p.source x ξ =
      Real.exp (naturalPhase (physicalToNatural (p.rho x) (p.mean x) (p.temp x)) ξ) :=
    (naturalMaxwellian_physicalToNatural (p.positive_rho x) (p.temp_pos x) (p.mean x) ξ).symm
  have hlo (x : ℝ) (ξ : Velocity n) : Real.exp (-(C * (1 + squaredSpeed ξ))) ≤ p.source x ξ := by
    rw [hs]
    exact Real.exp_le_exp.mpr (abs_le.mp (hb x ξ)).1
  have hup (x : ℝ) (ξ : Velocity n) : p.source x ξ ≤ Real.exp (C * (1 + squaredSpeed ξ)) := by
    rw [hs]
    exact Real.exp_le_exp.mpr (abs_le.mp (hb x ξ)).2
  have hrl (x : ℝ) (ξ : Velocity n) : Real.exp (-(C * (1 + squaredSpeed ξ))) ≤ p.reconstruct x ξ := by
    have hh := exponentialAverage_mono (p := fun _ => Real.exp (-(C * (1 + squaredSpeed ξ))))
      (q := fun s => p.source (x - ξ 0 * s) ξ)
      continuous_const ((p.continuous_source_spatial ξ).comp
        (continuous_const.sub (continuous_const.mul continuous_id)))
      (fun _ => le_rfl) (fun s => p.abs_source_le_envelope _ _) (fun s => hlo _ ξ)
    simpa only [exponentialAverage_const, reconstruct, transportAverage] using hh
  have hru (x : ℝ) (ξ : Velocity n) : p.reconstruct x ξ ≤ Real.exp (C * (1 + squaredSpeed ξ)) :=
    (le_abs_self _).trans (abs_transportAverage_le _ _ (p.continuous_source_spatial ξ)
      (fun y => by rw [abs_of_pos (p.source_pos y ξ)]; exact hup y ξ))
  exact ⟨C, hC, fun x ξ => (abs_log_le_of_exp_bounds (hrl x ξ) (hru x ξ)).1,
    fun x ξ => (abs_log_le_of_exp_bounds (hlo x ξ) (hup x ξ)).2,
    fun x ξ => (abs_log_le_of_exp_bounds (hrl x ξ) (hru x ξ)).2⟩

/-- A single quadratic log majorant for every member of a common physical
range. The bound is constructed by compactness of the actual natural chart. -/
theorem exists_common_entropyControl {ι : Type*} (q : ι → CompactMaxwellianPath n)
    {r : ℝ} (hr : 0 < r) (hf : ∀ k x, r ≤ (q k).rho x)
    (hρ : ∀ k, (q k).densityCeiling = p.densityCeiling)
    (hu : ∀ k, (q k).speedSquaredCeiling = p.speedSquaredCeiling)
    (hl : ∀ k, (q k).temperatureFloor = p.temperatureFloor)
    (ht : ∀ k, (q k).temperatureCeiling = p.temperatureCeiling) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ∀ k, (q k).EntropyControl, ∀ k, (c k).constant = C := by
  let B := p.densityCeiling + (1 + p.speedSquaredCeiling) + p.temperatureCeiling
  let K : Set (NaturalState n) := Metric.closedBall 0 B ∩ {a | r ≤ a.1} ∩ {a | p.temperatureFloor ≤ a.2.2}
  have hK : IsCompact K := ((isCompact_closedBall (0 : NaturalState n) B).inter_right
    (isClosed_le continuous_const continuous_fst)).inter_right
    (isClosed_le continuous_const continuous_snd.snd)
  have hc : ContinuousOn (fun a : NaturalState n => physicalToNatural a.1 a.2.1 a.2.2) K :=
    fun a ha => (contDiffAt_physicalToNatural (hr.trans_le ha.1.2)
      (p.floor_pos.trans_le ha.2)).continuousAt.continuousWithinAt
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hc
  have hmem (k : ι) (x : ℝ) : ((q k).rho x, ((q k).mean x, (q k).temp x)) ∈ K := by
    refine ⟨⟨?_, hf k x⟩, ?_⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right, hρ k, hu k, ht k] using (q k).physical_state_norm_bound x
    · change p.temperatureFloor ≤ (q k).temp x
      simpa only [hl k] using (q k).floor_le x
  let C := (|A| + 1) * (gasDimension n + 2)
  have hC : 0 < C := by dsimp [C]; positivity [gasDimension_ge_one n]
  have hb (k : ι) (x : ℝ) (ξ : Velocity n) :
      |naturalPhase (physicalToNatural ((q k).rho x) ((q k).mean x) ((q k).temp x)) ξ| ≤
        C * (1 + squaredSpeed ξ) := by
    apply (abs_naturalPhase_le _ ξ).trans
    have hn := (hA _ (hmem k x)).trans (show A ≤ |A| + 1 by linarith [le_abs_self A])
    simpa only [naturalPhaseWeight, C, mul_assoc] using
      mul_le_mul_of_nonneg_right hn (naturalPhaseWeight_pos ξ).le
  exact ⟨C, hC, fun k => (q k).entropyControlOfPhaseBound hC (hb k), fun _ => rfl⟩

theorem entropyFlux_tendsto_of_state_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (q : ι → CompactMaxwellianPath n) {r : ℝ} (hr : 0 < r)
    (hpf : ∀ x, r ≤ p.rho x) (hf : ∀ k x, r ≤ (q k).rho x)
    (hρ : ∀ k, (q k).densityCeiling = p.densityCeiling)
    (hu : ∀ k, (q k).speedSquaredCeiling = p.speedSquaredCeiling)
    (hl : ∀ k, (q k).temperatureFloor = p.temperatureFloor)
    (ht : ∀ k, (q k).temperatureCeiling = p.temperatureCeiling)
    (hρlim : ∀ x, Tendsto (fun k => (q k).rho x) l (𝓝 (p.rho x)))
    (hulim : ∀ x, Tendsto (fun k => (q k).mean x) l (𝓝 (p.mean x)))
    (hTlim : ∀ x, Tendsto (fun k => (q k).temp x) l (𝓝 (p.temp x))) (x : ℝ) :
    Tendsto (fun k => kineticEntropyFlux ((q k).reconstruct x)) l
      (𝓝 (kineticEntropyFlux (p.reconstruct x))) := by
  obtain ⟨C, _, c, hc⟩ := p.exists_common_entropyControl q hr hf hρ hu hl ht
  have he (k : ι) := (q k).envelope_eq_of_bounds p (hρ k) (hu k) (hl k) (ht k)
  have hlim := p.reconstruct_tendsto_of_state_tendsto q he hρlim hulim hTlim x
  apply tendsto_integral_filter_of_dominated_convergence
    (fun ξ => C * ((1 + squaredSpeed ξ) ^ 2 * p.envelope ξ))
  · exact Eventually.of_forall fun k => ((c k).entropyFlux_integrable x).aestronglyMeasurable
  · exact Eventually.of_forall fun k => Eventually.of_forall fun ξ => by
      simpa only [Real.norm_eq_abs, he k, hc k] using (c k).entropyFlux_bound x ξ
  · exact (p.polynomial_envelope_integrable 2).const_mul C
  · exact Eventually.of_forall fun ξ => (tendsto_const_nhds.mul (hlim ξ)).mul
      ((Real.continuousAt_log ((p.entropyControl hr hpf).reconstruct_pos x ξ).ne').tendsto.comp (hlim ξ))

end CompactMaxwellianPath
end BGK

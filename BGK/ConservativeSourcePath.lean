module

public import BGK.ConservativePathDomain

/-! # Actual Maxwellian source paths on the full continuation domain -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter MeasureTheory
open scoped Topology ZeroAtInfty

def continuationPhysicalState (n : ℕ) (z : ℝ × ConservativeDeviation) (x : ℝ) : NaturalState n :=
  conservativeToPhysical n (conservativeStatePath n z x)

theorem continuous_continuationPhysicalState {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) : Continuous (continuationPhysicalState n z) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (contDiffAt_conservativeToPhysical n (hz.2 x).1).continuousAt.comp
    (continuous_conservativeStatePath n z).continuousAt

theorem continuationPhysicalState_limits {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) :
    Tendsto (continuationPhysicalState n z) atBot (𝓝 (upstreamPhysicalState n z.1)) ∧
      Tendsto (continuationPhysicalState n z) atTop (𝓝 (downstreamPhysicalState n z.1)) := by
  have he := conservative_endstates_mem_domain n hz.1
  have hm := (contDiffAt_conservativeToPhysical n he.1.1).continuousAt.tendsto.comp
    (conservativeStatePath_limits n z).1
  have hp := (contDiffAt_conservativeToPhysical n he.2.1).continuousAt.tendsto.comp
    (conservativeStatePath_limits n z).2
  have hρ : 0 < 1 / downstreamVolume (gasDimension n) (upstreamSpeed n z.1) :=
    one_div_pos.mpr (downstream_volume_pos (gasDimension_ge_one n) (upstream_supersonic n hz.1).1)
  unfold continuationPhysicalState
  constructor
  · simpa only [upstreamPhysicalState, conservativeToPhysical_conservativePhysicalState n zero_lt_one,
      Function.comp_def, continuationPhysicalState] using hm
  · simpa only [downstreamPhysicalState, conservativeToPhysical_conservativePhysicalState n hρ,
      Function.comp_def, continuationPhysicalState] using hp

/-- All stored Gaussian bounds are derived from the pointwise physical
domain and the prescribed endpoints. This construction assumes no BGK zero. -/
theorem exists_continuationSourcePath {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) :
    ∃ p : CompactMaxwellianPath n, p.ShockEndpoints z.1 ∧
      ∀ x, p.physicalState x = continuationPhysicalState n z x := by
  let a := continuationPhysicalState n z
  have hc : Continuous a := continuous_continuationPhysicalState hz
  have hm := (continuationPhysicalState_limits hz).1
  have hp := (continuationPhysicalState_limits hz).2
  have hρ (x : ℝ) : 0 < (a x).1 := (hz.2 x).1
  have hT (x : ℝ) : 0 < (a x).2.2 := conservativeTemperature_pos (hz.2 x)
  obtain ⟨H, hH⟩ := bounded_above_of_two_limits hc.fst hm.fst_nhds hp.fst_nhds
  obtain ⟨A, hA⟩ := bounded_above_of_two_limits (continuous_squaredSpeed.comp hc.snd.fst)
    (continuous_squaredSpeed.continuousAt.tendsto.comp hm.snd_nhds.fst_nhds)
    (continuous_squaredSpeed.continuousAt.tendsto.comp hp.snd_nhds.fst_nhds)
  obtain ⟨B, hB⟩ := bounded_above_of_two_limits hc.snd.snd hm.snd_nhds.snd_nhds hp.snd_nhds.snd_nhds
  have hTp : 0 < (downstreamPhysicalState n z.1).2.2 :=
    zero_lt_one.trans (downstream_temperature_gt_one (gasDimension_ge_one n)
      (upstream_supersonic n hz.1).1 (upstream_supersonic n hz.1).2)
  obtain ⟨θ, hθ, hθT⟩ := positive_lower_bound_of_two_limits hc.snd.snd hT zero_lt_one hTp
    hm.snd_nhds.snd_nhds hp.snd_nhds.snd_nhds
  let p : CompactMaxwellianPath n :=
    { rho := fun x => (a x).1
      mean := fun x => (a x).2.1
      temp := fun x => (a x).2.2
      continuous_rho := hc.fst
      continuous_mean := hc.snd.fst
      continuous_temp := hc.snd.snd
      positive_rho := hρ
      densityCeiling := H
      speedSquaredCeiling := A
      temperatureFloor := θ
      temperatureCeiling := B
      floor_pos := hθ
      rho_le := hH
      speed_le := hA
      floor_le := hθT
      temp_le := hB }
  exact ⟨p, ⟨hm.fst_nhds, hm.snd_nhds.fst_nhds, hm.snd_nhds.snd_nhds,
    hp.fst_nhds, hp.snd_nhds.fst_nhds, hp.snd_nhds.snd_nhds⟩, fun _ => rfl⟩

def continuationSourcePath {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) : CompactMaxwellianPath n :=
  Classical.choose (exists_continuationSourcePath hz)

theorem continuationSourcePath_endpoints {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) : (continuationSourcePath hz).ShockEndpoints z.1 :=
  (Classical.choose_spec (exists_continuationSourcePath hz)).1

theorem continuationSourcePath_state {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) (x : ℝ) :
    (continuationSourcePath hz).physicalState x = continuationPhysicalState n z x :=
  (Classical.choose_spec (exists_continuationSourcePath hz)).2 x

theorem continuationSourcePath_conservativeState {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) (x : ℝ) :
    conservativePhysicalState ((continuationSourcePath hz).physicalState x) = conservativeStatePath n z x := by
  rw [continuationSourcePath_state]
  exact conservativePhysicalState_conservativeToPhysical n (hz.2 x).1

theorem continuationSourcePath_mean_normal {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) (x : ℝ) :
    (continuationSourcePath hz).mean x = normalMean n
      ((conservativeStatePath n z x).2.1 / (conservativeStatePath n z x).1) := by
  exact congrArg (fun a : NaturalState n => a.2.1) (continuationSourcePath_state hz x)

end BGK

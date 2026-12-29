module

public import BGK.MomentOperator
public import BGK.MomentRange

/-! # Continuity and compact physical range of the moments of an admissible profile -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology

theorem abs_momentWeight_le (n : ℕ) (i : MomentIndex n) (ξ : Velocity n) :
    |momentWeight i ξ| ≤ 2 * velocityWeight ξ := by
  have hW := velocityWeight_ge_one ξ
  cases i with
  | mass => change |(1 : ℝ)| ≤ _; norm_num; linarith
  | momentum i => exact abs_coordinate_le_twice_velocityWeight ξ i
  | energy =>
    change |squaredSpeed ξ / 2| ≤ _
    rw [abs_of_nonneg (div_nonneg (squaredSpeed_nonneg ξ) (by norm_num))]
    linarith [squaredSpeed_le_velocityWeight ξ]

theorem finiteWeightedMass.moment_integrable {n : ℕ} {f : Velocity n → ℝ}
    (hf : finiteWeightedMass f) (i : MomentIndex n) :
    Integrable (fun ξ => momentWeight i ξ * f ξ) (velocityMeasure n) := by
  apply (hf.2.const_mul 2).mono' ((continuous_momentWeight i).measurable.mul hf.1).aestronglyMeasurable
  apply Eventually.of_forall
  intro ξ
  change ‖momentWeight i ξ * f ξ‖ ≤ 2 * (velocityWeight ξ * |f ξ|)
  rw [Real.norm_eq_abs, abs_mul]
  calc
    _ ≤ (2 * velocityWeight ξ) * |f ξ| :=
      mul_le_mul_of_nonneg_right (abs_momentWeight_le n i ξ) (abs_nonneg _)
    _ = _ := by ring

theorem kineticMoment_difference_le {n : ℕ} {f g : Velocity n → ℝ}
    (hf : finiteWeightedMass f) (hg : finiteWeightedMass g) (i : MomentIndex n) :
    |kineticMoment i f - kineticMoment i g| ≤ 2 * weightedL1Distance f g := by
  have hi := (hf.sub hg).moment_integrable i
  have he : kineticMoment i f - kineticMoment i g =
      ∫ ξ, momentWeight i ξ * (f ξ - g ξ) ∂velocityMeasure n := by
    simp only [mul_sub, integral_sub (hf.moment_integrable i) (hg.moment_integrable i), kineticMoment]
  rw [he]
  calc
    _ ≤ ∫ ξ, |momentWeight i ξ * (f ξ - g ξ)| ∂velocityMeasure n := abs_integral_le_integral_abs
    _ ≤ ∫ ξ, 2 * (velocityWeight ξ * |f ξ - g ξ|) ∂velocityMeasure n := by
      apply integral_mono_ae hi.abs ((hf.sub hg).2.const_mul 2)
      apply Eventually.of_forall
      intro ξ
      change |momentWeight i ξ * (f ξ - g ξ)| ≤ 2 * (velocityWeight ξ * |f ξ - g ξ|)
      rw [abs_mul]
      calc
        _ ≤ (2 * velocityWeight ξ) * |f ξ - g ξ| :=
          mul_le_mul_of_nonneg_right (abs_momentWeight_le n i ξ) (abs_nonneg _)
        _ = _ := by ring
    _ = _ := integral_const_mul _ _

theorem tendsto_kineticMoment_of_weightedL1Distance {α : Type*} {n : ℕ}
    {f : α → Velocity n → ℝ} {g : Velocity n → ℝ} {l : Filter α}
    (hf : ∀ a, finiteWeightedMass (f a)) (hg : finiteWeightedMass g)
    (hlim : Tendsto (fun a => weightedL1Distance (f a) g) l (𝓝 0)) (i : MomentIndex n) :
    Tendsto (fun a => kineticMoment i (f a)) l (𝓝 (kineticMoment i g)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun a => 2 * weightedL1Distance (f a) g) l (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul 2
  simpa only [Real.norm_eq_abs] using squeeze_zero
    (fun a => abs_nonneg (kineticMoment i (f a) - kineticMoment i g))
    (fun a => kineticMoment_difference_le (hf a) hg i) hzero

theorem tendsto_meanVelocity_of_weightedL1Distance {α : Type*} {n : ℕ}
    {f : α → Velocity n → ℝ} {g : Velocity n → ℝ} {l : Filter α}
    (hf : ∀ a, finiteWeightedMass (f a)) (hg : finiteWeightedMass g) (hρ : density g ≠ 0)
    (hlim : Tendsto (fun a => weightedL1Distance (f a) g) l (𝓝 0)) :
    Tendsto (fun a => meanVelocity (f a)) l (𝓝 (meanVelocity g)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  exact (tendsto_kineticMoment_of_weightedL1Distance hf hg hlim (.momentum i)).div
    (tendsto_density_of_weightedL1Distance hf hg hlim) hρ

theorem temperature_eq_conservative_moments {n : ℕ} {f : Velocity n → ℝ}
    (hf : finiteWeightedMass f) (hρ : 0 < density f) :
    temperature f = (2 * kineticMoment .energy f - squaredSpeed (meanVelocity f) * density f) /
      (gasDimension n * density f) := by
  rw [temperature_eq_raw_energy hf hρ, kineticMoment_energy]
  congr 1
  ring

theorem tendsto_temperature_of_weightedL1Distance {α : Type*} {n : ℕ}
    {f : α → Velocity n → ℝ} {g : Velocity n → ℝ} {l : Filter α}
    (hf : ∀ a, finiteWeightedMass (f a)) (hg : finiteWeightedMass g)
    (hfρ : ∀ a, 0 < density (f a)) (hgρ : 0 < density g)
    (hlim : Tendsto (fun a => weightedL1Distance (f a) g) l (𝓝 0)) :
    Tendsto (fun a => temperature (f a)) l (𝓝 (temperature g)) := by
  have hρ := tendsto_density_of_weightedL1Distance hf hg hlim
  have hu := tendsto_meanVelocity_of_weightedL1Distance hf hg hgρ.ne' hlim
  have hE := tendsto_kineticMoment_of_weightedL1Distance hf hg hlim .energy
  simp_rw [temperature_eq_conservative_moments (hf _) (hfρ _),
    temperature_eq_conservative_moments hg hgρ]
  exact ((hE.const_mul 2).sub
    ((continuous_squaredSpeed.continuousAt.tendsto.comp hu).mul hρ)).div
    (hρ.const_mul (gasDimension n)) (mul_ne_zero
      (ne_of_gt (lt_of_lt_of_le (by norm_num) (gasDimension_ge_one n))) hgρ.ne')

theorem AdmissibleProfile.continuous_meanVelocity
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) :
    Continuous (fun x => meanVelocity (f x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact tendsto_meanVelocity_of_weightedL1Distance hf.finite_mass (hf.finite_mass x)
    (hf.positive_density x).ne' (hf.continuous_weighted x)

theorem AdmissibleProfile.mean_temperature_limits
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma) :
    Tendsto (fun x => meanVelocity (f x)) atBot (𝓝 (normalMean n (upstreamSpeed n Ma))) ∧
    Tendsto (fun x => temperature (f x)) atBot (𝓝 1) ∧
    Tendsto (fun x => meanVelocity (f x)) atTop (𝓝 (normalMean n (upstreamSpeed n Ma *
      downstreamVolume (gasDimension n) (upstreamSpeed n Ma)))) ∧
    Tendsto (fun x => temperature (f x)) atTop (𝓝 (fluxTemperature (upstreamSpeed n Ma)
      (downstreamVolume (gasDimension n) (upstreamSpeed n Ma)))) := by
  obtain ⟨hm, hshock⟩ := upstream_supersonic n hMa
  have hTp : 0 < fluxTemperature (upstreamSpeed n Ma)
      (downstreamVolume (gasDimension n) (upstreamSpeed n Ma)) := by
    linarith [downstream_temperature_gt_one (gasDimension_ge_one n) hm hshock]
  have hρp : 0 < 1 / downstreamVolume (gasDimension n) (upstreamSpeed n Ma) :=
    one_div_pos.mpr (downstream_volume_pos (gasDimension_ge_one n) hm)
  have hfm := prescribed_endstates_finiteWeightedMass n hMa
  have hd := prescribed_endstate_densities n hMa
  have hmρ : 0 < density (upstreamMaxwellian n Ma) := by rw [hd.1]; norm_num
  have hpρ : 0 < density (downstreamMaxwellian n Ma) := by rw [hd.2]; exact hρp
  have hum := tendsto_meanVelocity_of_weightedL1Distance hf.finite_mass hfm.1 hmρ.ne' hf.upstream_limit
  have hTm := tendsto_temperature_of_weightedL1Distance hf.finite_mass hfm.1 hf.positive_density hmρ hf.upstream_limit
  have hup := tendsto_meanVelocity_of_weightedL1Distance hf.finite_mass hfm.2 hpρ.ne' hf.downstream_limit
  have hTp' := tendsto_temperature_of_weightedL1Distance hf.finite_mass hfm.2 hf.positive_density hpρ hf.downstream_limit
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [upstreamMaxwellian, maxwellian_meanVelocity (by norm_num : (1 : ℝ) ≠ 0) _
      (by norm_num : (0 : ℝ) < 1)] using hum
  · simpa only [upstreamMaxwellian, maxwellian_temperature (by norm_num : (1 : ℝ) ≠ 0) _
      (by norm_num : (0 : ℝ) < 1)] using hTm
  · simpa only [downstreamMaxwellian, maxwellian_meanVelocity hρp.ne' _ hTp] using hup
  · simpa only [downstreamMaxwellian, maxwellian_temperature hρp.ne' _ hTp] using hTp'

/-- This temperature floor is for one fixed profile; it does not supply the
uniform floor across a family that the global compactness argument needs. -/
theorem AdmissibleProfile.temperature_positive_lower_bound
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ x, τ ≤ temperature (f x) := by
  have hl := hf.mean_temperature_limits hMa
  obtain ⟨hm, hshock⟩ := upstream_supersonic n hMa
  exact positive_lower_bound_of_two_limits hf.continuous_temperature hf.positive_temperature
    (by norm_num) (by linarith [downstream_temperature_gt_one (gasDimension_ge_one n) hm hshock])
    hl.2.1 hl.2.2.2

theorem AdmissibleProfile.exists_compactMomentPath
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma) :
    ∃ p : CompactMaxwellianPath n, p.rho = (fun x => density (f x)) ∧
      p.mean = (fun x => meanVelocity (f x)) ∧ p.temp = (fun x => temperature (f x)) := by
  obtain ⟨H, _, hH⟩ := hf.density_bounded hMa
  obtain ⟨U, A, _, _, hU, hA⟩ := hf.moment_ceilings hMa
  obtain ⟨τ, hτ, hT⟩ := hf.temperature_positive_lower_bound hMa
  exact ⟨{
    rho := fun x => density (f x)
    mean := fun x => meanVelocity (f x)
    temp := fun x => temperature (f x)
    continuous_rho := hf.continuous_density
    continuous_mean := hf.continuous_meanVelocity
    continuous_temp := hf.continuous_temperature
    positive_rho := hf.positive_density
    densityCeiling := H
    speedSquaredCeiling := U
    temperatureFloor := τ
    temperatureCeiling := A
    floor_pos := hτ
    rho_le := hH
    speed_le := hU
    floor_le := hT
    temp_le := hA }, rfl, rfl, rfl⟩

end BGK

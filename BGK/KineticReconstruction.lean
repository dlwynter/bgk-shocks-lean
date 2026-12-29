module

public import BGK.ExponentialAverage
public import BGK.MaxwellianMoments
public import BGK.WeightedMass

/-!
# Canonical kinetic reconstruction on a compact physical range

This is the actual Maxwellian characteristic integral, in all velocity
dimensions. The domain records positive temperature bounded away from zero,
bounded density, bounded mean speed, and bounded temperature. These are domain
conditions on a trial moment path, not a claimed uniform estimate for shocks.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology

theorem tendsto_weightedL1Distance_of_dominated {α : Type*} {n : ℕ}
    {l : Filter α} [l.IsCountablyGenerated] {f : α → Velocity n → ℝ}
    {g E : Velocity n → ℝ} (hf : ∀ a, Measurable (f a)) (hg : Measurable g)
    (hE : Integrable (fun ξ => velocityWeight ξ * E ξ) (velocityMeasure n))
    (hfb : ∀ a ξ, |f a ξ| ≤ E ξ) (hgb : ∀ ξ, |g ξ| ≤ E ξ)
    (hlim : ∀ ξ, Tendsto (fun a => f a ξ) l (𝓝 (g ξ))) :
    Tendsto (fun a => weightedL1Distance (f a) g) l (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := velocityMeasure n) (l := l) (F := fun a ξ => velocityWeight ξ * |f a ξ - g ξ|)
    (f := fun _ => (0 : ℝ)) (fun ξ => 2 * (velocityWeight ξ * E ξ)) ?_ ?_
    (hE.const_mul 2) ?_
  · simpa only [integral_zero, weightedL1Distance] using h
  · exact Eventually.of_forall fun a =>
      (continuous_velocityWeight.measurable.mul ((hf a).sub hg).norm).aestronglyMeasurable
  · apply Eventually.of_forall
    intro a
    apply Eventually.of_forall
    intro ξ
    have hw : 0 ≤ velocityWeight ξ := (by norm_num : (0 : ℝ) ≤ 1).trans (velocityWeight_ge_one ξ)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hw]
    calc
      _ ≤ velocityWeight ξ * (|f a ξ| + |g ξ|) := mul_le_mul_of_nonneg_left (abs_sub _ _) hw
      _ ≤ velocityWeight ξ * (E ξ + E ξ) :=
        mul_le_mul_of_nonneg_left (add_le_add (hfb a ξ) (hgb ξ)) hw
      _ = _ := by ring
  · apply Eventually.of_forall
    intro ξ
    simpa only [sub_self, abs_zero, mul_zero] using
      (tendsto_const_nhds.mul ((hlim ξ).sub tendsto_const_nhds).abs :
        Tendsto (fun a => velocityWeight ξ * |f a ξ - g ξ|) l
          (𝓝 (velocityWeight ξ * |g ξ - g ξ|)))

structure CompactMaxwellianPath (n : ℕ) where
  rho : ℝ → ℝ
  mean : ℝ → Velocity n
  temp : ℝ → ℝ
  continuous_rho : Continuous rho
  continuous_mean : Continuous mean
  continuous_temp : Continuous temp
  positive_rho : ∀ x, 0 < rho x
  densityCeiling : ℝ
  speedSquaredCeiling : ℝ
  temperatureFloor : ℝ
  temperatureCeiling : ℝ
  floor_pos : 0 < temperatureFloor
  rho_le : ∀ x, rho x ≤ densityCeiling
  speed_le : ∀ x, squaredSpeed (mean x) ≤ speedSquaredCeiling
  floor_le : ∀ x, temperatureFloor ≤ temp x
  temp_le : ∀ x, temp x ≤ temperatureCeiling

namespace CompactMaxwellianPath

variable {n : ℕ} (p : CompactMaxwellianPath n)

def source (x : ℝ) (ξ : Velocity n) : ℝ := maxwellian (p.rho x) (p.mean x) (p.temp x) ξ

def reconstruct (x : ℝ) (ξ : Velocity n) : ℝ :=
  transportAverage (ξ 0) (fun y => p.source y ξ) x

def envelopeCoefficient : ℝ :=
  p.densityCeiling / Real.sqrt (2 * Real.pi * p.temperatureFloor) ^ (n + 1) *
    Real.exp (p.speedSquaredCeiling / (2 * p.temperatureFloor))

def envelopeRate : ℝ := 1 / (4 * p.temperatureCeiling)

def envelope (ξ : Velocity n) : ℝ :=
  p.envelopeCoefficient * Real.exp (-p.envelopeRate * squaredSpeed ξ)

theorem temp_pos (x : ℝ) : 0 < p.temp x := p.floor_pos.trans_le (p.floor_le x)

theorem densityCeiling_pos : 0 < p.densityCeiling := (p.positive_rho 0).trans_le (p.rho_le 0)

theorem speedSquaredCeiling_nonneg : 0 ≤ p.speedSquaredCeiling :=
  (squaredSpeed_nonneg (p.mean 0)).trans (p.speed_le 0)

theorem temperatureCeiling_pos : 0 < p.temperatureCeiling :=
  (p.temp_pos 0).trans_le (p.temp_le 0)

theorem envelopeCoefficient_pos : 0 < p.envelopeCoefficient := by
  unfold envelopeCoefficient
  exact mul_pos (div_pos p.densityCeiling_pos
    (pow_pos (Real.sqrt_pos.mpr (by have := p.floor_pos; positivity)) _)) (Real.exp_pos _)

theorem envelopeRate_pos : 0 < p.envelopeRate := by
  unfold envelopeRate
  have := p.temperatureCeiling_pos
  positivity

theorem envelope_pos (ξ : Velocity n) : 0 < p.envelope ξ :=
  mul_pos p.envelopeCoefficient_pos (Real.exp_pos _)

theorem continuous_source : Continuous (fun z : ℝ × Velocity n => p.source z.1 z.2) := by
  have hT : Continuous (fun z : ℝ × Velocity n => p.temp z.1) :=
    p.continuous_temp.comp continuous_fst
  have hρ : Continuous (fun z : ℝ × Velocity n => p.rho z.1) :=
    p.continuous_rho.comp continuous_fst
  have hu : Continuous (fun z : ℝ × Velocity n => p.mean z.1) :=
    p.continuous_mean.comp continuous_fst
  have hden : ∀ z : ℝ × Velocity n, Real.sqrt (2 * Real.pi * p.temp z.1) ^ (n + 1) ≠ 0 :=
    fun z => pow_ne_zero _ (ne_of_gt (Real.sqrt_pos.mpr (by have := p.temp_pos z.1; positivity)))
  unfold source maxwellian
  exact (hρ.div ((continuous_const.mul hT).sqrt.pow _) hden).mul
    (Real.continuous_exp.comp
      ((continuous_squaredSpeed.comp (continuous_snd.sub hu)).neg.div
        (continuous_const.mul hT) (fun z => by have := p.temp_pos z.1; positivity)))

theorem continuous_source_spatial (ξ : Velocity n) : Continuous (fun x => p.source x ξ) :=
  p.continuous_source.comp (continuous_id.prodMk continuous_const)

theorem source_pos (x : ℝ) (ξ : Velocity n) : 0 < p.source x ξ :=
  maxwellian_pos (p.positive_rho x) (p.temp_pos x) _ _

theorem source_le_envelope (x : ℝ) (ξ : Velocity n) : p.source x ξ ≤ p.envelope ξ := by
  have hf : 0 < Real.sqrt (2 * Real.pi * p.temperatureFloor) ^ (n + 1) :=
    pow_pos (Real.sqrt_pos.mpr (by have := p.floor_pos; positivity)) _
  have hpow : Real.sqrt (2 * Real.pi * p.temperatureFloor) ^ (n + 1) ≤
      Real.sqrt (2 * Real.pi * p.temp x) ^ (n + 1) := by
    gcongr
    exact p.floor_le x
  have hρ : p.rho x / Real.sqrt (2 * Real.pi * p.temp x) ^ (n + 1) ≤
      p.densityCeiling / Real.sqrt (2 * Real.pi * p.temperatureFloor) ^ (n + 1) := by
    exact div_le_div₀ p.densityCeiling_pos.le (p.rho_le x) hf hpow
  have hu : squaredSpeed (p.mean x) / (2 * p.temp x) ≤
      p.speedSquaredCeiling / (2 * p.temperatureFloor) := by
    apply div_le_div₀ p.speedSquaredCeiling_nonneg (p.speed_le x)
      (by have := p.floor_pos; positivity)
    linarith [p.floor_le x]
  have hrate : p.envelopeRate ≤ 1 / (4 * p.temp x) := by
    unfold envelopeRate
    apply one_div_le_one_div_of_le (by have := p.temp_pos x; positivity)
    linarith [p.temp_le x]
  apply (maxwellian_global_gaussian_bound (p.positive_rho x).le (p.temp_pos x) _ _).trans
  unfold envelope envelopeCoefficient
  apply mul_le_mul
    (mul_le_mul hρ (Real.exp_le_exp.mpr hu) (Real.exp_pos _).le
      (div_pos p.densityCeiling_pos hf).le)
    (Real.exp_le_exp.mpr (by nlinarith [squaredSpeed_nonneg ξ,
      mul_le_mul_of_nonneg_right hrate (squaredSpeed_nonneg ξ)]))
    (Real.exp_pos _).le
  exact p.envelopeCoefficient_pos.le

theorem envelope_le_coefficient (ξ : Velocity n) : p.envelope ξ ≤ p.envelopeCoefficient := by
  unfold envelope
  apply mul_le_of_le_one_right p.envelopeCoefficient_pos.le
  rw [Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.envelopeRate_pos.le) (squaredSpeed_nonneg ξ)

theorem abs_source_le_envelope (x : ℝ) (ξ : Velocity n) : |p.source x ξ| ≤ p.envelope ξ := by
  rw [abs_of_pos (p.source_pos x ξ)]
  exact p.source_le_envelope x ξ

theorem envelope_integrable : Integrable p.envelope (velocityMeasure n) := by
  have hg := gaussian_integrable p.envelopeRate_pos (0 : Velocity n)
  change Integrable (fun ξ => p.envelopeCoefficient * Real.exp (-p.envelopeRate * squaredSpeed ξ)) _
  simpa only [sub_zero] using hg.const_mul p.envelopeCoefficient

theorem weighted_envelope_integrable :
    Integrable (fun ξ => velocityWeight ξ * p.envelope ξ) (velocityMeasure n) := by
  convert (weighted_gaussian_integrable p.envelopeRate_pos).const_mul p.envelopeCoefficient using 1
  funext ξ
  unfold envelope
  ring

theorem reconstruct_nonneg (x : ℝ) (ξ : Velocity n) : 0 ≤ p.reconstruct x ξ :=
  transportAverage_nonneg _ _ (fun y => (p.source_pos y ξ).le)

theorem abs_reconstruct_le_envelope (x : ℝ) (ξ : Velocity n) :
    |p.reconstruct x ξ| ≤ p.envelope ξ :=
  abs_transportAverage_le _ _ (p.continuous_source_spatial ξ) (fun y => p.abs_source_le_envelope y ξ)

/-- Joint continuity includes grazing velocities; no division by the normal
velocity is used in the reconstruction formula. -/
theorem continuous_reconstruct : Continuous (fun z : ℝ × Velocity n => p.reconstruct z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_exponentialAverage (C := p.envelopeCoefficient)
  · intro w
    exact (p.continuous_source_spatial w.2).comp
      (continuous_const.sub (continuous_const.mul continuous_id))
  · intro w s
    exact (p.abs_source_le_envelope _ _).trans (p.envelope_le_coefficient _)
  · intro s
    have h : Continuous (fun w : ℝ × Velocity n => (w.1 - w.2 0 * s, w.2)) := by
      fun_prop
    exact (p.continuous_source.comp h).continuousAt

theorem continuous_reconstruct_velocity (x : ℝ) : Continuous (p.reconstruct x) :=
  p.continuous_reconstruct.comp (continuous_const.prodMk continuous_id)

theorem continuous_reconstruct_spatial (ξ : Velocity n) : Continuous (fun x => p.reconstruct x ξ) :=
  p.continuous_reconstruct.comp (continuous_id.prodMk continuous_const)

theorem reconstruct_finiteWeightedMass (x : ℝ) : finiteWeightedMass (p.reconstruct x) := by
  refine ⟨(p.continuous_reconstruct_velocity x).measurable, ?_⟩
  apply p.weighted_envelope_integrable.mono'
    (continuous_velocityWeight.mul (p.continuous_reconstruct_velocity x).abs).aestronglyMeasurable
  apply Eventually.of_forall
  intro ξ
  change ‖velocityWeight ξ * |p.reconstruct x ξ|‖ ≤ velocityWeight ξ * p.envelope ξ
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg
    ((by norm_num : (0 : ℝ) ≤ 1).trans (velocityWeight_ge_one ξ))]
  exact mul_le_mul_of_nonneg_left (p.abs_reconstruct_le_envelope x ξ)
    ((by norm_num : (0 : ℝ) ≤ 1).trans (velocityWeight_ge_one ξ))

theorem reconstruct_trace (x : ℝ) (ξ : Velocity n) (hξ : ξ 0 = 0) :
    p.reconstruct x ξ = p.source x ξ := by
  unfold reconstruct
  rw [hξ, transportAverage_zero]

theorem hasDerivAt_reconstruct (x : ℝ) (ξ : Velocity n) (hξ : ξ 0 ≠ 0) :
    HasDerivAt (fun y => p.reconstruct y ξ)
      ((p.source x ξ - p.reconstruct x ξ) / ξ 0) x :=
  hasDerivAt_transportAverage hξ (p.continuous_source_spatial ξ)
    (fun y => p.abs_source_le_envelope y ξ) x

theorem reconstruct_duhamel (a b : ℝ) (ξ : Velocity n) (hξ : ξ 0 ≠ 0) :
    p.reconstruct b ξ = Real.exp (-(b - a) / ξ 0) * p.reconstruct a ξ +
      ∫ t in a..b, Real.exp (-(b - t) / ξ 0) / ξ 0 * p.source t ξ :=
  transportAverage_duhamel hξ (p.continuous_source_spatial ξ)
    (fun y => p.abs_source_le_envelope y ξ) a b

theorem reconstruct_continuous_weighted (x : ℝ) :
    Tendsto (fun y => weightedL1Distance (p.reconstruct y) (p.reconstruct x)) (𝓝 x) (𝓝 0) :=
  tendsto_weightedL1Distance_of_dominated
    (fun y => (p.continuous_reconstruct_velocity y).measurable)
    (p.continuous_reconstruct_velocity x).measurable p.weighted_envelope_integrable
    p.abs_reconstruct_le_envelope (p.abs_reconstruct_le_envelope x)
    (fun ξ => (p.continuous_reconstruct_spatial ξ).continuousAt)

theorem source_tendsto {l : Filter ℝ} {ρ T : ℝ} {u : Velocity n} (hT : 0 < T)
    (hρlim : Tendsto p.rho l (𝓝 ρ)) (hulim : Tendsto p.mean l (𝓝 u))
    (hTlim : Tendsto p.temp l (𝓝 T)) (ξ : Velocity n) :
    Tendsto (fun x => p.source x ξ) l (𝓝 (maxwellian ρ u T ξ)) := by
  have hd := ((hTlim.const_mul (2 * Real.pi)).sqrt).pow (n + 1)
  have hdn : Real.sqrt (2 * Real.pi * T) ^ (n + 1) ≠ 0 :=
    pow_ne_zero _ (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
  have hs := continuous_squaredSpeed.continuousAt.tendsto.comp
    (tendsto_const_nhds.sub hulim : Tendsto (fun x => ξ - p.mean x) l (𝓝 (ξ - u)))
  exact (hρlim.div hd hdn).mul
    (Real.continuous_exp.continuousAt.tendsto.comp
      (hs.neg.div (hTlim.const_mul 2) (by positivity)))

theorem reconstruct_limit_atTop {ρ T : ℝ} {u : Velocity n} (hT : 0 < T)
    (hρlim : Tendsto p.rho atTop (𝓝 ρ)) (hulim : Tendsto p.mean atTop (𝓝 u))
    (hTlim : Tendsto p.temp atTop (𝓝 T)) :
    Tendsto (fun x => weightedL1Distance (p.reconstruct x) (maxwellian ρ u T)) atTop (𝓝 0) := by
  apply tendsto_weightedL1Distance_of_dominated
    (fun y => (p.continuous_reconstruct_velocity y).measurable)
    (continuous_maxwellian ρ u T).measurable p.weighted_envelope_integrable
    p.abs_reconstruct_le_envelope
  · intro ξ
    exact le_of_tendsto' (p.source_tendsto hT hρlim hulim hTlim ξ).abs
      (fun x => p.abs_source_le_envelope x ξ)
  · intro ξ
    exact tendsto_transportAverage_atTop _ (p.continuous_source_spatial ξ)
      (fun y => p.abs_source_le_envelope y ξ) (p.source_tendsto hT hρlim hulim hTlim ξ)

theorem reconstruct_limit_atBot {ρ T : ℝ} {u : Velocity n} (hT : 0 < T)
    (hρlim : Tendsto p.rho atBot (𝓝 ρ)) (hulim : Tendsto p.mean atBot (𝓝 u))
    (hTlim : Tendsto p.temp atBot (𝓝 T)) :
    Tendsto (fun x => weightedL1Distance (p.reconstruct x) (maxwellian ρ u T)) atBot (𝓝 0) := by
  apply tendsto_weightedL1Distance_of_dominated
    (fun y => (p.continuous_reconstruct_velocity y).measurable)
    (continuous_maxwellian ρ u T).measurable p.weighted_envelope_integrable
    p.abs_reconstruct_le_envelope
  · intro ξ
    exact le_of_tendsto' (p.source_tendsto hT hρlim hulim hTlim ξ).abs
      (fun x => p.abs_source_le_envelope x ξ)
  · intro ξ
    exact tendsto_transportAverage_atBot _ (p.continuous_source_spatial ξ)
      (fun y => p.abs_source_le_envelope y ξ) (p.source_tendsto hT hρlim hulim hTlim ξ)

/-- The nonlinear moment fixed-point requirement. It is not assumed for an
arbitrary trial path and is not asserted to have a nonconstant solution here. -/
structure MomentsMatch : Prop where
  density_eq : ∀ x, density (p.reconstruct x) = p.rho x
  mean_eq : ∀ x, meanVelocity (p.reconstruct x) = p.mean x
  temperature_eq : ∀ x, temperature (p.reconstruct x) = p.temp x

theorem maxwellianSource_eq (h : p.MomentsMatch) (x : ℝ) (ξ : Velocity n) :
    maxwellianSource p.reconstruct x ξ = p.source x ξ := by
  simp only [maxwellianSource, h.density_eq, h.mean_eq, h.temperature_eq, source]

/-- A moment fixed point with the prescribed endpoints gives the full mild BGK
profile. Every measure-theoretic, transport and weighted-continuity obligation
in `AdmissibleProfile` is discharged by the characteristic construction. -/
theorem reconstruct_admissible {Ma : ℝ} (hMa : 1 < Ma) (h : p.MomentsMatch)
    (hρminus : Tendsto p.rho atBot (𝓝 1))
    (huminus : Tendsto p.mean atBot (𝓝 (normalMean n (upstreamSpeed n Ma))))
    (hTminus : Tendsto p.temp atBot (𝓝 1))
    (hρplus : Tendsto p.rho atTop
      (𝓝 (1 / downstreamVolume (gasDimension n) (upstreamSpeed n Ma))))
    (huplus : Tendsto p.mean atTop (𝓝 (normalMean n (upstreamSpeed n Ma *
      downstreamVolume (gasDimension n) (upstreamSpeed n Ma)))))
    (hTplus : Tendsto p.temp atTop (𝓝 (fluxTemperature (upstreamSpeed n Ma)
      (downstreamVolume (gasDimension n) (upstreamSpeed n Ma))))) :
    AdmissibleProfile n Ma p.reconstruct := by
  refine ⟨fun x => Eventually.of_forall (p.reconstruct_nonneg x),
    p.reconstruct_finiteWeightedMass, p.reconstruct_continuous_weighted,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [h.density_eq]
    exact p.positive_rho x
  · intro x
    rw [h.temperature_eq]
    exact p.temp_pos x
  · simpa only [h.density_eq] using p.continuous_rho
  · simpa only [h.temperature_eq] using p.continuous_temp
  · exact p.reconstruct_limit_atBot (by norm_num) hρminus huminus hTminus
  · obtain ⟨hm, hshock⟩ := upstream_supersonic n hMa
    exact p.reconstruct_limit_atTop
      (by linarith [downstream_temperature_gt_one (gasDimension_ge_one n) hm hshock])
      hρplus huplus hTplus
  · intro a b
    apply Eventually.of_forall
    intro ξ _
    have hc : Continuous (fun t => Real.exp (-(b - t) / ξ 0) / ξ 0 * p.source t ξ) :=
      ((Real.continuous_exp.comp
        ((continuous_const.sub continuous_id).neg.div_const _)).div_const _).mul
        (p.continuous_source_spatial ξ)
    change IntervalIntegrable
      (fun t => Real.exp (-(b - t) / ξ 0) / ξ 0 * maxwellianSource p.reconstruct t ξ) volume a b
    simp_rw [p.maxwellianSource_eq h]
    exact hc.intervalIntegrable (μ := volume) a b
  · intro a b
    apply Eventually.of_forall
    intro ξ hξ
    simpa only [characteristicSource, p.maxwellianSource_eq h] using p.reconstruct_duhamel a b ξ hξ

end CompactMaxwellianPath

end BGK

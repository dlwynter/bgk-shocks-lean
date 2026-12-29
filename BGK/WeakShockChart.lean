module

public import BGK.MaxwellianMoments
public import BGK.BurgersContraction

/-!
# The physical flux chart and the leading Burgers wave

The Euler flux in this chart is verified by integrating the actual kinetic
Maxwellian. The final scalar profile solves the leading viscous Euler equation;
it is not asserted to solve the BGK transport equation.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter
open scoped Topology

def fluxChartTemperature (y j p : ℝ) : ℝ := p * y - j ^ 2 * y ^ 2

def fluxChartEnergy (d y j p : ℝ) : ℝ := (d * p - (d - 1) * j ^ 2 * y) / 2

def fluxChartEnergyFlux (d y j p : ℝ) : ℝ :=
  j / 2 * ((d + 2) * p * y - (d + 1) * j ^ 2 * y ^ 2)

def fluxChartMaxwellian (n : ℕ) (y j p : ℝ) : Velocity n → ℝ :=
  maxwellian (1 / y) (normalMean n (j * y)) (fluxChartTemperature y j p)

theorem fluxChartTemperature_pos {y j p : ℝ} (hy : 0 < y) (hp : j ^ 2 * y < p) :
    0 < fluxChartTemperature y j p := by
  unfold fluxChartTemperature
  nlinarith [mul_pos hy (sub_pos.mpr hp)]

theorem squaredSpeed_normalMean (n : ℕ) (u : ℝ) :
    squaredSpeed (normalMean n u) = u ^ 2 := by
  simp [squaredSpeed, normalMean]

theorem fluxChartMaxwellian_finiteWeightedMass {n : ℕ} {y j p : ℝ}
    (hy : 0 < y) (hp : j ^ 2 * y < p) : finiteWeightedMass (fluxChartMaxwellian n y j p) :=
  maxwellian_finiteWeightedMass (one_div_pos.mpr hy) (fluxChartTemperature_pos hy hp) _

theorem fluxChartMaxwellian_density {n : ℕ} {y j p : ℝ}
    (hy : 0 < y) (hp : j ^ 2 * y < p) : density (fluxChartMaxwellian n y j p) = 1 / y :=
  maxwellian_mass _ _ (fluxChartTemperature_pos hy hp)

theorem fluxChartMaxwellian_mean {n : ℕ} {y j p : ℝ}
    (hy : 0 < y) (hp : j ^ 2 * y < p) :
    meanVelocity (fluxChartMaxwellian n y j p) = normalMean n (j * y) :=
  maxwellian_meanVelocity (one_div_ne_zero hy.ne') _ (fluxChartTemperature_pos hy hp)

theorem fluxChartMaxwellian_temperature {n : ℕ} {y j p : ℝ}
    (hy : 0 < y) (hp : j ^ 2 * y < p) :
    temperature (fluxChartMaxwellian n y j p) = fluxChartTemperature y j p :=
  maxwellian_temperature (one_div_ne_zero hy.ne') _ (fluxChartTemperature_pos hy hp)

theorem fluxChartMaxwellian_mass_flux {n : ℕ} {y j p : ℝ}
    (hy : 0 < y) (hp : j ^ 2 * y < p) :
    (∫ ξ : Velocity n, ξ 0 * fluxChartMaxwellian n y j p ξ ∂velocityMeasure n) = j := by
  rw [fluxChartMaxwellian, maxwellian_first_moment _ _ (fluxChartTemperature_pos hy hp)]
  simp only [normalMean, ite_true]
  field_simp

theorem fluxChartMaxwellian_momentum_flux {n : ℕ} {y j p : ℝ}
    (hy : 0 < y) (hp : j ^ 2 * y < p) :
    (∫ ξ : Velocity n, (ξ 0) ^ 2 * fluxChartMaxwellian n y j p ξ ∂velocityMeasure n) = p := by
  rw [fluxChartMaxwellian, maxwellian_second_moment (one_div_pos.mpr hy) _
    (fluxChartTemperature_pos hy hp)]
  simp only [normalMean, ite_true, fluxChartTemperature]
  field_simp
  ; ring

theorem fluxChartMaxwellian_energy {n : ℕ} {y j p : ℝ}
    (hy : 0 < y) (hp : j ^ 2 * y < p) :
    (∫ ξ : Velocity n, squaredSpeed ξ / 2 * fluxChartMaxwellian n y j p ξ ∂velocityMeasure n) =
      fluxChartEnergy (gasDimension n) y j p := by
  have he : (fun ξ : Velocity n => squaredSpeed ξ / 2 * fluxChartMaxwellian n y j p ξ) =
      fun ξ => (squaredSpeed ξ * fluxChartMaxwellian n y j p ξ) / 2 := by
    funext ξ
    ring
  rw [he, integral_div, fluxChartMaxwellian, maxwellian_raw_energy (one_div_pos.mpr hy) _
    (fluxChartTemperature_pos hy hp), squaredSpeed_normalMean]
  unfold fluxChartEnergy fluxChartTemperature
  field_simp
  ; ring

/-- This is the manuscript's Euler flux chart, with the Gaussian integration discharged. -/
theorem fluxChartMaxwellian_energy_flux {n : ℕ} {y j p : ℝ}
    (hy : 0 < y) (hp : j ^ 2 * y < p) :
    (∫ ξ : Velocity n, ξ 0 * squaredSpeed ξ / 2 * fluxChartMaxwellian n y j p ξ ∂velocityMeasure n) =
      fluxChartEnergyFlux (gasDimension n) y j p := by
  have he : (fun ξ : Velocity n => ξ 0 * squaredSpeed ξ / 2 * fluxChartMaxwellian n y j p ξ) =
      fun ξ => (ξ 0 * squaredSpeed ξ * fluxChartMaxwellian n y j p ξ) / 2 := by
    funext ξ
    ring
  rw [he, integral_div, fluxChartMaxwellian, maxwellian_energy_flux _ _
    (fluxChartTemperature_pos hy hp), squaredSpeed_normalMean]
  simp only [normalMean, ite_true, fluxChartEnergyFlux, fluxChartTemperature]
  field_simp
  ; ring

theorem fluxChartEnergy_physical {d y j p : ℝ} (hd : 0 < d) (_hy : 0 < y)
    (hp : j ^ 2 * y < p) : j ^ 2 / (2 * (1 / y)) < fluxChartEnergy d y j p := by
  have he : fluxChartEnergy d y j p - j ^ 2 / (2 * (1 / y)) =
      d / 2 * (p - j ^ 2 * y) := by
    unfold fluxChartEnergy
    field_simp
    ; ring
  have h := mul_pos (half_pos hd) (sub_pos.mpr hp)
  rw [← he] at h
  exact sub_pos.mp h

def weakDiffusion (d m : ℝ) : ℝ :=
  d ^ 2 * (d + 2) * momentumFlux m ^ 2 / (4 * (d + 1) ^ 2)

def weakBurgersSpeed (d m : ℝ) : ℝ := ((d + 1) * m ^ 3 / 2) / weakDiffusion d m

theorem weakDiffusion_pos {d : ℝ} (hd : 1 ≤ d) (m : ℝ) : 0 < weakDiffusion d m := by
  unfold weakDiffusion momentumFlux
  have hd0 : 0 < d := by linarith
  positivity

theorem weakBurgersSpeed_pos {d m : ℝ} (hd : 1 ≤ d) (hm : 0 < m) :
    0 < weakBurgersSpeed d m := by
  unfold weakBurgersSpeed
  apply div_pos _ (weakDiffusion_pos hd m)
  positivity

theorem amplitude_pos {d m : ℝ} (hd : 1 ≤ d) (hm : 0 < m)
    (hshock : d + 2 < d * m ^ 2) : 0 < amplitude d m := by
  unfold amplitude
  linarith [downstream_volume_lt_one hd hm hshock]

def leadingShockVolume (d m x : ℝ) : ℝ :=
  sonicVolume d m + amplitude d m * burgersProfile (weakBurgersSpeed d m) (amplitude d m * x)

theorem leadingShockVolume_bounds {d m : ℝ} (hd : 1 ≤ d) (hm : 0 < m)
    (hshock : d + 2 < d * m ^ 2) (x : ℝ) :
    downstreamVolume d m < leadingShockVolume d m x ∧ leadingShockVolume d m x < 1 := by
  have ha := amplitude_pos hd hm hshock
  have hw := abs_lt.mp (abs_burgersProfile_lt_one (weakBurgersSpeed d m) (amplitude d m * x))
  unfold leadingShockVolume
  have hlo := mul_lt_mul_of_pos_left hw.1 ha
  have hhi := mul_lt_mul_of_pos_left hw.2 ha
  unfold sonicVolume amplitude at *
  constructor <;> nlinarith

theorem leadingShockVolume_physical {d m : ℝ} (hd : 1 ≤ d) (hm : 0 < m)
    (hshock : d + 2 < d * m ^ 2) (x : ℝ) :
    0 < leadingShockVolume d m x ∧ 1 ≤ fluxTemperature m (leadingShockVolume d m x) := by
  obtain ⟨hlo, hhi⟩ := leadingShockVolume_bounds hd hm hshock x
  refine ⟨(downstream_volume_pos hd hm).trans hlo, ?_⟩
  have hbase : 0 < m ^ 2 * downstreamVolume d m - 1 := by
    rw [downstream_thermal_factor d m (by linarith) hm.ne']
    positivity
  have hcomp := mul_le_mul_of_nonneg_left hlo.le (sq_nonneg m)
  have hprod := mul_nonneg (sub_nonneg.mpr hhi.le)
    (show 0 ≤ m ^ 2 * leadingShockVolume d m x - 1 by linarith)
  rw [← temperature_minus_one] at hprod
  linarith

theorem leadingShockVolume_limits {d m : ℝ} (hd : 1 ≤ d) (hm : 0 < m)
    (hshock : d + 2 < d * m ^ 2) :
    Tendsto (leadingShockVolume d m) atBot (𝓝 1) ∧
    Tendsto (leadingShockVolume d m) atTop (𝓝 (downstreamVolume d m)) := by
  have ha := amplitude_pos hd hm hshock
  have hc := weakBurgersSpeed_pos hd hm
  have hbot := ((burgersProfile_tendsto_atBot hc).comp
    (tendsto_id.const_mul_atBot ha)).const_mul (amplitude d m)
  have htop := ((burgersProfile_tendsto_atTop hc).comp
    (tendsto_id.const_mul_atTop ha)).const_mul (amplitude d m)
  have hb := hbot.const_add (sonicVolume d m)
  have ht := htop.const_add (sonicVolume d m)
  have hbval : sonicVolume d m + amplitude d m * 1 = 1 := by
    unfold sonicVolume amplitude
    ring
  have htval : sonicVolume d m + amplitude d m * (-1) = downstreamVolume d m := by
    unfold sonicVolume amplitude
    ring
  unfold leadingShockVolume
  constructor
  · simpa only [Function.comp_def, id_eq, hbval, leadingShockVolume] using hb
  · simpa only [Function.comp_def, id_eq, htval, leadingShockVolume] using ht

/-- The leading volume profile solves the exact viscous Euler center equation.
The kinetic correction is not supplied by this theorem. -/
theorem leadingShockVolume_equation {d m : ℝ} (hd : 1 ≤ d) (hm : 0 < m) (x : ℝ) :
    weakDiffusion d m * deriv (leadingShockVolume d m) x +
      eulerEnergyFlux d m (leadingShockVolume d m x) - energyFlux d m = 0 := by
  have h := (((hasDerivAt_burgersProfile (weakBurgersSpeed d m) (amplitude d m * x)).comp x
    ((hasDerivAt_id x).const_mul (amplitude d m))).const_mul (amplitude d m)).const_add (sonicVolume d m)
  have he : deriv (leadingShockVolume d m) x =
      amplitude d m * (-weakBurgersSpeed d m *
        (1 - burgersProfile (weakBurgersSpeed d m) (amplitude d m * x) ^ 2) * amplitude d m) := by
    unfold leadingShockVolume
    simpa only [Function.comp_def, mul_one] using h.deriv
  rw [he]
  have hflux := centered_energy_flux d m
    (amplitude d m * burgersProfile (weakBurgersSpeed d m) (amplitude d m * x))
    (by linarith) hm.ne'
  change weakDiffusion d m * _ +
    eulerEnergyFlux d m (sonicVolume d m + amplitude d m *
      burgersProfile (weakBurgersSpeed d m) (amplitude d m * x)) - energyFlux d m = 0
  rw [add_sub_assoc, hflux]
  unfold weakBurgersSpeed
  have hD := (weakDiffusion_pos hd m).ne'
  field_simp
  ; ring

theorem continuous_weakDiffusion (d : ℝ) : Continuous (weakDiffusion d) := by
  unfold weakDiffusion momentumFlux
  fun_prop

theorem continuous_weakBurgersSpeed {d : ℝ} (hd : 1 ≤ d) : Continuous (weakBurgersSpeed d) := by
  exact ((continuous_const.mul (continuous_id.pow 3)).div_const 2).div
    (continuous_weakDiffusion d) (fun m => (weakDiffusion_pos hd m).ne')

theorem upstreamSpeed_sonic (n : ℕ) :
    0 < upstreamSpeed n 1 ∧ gasDimension n * upstreamSpeed n 1 ^ 2 = gasDimension n + 2 := by
  have hd : 0 < gasDimension n := lt_of_lt_of_le (by norm_num) (gasDimension_ge_one n)
  have hγ : 0 < (gasDimension n + 2) / gasDimension n := by positivity
  constructor
  · unfold upstreamSpeed
    exact mul_pos (Real.sqrt_pos.mpr hγ) (by norm_num)
  · simp only [upstreamSpeed, mul_one, Real.sq_sqrt hγ.le]
    field_simp

theorem amplitude_at_sonic {d m : ℝ} (hd : 1 ≤ d) (hm : 0 < m)
    (hsonic : d * m ^ 2 = d + 2) : amplitude d m = 0 := by
  have hden : (d + 1) * m ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hy : downstreamVolume d m = 1 := by
    unfold downstreamVolume
    rw [div_eq_iff hden]
    nlinarith
  simp [amplitude, hy]

theorem continuousAt_burgersAmplitudeThreshold {c A : ℝ} (hc : 0 < c) (hA : 0 < A) :
    ContinuousAt (fun t => burgersAmplitudeThreshold t A) c := by
  unfold burgersAmplitudeThreshold burgersInverseBound
  fun_prop (disch := positivity)

/-- The explicit scalar contraction threshold is reached at all sufficiently
small supersonic Mach numbers. The kinetic remainder bounds are still needed. -/
theorem small_mach_scalar_threshold (n : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Ma : ℝ, 1 < Ma → Ma < 1 + δ →
      0 < amplitude (gasDimension n) (upstreamSpeed n Ma) ∧
      0 < weakBurgersSpeed (gasDimension n) (upstreamSpeed n Ma) ∧
      amplitude (gasDimension n) (upstreamSpeed n Ma) ≤
        burgersAmplitudeThreshold (weakBurgersSpeed (gasDimension n) (upstreamSpeed n Ma)) A := by
  let d := gasDimension n
  have hd : 1 ≤ d := gasDimension_ge_one n
  have hm := upstreamSpeed_sonic n
  have hc : 0 < weakBurgersSpeed d (upstreamSpeed n 1) := weakBurgersSpeed_pos hd hm.1
  have hα : amplitude d (upstreamSpeed n 1) = 0 := amplitude_at_sonic hd hm.1 hm.2
  have hup : Continuous (upstreamSpeed n) := by unfold upstreamSpeed; fun_prop
  have hαcont : ContinuousAt (fun Ma => amplitude d (upstreamSpeed n Ma)) 1 := by
    unfold amplitude downstreamVolume
    have hd1 : d + 1 ≠ 0 := by linarith
    have hden : (d + 1) * upstreamSpeed n 1 ^ 2 ≠ 0 :=
      mul_ne_zero hd1 (pow_ne_zero 2 hm.1.ne')
    exact (continuousAt_const.sub
      ((((hup.continuousAt.pow 2).add_const d).add_const 2).div
        (continuousAt_const.mul (hup.continuousAt.pow 2)) hden)).div_const 2
  have hccont : ContinuousAt (fun Ma => weakBurgersSpeed d (upstreamSpeed n Ma)) 1 :=
    ((continuous_weakBurgersSpeed hd).comp hup).continuousAt
  have ht : ContinuousAt (fun Ma =>
      burgersAmplitudeThreshold (weakBurgersSpeed d (upstreamSpeed n Ma)) A) 1 :=
    (continuousAt_burgersAmplitudeThreshold hc hA).comp
      (f := fun Ma => weakBurgersSpeed d (upstreamSpeed n Ma)) (x := 1) hccont
  have hval : 0 < burgersAmplitudeThreshold (weakBurgersSpeed d (upstreamSpeed n 1)) A -
      amplitude d (upstreamSpeed n 1) := by
    rw [hα, sub_zero]
    exact burgersAmplitudeThreshold_pos hc hA
  have hevent := (ht.sub hαcont).eventually (lt_mem_nhds hval)
  obtain ⟨δ, hδ, hδprop⟩ := Metric.eventually_nhds_iff.mp hevent
  refine ⟨δ, hδ, fun Ma hMa hclose => ?_⟩
  have hs := upstream_supersonic n hMa
  refine ⟨amplitude_pos hd hs.1 hs.2, weakBurgersSpeed_pos hd hs.1, ?_⟩
  have hdist : dist Ma 1 < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hMa)]
    linarith
  exact (sub_pos.mp (hδprop hdist)).le

end BGK

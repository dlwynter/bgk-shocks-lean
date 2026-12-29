module

public import BGK.CaptureEntropyBudget
public import BGK.WeakShockChart

/-! # Explicit Maxwellian entropy flux

The Gaussian centered heat moment computes the equilibrium entropy flux.
In particular the actual dissipation budget is an explicit scalar function
of the prescribed end states.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology

theorem maxwellian_centeredEnergyFlux_integrable {n : ℕ} (ρ : ℝ) (u : Velocity n)
    {T : ℝ} (hT : 0 < T) :
    Integrable (fun ξ => ξ 0 * squaredSpeed (ξ - u) * maxwellian ρ u T ξ)
      (velocityMeasure n) := by
  have h (j : Fin (n + 1)) :
      Integrable (fun ξ => ξ 0 * (ξ j - u j) ^ 2 * maxwellian ρ u T ξ) (velocityMeasure n) := by
    have hh := (maxwellian_centered_mixed_integrable ρ u hT 0 j 1 2).add
      ((maxwellian_centered_power_integrable ρ u hT j 2).const_mul (u 0))
    convert hh using 1
    funext ξ
    simp only [Pi.add_apply, pow_one]
    ring
  simpa only [squaredSpeed, Pi.sub_apply, Finset.mul_sum, Finset.sum_mul] using
    integrable_finsetSum Finset.univ (fun j _ => h j)

theorem maxwellian_centeredEnergyFlux {n : ℕ} (ρ : ℝ) (u : Velocity n) {T : ℝ} (hT : 0 < T) :
    (∫ ξ, ξ 0 * squaredSpeed (ξ - u) * maxwellian ρ u T ξ ∂velocityMeasure n) =
      gasDimension n * ρ * T * u 0 := by
  have hi (j : Fin (n + 1)) : Integrable
      (fun ξ => ((ξ 0 - u 0) * (ξ j - u j) ^ 2) * maxwellian ρ u T ξ) (velocityMeasure n) := by
    simpa only [pow_one] using maxwellian_centered_mixed_integrable ρ u hT 0 j 1 2
  have hsum := integrable_finsetSum Finset.univ (fun j _ => hi j)
  have he : (fun ξ => ξ 0 * squaredSpeed (ξ - u) * maxwellian ρ u T ξ) =
      fun ξ => (∑ j, ((ξ 0 - u 0) * (ξ j - u j) ^ 2) * maxwellian ρ u T ξ) +
        u 0 * (squaredSpeed (ξ - u) * maxwellian ρ u T ξ) := by
    funext ξ
    simp only [squaredSpeed, Pi.sub_apply, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [he, integral_add hsum ((maxwellian_centered_energy_integrable ρ u hT).const_mul (u 0)),
    integral_finsetSum Finset.univ (fun j _ => hi j), integral_const_mul,
    maxwellian_centered_energy ρ u hT]
  simp only [maxwellian_centered_heat_component ρ u hT, Finset.sum_const_zero, zero_add]
  ring

theorem log_maxwellian {n : ℕ} {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T)
    (u ξ : Velocity n) :
    Real.log (maxwellian ρ u T ξ) =
      Real.log (ρ / Real.sqrt (2 * Real.pi * T) ^ (n + 1)) - squaredSpeed (ξ - u) / (2 * T) := by
  have hc : 0 < ρ / Real.sqrt (2 * Real.pi * T) ^ (n + 1) := by positivity
  rw [maxwellian, Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem kineticEntropyFlux_maxwellian {n : ℕ} {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T)
    (u : Velocity n) :
    kineticEntropyFlux (maxwellian ρ u T) =
      ρ * u 0 * (Real.log ρ - gasDimension n / 2 * Real.log (2 * Real.pi * T) - gasDimension n / 2) := by
  have he : (fun ξ => ξ 0 * maxwellian ρ u T ξ * Real.log (maxwellian ρ u T ξ)) =
      fun ξ => Real.log (ρ / Real.sqrt (2 * Real.pi * T) ^ (n + 1)) *
        (ξ 0 * maxwellian ρ u T ξ) - (1 / (2 * T)) *
          (ξ 0 * squaredSpeed (ξ - u) * maxwellian ρ u T ξ) := by
    funext ξ
    rw [log_maxwellian hρ hT]
    ring
  unfold kineticEntropyFlux
  rw [he, integral_sub ((maxwellian_coordinate_first_integrable ρ u hT 0).const_mul _)
      ((maxwellian_centeredEnergyFlux_integrable ρ u hT).const_mul _),
    integral_const_mul, integral_const_mul, maxwellian_first_moment ρ u hT 0,
    maxwellian_centeredEnergyFlux ρ u hT,
    Real.log_div hρ.ne' (pow_ne_zero _ (Real.sqrt_pos.mpr (by positivity)).ne'),
    Real.log_pow, Real.log_sqrt (by positivity)]
  unfold gasDimension
  field_simp

def shockEntropyBudget (n : ℕ) (Ma : ℝ) : ℝ :=
  let m := upstreamSpeed n Ma
  let y := downstreamVolume (gasDimension n) m
  m * (gasDimension n / 2 * Real.log (fluxTemperature m y) + Real.log y)

theorem endstate_entropy_difference {n : ℕ} {Ma : ℝ} (hMa : 1 < Ma) :
    kineticEntropyFlux (upstreamMaxwellian n Ma) - kineticEntropyFlux (downstreamMaxwellian n Ma) =
      shockEntropyBudget n Ma := by
  obtain ⟨hm, hshock⟩ := upstream_supersonic n hMa
  have hy := downstream_volume_pos (gasDimension_ge_one n) hm
  have hT : 0 < fluxTemperature (upstreamSpeed n Ma)
      (downstreamVolume (gasDimension n) (upstreamSpeed n Ma)) := by
    linarith [downstream_temperature_gt_one (gasDimension_ge_one n) hm hshock]
  rw [upstreamMaxwellian, downstreamMaxwellian, kineticEntropyFlux_maxwellian (by norm_num) (by norm_num),
    kineticEntropyFlux_maxwellian (one_div_pos.mpr hy) hT]
  simp only [normalMean, ite_true, one_mul, mul_one, Real.log_one, zero_sub]
  rw [Real.log_div one_ne_zero hy.ne', Real.log_one,
    Real.log_mul (show 2 * Real.pi ≠ 0 by positivity) hT.ne']
  dsimp [shockEntropyBudget]
  field_simp
  ring

theorem AdmissibleProfile.explicit_entropy_budget {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ}
    (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma) :
    (∫ x, kineticDissipation (f x) (maxwellianSource f x)) = shockEntropyBudget n Ma := by
  rw [hf.entropy_budget hMa, endstate_entropy_difference hMa]

theorem sonic_endstate_values (n : ℕ) :
    downstreamVolume (gasDimension n) (upstreamSpeed n 1) = 1 ∧
      fluxTemperature (upstreamSpeed n 1)
        (downstreamVolume (gasDimension n) (upstreamSpeed n 1)) = 1 := by
  obtain ⟨hm, hs⟩ := upstreamSpeed_sonic n
  have hy : downstreamVolume (gasDimension n) (upstreamSpeed n 1) = 1 := by
    have hd : (gasDimension n + 1) * upstreamSpeed n 1 ^ 2 ≠ 0 := by
      have := gasDimension_ge_one n
      positivity
    rw [downstreamVolume, div_eq_one_iff_eq hd]
    nlinarith
  refine ⟨hy, ?_⟩
  rw [hy]
  unfold fluxTemperature momentumFlux
  ring

theorem shockEntropyBudget_sonic (n : ℕ) : shockEntropyBudget n 1 = 0 := by
  simp only [shockEntropyBudget, (sonic_endstate_values n).1,
    show fluxTemperature (upstreamSpeed n 1) 1 = 1 by
      unfold fluxTemperature momentumFlux; ring,
    Real.log_one, mul_zero, add_zero]

theorem continuousAt_shockEntropyBudget_sonic (n : ℕ) : ContinuousAt (shockEntropyBudget n) 1 := by
  have hm : Continuous (upstreamSpeed n) := by unfold upstreamSpeed; fun_prop
  have hden : (gasDimension n + 1) * upstreamSpeed n 1 ^ 2 ≠ 0 := by
    have := (upstreamSpeed_sonic n).1
    have := gasDimension_ge_one n
    positivity
  have hy : ContinuousAt (fun Ma => downstreamVolume (gasDimension n) (upstreamSpeed n Ma)) 1 := by
    unfold downstreamVolume
    fun_prop (disch := exact hden)
  have hT : ContinuousAt (fun Ma => fluxTemperature (upstreamSpeed n Ma)
      (downstreamVolume (gasDimension n) (upstreamSpeed n Ma))) 1 := by
    unfold fluxTemperature momentumFlux
    fun_prop
  unfold shockEntropyBudget
  exact hm.continuousAt.mul ((continuousAt_const.mul
    (hT.log (by rw [(sonic_endstate_values n).2]; norm_num))).add
      (hy.log (by rw [(sonic_endstate_values n).1]; norm_num)))

theorem shockEntropyBudget_tendsto_sonic (n : ℕ) : Tendsto (shockEntropyBudget n) (𝓝 1) (𝓝 0) := by
  simpa only [shockEntropyBudget_sonic] using (continuousAt_shockEntropyBudget_sonic n).tendsto

/-- Along any family of admissible profiles whose Mach numbers approach
one, the total dissipation tends to zero, uniformly with respect to the
choice of profiles. This does not assert compactness of those profiles. -/
theorem admissible_totalDissipation_tendsto_zero {n : ℕ} {Ma : ℕ → ℝ}
    {f : ℕ → ℝ → Velocity n → ℝ} (hf : ∀ k, AdmissibleProfile n (Ma k) (f k))
    (hMa : ∀ k, 1 < Ma k) (hlim : Tendsto Ma atTop (𝓝 1)) :
    Tendsto (fun k => ∫ x, kineticDissipation (f k x) (maxwellianSource (f k) x)) atTop (𝓝 0) := by
  have he : (fun k => ∫ x, kineticDissipation (f k x) (maxwellianSource (f k) x)) =
      shockEntropyBudget n ∘ Ma := by
    funext k
    exact (hf k).explicit_entropy_budget (hMa k)
  rw [he]
  exact (shockEntropyBudget_tendsto_sonic n).comp hlim

end BGK

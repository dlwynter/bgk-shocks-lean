module

public import BGK.WeakUniformStateSmallness

/-! # The actual physical flux chart of every admissible profile -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology ContDiff BoundedContinuousFunction

def physicalFluxCoordinates {n : ℕ} (b : NaturalState n) : FluxState :=
  (1 / b.1, (b.1 * b.2.1 0, b.1 * ((b.2.1 0) ^ 2 + b.2.2)))

theorem contDiffAt_physicalFluxCoordinates {n : ℕ} {b : NaturalState n} (hb : 0 < b.1) :
    ContDiffAt ℝ ∞ (physicalFluxCoordinates (n := n)) b := by
  unfold physicalFluxCoordinates
  fun_prop (disch := exact hb.ne')

namespace CompactMaxwellianPath
variable {n : ℕ} (p : CompactMaxwellianPath n)

def boundedDensity : ScalarPath := BoundedContinuousFunction.ofNormedAddCommGroup p.rho p.continuous_rho
  p.densityCeiling (fun x => by rw [Real.norm_eq_abs, abs_of_pos (p.positive_rho x)]; exact p.rho_le x)

def boundedNormalMean : ScalarPath := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => p.mean x 0)
  ((continuous_apply 0).comp p.continuous_mean) (1 + p.speedSquaredCeiling) (fun x => by
    rw [Real.norm_eq_abs]
    exact (abs_coordinate_le_one_add_sq (p.mean x) 0).trans
      (add_le_add le_rfl ((coordinate_square_le_squaredSpeed (p.mean x) 0).trans (p.speed_le x))))

def boundedTemperature : ScalarPath := BoundedContinuousFunction.ofNormedAddCommGroup p.temp p.continuous_temp
  p.temperatureCeiling (fun x => by rw [Real.norm_eq_abs, abs_of_pos (p.temp_pos x)]; exact p.temp_le x)

@[simp] theorem boundedDensity_apply (x : ℝ) : p.boundedDensity x = p.rho x := rfl
@[simp] theorem boundedNormalMean_apply (x : ℝ) : p.boundedNormalMean x = p.mean x 0 := rfl
@[simp] theorem boundedTemperature_apply (x : ℝ) : p.boundedTemperature x = p.temp x := rfl

def captureFluxPath : FluxPath :=
  (Ring.inverse p.boundedDensity, (p.boundedDensity * p.boundedNormalMean,
    p.boundedDensity * (p.boundedNormalMean ^ 2 + p.boundedTemperature)))

theorem captureFluxPath_apply {r : ℝ} (hr : 0 < r) (hf : ∀ x, r ≤ p.rho x) (x : ℝ) :
    fluxEvaluationL x p.captureFluxPath = physicalFluxCoordinates (p.physicalState x) := by
  have hρ : p.boundedDensity ∈ PositiveScalarPaths := ⟨r, hr, hf⟩
  simp only [captureFluxPath, fluxEvaluationL_apply, pathInverse_apply hρ, mul_apply,
    add_apply, pow_apply, physicalFluxCoordinates, physicalState, boundedDensity_apply,
    boundedNormalMean_apply, boundedTemperature_apply, one_div]

theorem captureFluxPath_temperature {r : ℝ} (hr : 0 < r) (hf : ∀ x, r ≤ p.rho x) (x : ℝ) :
    fluxTemperaturePath p.captureFluxPath x = p.temp x := by
  have hρ : p.boundedDensity ∈ PositiveScalarPaths := ⟨r, hr, hf⟩
  simp only [fluxTemperaturePath, captureFluxPath, mul_apply, sub_apply, add_apply, pow_apply,
    pathInverse_apply hρ, boundedDensity_apply, boundedNormalMean_apply, boundedTemperature_apply]
  field_simp [(p.positive_rho x).ne']
  <;> ring

theorem captureFluxPath_mem {r : ℝ} (hr : 0 < r) (hf : ∀ x, r ≤ p.rho x) :
    p.captureFluxPath ∈ FluxPathDomain := by
  refine ⟨⟨p.densityCeiling⁻¹, inv_pos.mpr p.densityCeiling_pos, fun x => ?_⟩,
    p.temperatureFloor, p.floor_pos, fun x => ?_⟩
  · change p.densityCeiling⁻¹ ≤ Ring.inverse p.boundedDensity x
    rw [pathInverse_apply ⟨r, hr, hf⟩]
    exact inv_anti₀ (p.positive_rho x) (p.rho_le x)
  · rw [p.captureFluxPath_temperature hr hf]
    exact p.floor_le x

theorem captureFluxPath_physical {r : ℝ} (hr : 0 < r) (hf : ∀ x, r ≤ p.rho x)
    (hu : ∀ x, p.mean x = normalMean n (p.mean x 0)) (x : ℝ) :
    fluxPhysicalState n (fluxEvaluationL x p.captureFluxPath) = p.physicalState x := by
  rw [p.captureFluxPath_apply hr hf]
  unfold fluxPhysicalState physicalFluxCoordinates physicalState
  simp only [one_div_one_div]
  have he : p.rho x * p.mean x 0 * (1 / p.rho x) = p.mean x 0 := by
    field_simp [(p.positive_rho x).ne']
  rw [he, ← hu x]
  congr 2
  unfold fluxChartTemperature
  field_simp [(p.positive_rho x).ne']
  <;> ring

theorem IsShockMomentPath.mean_eq_normal {Ma : ℝ} {p : CompactMaxwellianPath n}
    (hp : p.IsShockMomentPath Ma) (hMa : 1 < Ma) (x : ℝ) :
    p.mean x = normalMean n (p.mean x 0) := by
  have hh := (hp.admissible hMa).mean_eq_normalMean hMa x
  have hm := (hp.admissible hMa).normal_mean_eq hMa x
  rw [hp.momentsMatch.mean_eq] at hh hm
  rw [hm]
  exact hh

theorem captureFluxPath_momentOperator_zero {Ma κ : ℝ} (hp : p.IsShockMomentPath Ma)
    (hMa : 1 < Ma) (hκ : 0 < κ)
    (hA : p.captureFluxPath ∈ FluxPathGaussianDomain n κ) :
    fullFluxPathMomentOperator κ hκ (shockCollisionFlux n (upstreamSpeed n Ma)) p.captureFluxPath = 0 := by
  obtain ⟨r, hr, hf⟩ := hp.density_floor hMa
  have hphy (x : ℝ) := p.captureFluxPath_physical hr hf (hp.mean_eq_normal hMa) x
  have hcmp (x : ℝ) :
      ((fluxPhysicalComponents n p.captureFluxPath).1 x,
        ((fun i => (fluxPhysicalComponents n p.captureFluxPath).2.1 i x),
          (fluxPhysicalComponents n p.captureFluxPath).2.2 x)) = p.physicalState x := by
    rw [← hphy]
    simp only [fluxPhysicalComponents, fluxPhysicalState, fluxEvaluationL_apply,
      pathInverse_apply hA.1.1, one_div, fluxTemperaturePath, fluxChartTemperature,
      mul_apply, sub_apply, pow_apply, normalMean]
    congr 2
    funext i
    by_cases hi : i = 0 <;> simp [hi, normalMean]
  funext i
  apply BoundedContinuousFunction.ext
  intro x
  change physicalComponentMomentOperator κ hκ (collisionMomentIndex i)
    (shockCollisionFlux n (upstreamSpeed n Ma) i) (fluxPhysicalComponents n p.captureFluxPath) x = 0
  rw [← upstreamFlux_collision n Ma i]
  rw [physicalComponentMomentOperator_eq_physical hκ p (fluxPhysicalComponents_mem hA.1)
    (naturalPathInterior_valid hA.2)
    (fun y => congrArg Prod.fst (hcmp y))
    (fun y j => congrFun (congrArg (fun b : NaturalState n => b.2.1) (hcmp y)) j)
    (fun y => congrArg (fun b : NaturalState n => b.2.2) (hcmp y))]
  exact hp.2 x (collisionMomentIndex i)

end CompactMaxwellianPath
end BGK

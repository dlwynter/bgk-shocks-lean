module

public import BGK.SonicFluxShockExistence
public import BGK.MomentProblem

/-! # From the constructed physical flux zero to an admissible kinetic shock -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set MeasureTheory
open scoped Topology BoundedContinuousFunction

/-- Bounded physical component paths give the compact Maxwellian source
class used by the existing characteristic reconstruction theorem. -/
def componentCompactPath {n : ℕ} (P : ComponentPaths n) (hP : P ∈ PhysicalComponentDomain n) :
    CompactMaxwellianPath n where
  rho := P.1
  mean := fun x i => P.2.1 i x
  temp := P.2.2
  continuous_rho := P.1.continuous
  continuous_mean := continuous_pi fun i => (P.2.1 i).continuous
  continuous_temp := P.2.2.continuous
  positive_rho := positiveScalarPath_pos hP.1
  densityCeiling := ‖P.1‖
  speedSquaredCeiling := ‖componentSpeedSquared P‖
  temperatureFloor := Classical.choose hP.2
  temperatureCeiling := ‖P.2.2‖
  floor_pos := (Classical.choose_spec hP.2).1
  rho_le := fun x => (le_abs_self _).trans (P.1.norm_coe_le_norm x)
  speed_le := fun x => by
    have he : squaredSpeed (fun i => P.2.1 i x) = componentSpeedSquared P x := by
      simp [squaredSpeed, componentSpeedSquared]
    rw [he]
    exact (le_abs_self _).trans ((componentSpeedSquared P).norm_coe_le_norm x)
  floor_le := (Classical.choose_spec hP.2).2
  temp_le := fun x => (le_abs_self _).trans (P.2.2.norm_coe_le_norm x)

def fluxCompactPath {n : ℕ} (A : FluxPath) (hA : A ∈ FluxPathDomain) : CompactMaxwellianPath n :=
  componentCompactPath (fluxPhysicalComponents n A) (fluxPhysicalComponents_mem hA)

theorem fluxCompactPath_state {n : ℕ} {A : FluxPath} (hA : A ∈ FluxPathDomain) (x : ℝ) :
    ((fluxCompactPath (n := n) A hA).rho x,
      ((fluxCompactPath (n := n) A hA).mean x, (fluxCompactPath (n := n) A hA).temp x)) =
        fluxPhysicalState n (fluxEvaluationL x A) := by
  apply Prod.ext
  · change Ring.inverse A.1 x = 1 / A.1 x
    rw [pathInverse_apply hA.1, one_div]
  · apply Prod.ext
    · funext i
      by_cases hi : i = 0 <;> simp [fluxCompactPath, componentCompactPath, fluxPhysicalComponents,
        fluxPhysicalState, fluxEvaluationL, normalMean, hi]
    · rfl

theorem fluxCompactPath_tendsto {n : ℕ} {A : FluxPath} (hA : A ∈ FluxPathDomain)
    {l : Filter ℝ} [l.NeBot] {b : FluxState}
    (hlim : Tendsto (fun x => fluxEvaluationL x A) l (𝓝 b)) :
    Tendsto (fun x => ((fluxCompactPath (n := n) A hA).rho x,
      ((fluxCompactPath (n := n) A hA).mean x, (fluxCompactPath (n := n) A hA).temp x))) l
        (𝓝 (fluxPhysicalState n b)) := by
  simp only [fluxCompactPath_state]
  exact (contDiffAt_fluxPhysicalState n (fluxPath_limit_physical hA hlim).1).continuousAt.tendsto.comp hlim

theorem upstreamFlux_collision (n : ℕ) (Ma : ℝ) (i : CollisionIndex n) :
    upstreamFlux n Ma (collisionMomentIndex i) = shockCollisionFlux n (upstreamSpeed n Ma) i := by
  let m := upstreamSpeed n Ma
  have he : upstreamMaxwellian n Ma = fluxChartMaxwellian n 1 m (momentumFlux m) := by
    funext ξ
    simp [upstreamMaxwellian, fluxChartMaxwellian, fluxChartTemperature, momentumFlux, m]
  unfold upstreamFlux
  rw [he, kineticFlux_fluxChartMaxwellian (by norm_num : (0 : ℝ) < 1)
    (by dsimp [momentumFlux]; nlinarith : m ^ 2 * 1 < momentumFlux m)]
  cases i with
  | none => rfl
  | some i =>
    cases i with
    | some i => rfl
    | none =>
      change fluxChartEnergyFlux (gasDimension n) 1 m (momentumFlux m) = energyFlux (gasDimension n) m
      unfold fluxChartEnergyFlux momentumFlux energyFlux
      ring

namespace FluxShockData
variable {n : ℕ} {κ : ℝ} {hκ : 0 < κ} {Ma : ℝ}

def compactPath (F : FluxShockData n κ hκ (upstreamSpeed n Ma)) : CompactMaxwellianPath n :=
  fluxCompactPath F.path F.physical.1

theorem compactPath_endpoints (F : FluxShockData n κ hκ (upstreamSpeed n Ma)) :
    F.compactPath.ShockEndpoints Ma := by
  have hl := fluxCompactPath_tendsto (n := n) F.physical.1 F.left
  have hr := fluxCompactPath_tendsto (n := n) F.physical.1 F.right
  have he : fluxPhysicalState n (1, (upstreamSpeed n Ma, momentumFlux (upstreamSpeed n Ma))) =
      (1, (normalMean n (upstreamSpeed n Ma), 1)) := by
    simp [fluxPhysicalState, fluxChartTemperature, momentumFlux]
  rw [he] at hl
  exact ⟨hl.fst_nhds, hl.snd_nhds.fst_nhds, hl.snd_nhds.snd_nhds,
    hr.fst_nhds, hr.snd_nhds.fst_nhds, hr.snd_nhds.snd_nhds⟩

theorem compactPath_momentOperator_zero (F : FluxShockData n κ hκ (upstreamSpeed n Ma)) :
    ∀ x i, F.compactPath.momentOperator (upstreamFlux n Ma) x i = 0 := by
  have hc (x : ℝ) (i : CollisionIndex n) :
      F.compactPath.momentOperator (upstreamFlux n Ma) x (collisionMomentIndex i) = 0 := by
    have hz := congrArg (fun V : CollisionMomentPaths n => V i x) F.equation
    change physicalComponentMomentOperator κ hκ (collisionMomentIndex i)
      (shockCollisionFlux n (upstreamSpeed n Ma) i) (fluxPhysicalComponents n F.path) x = 0 at hz
    rw [← upstreamFlux_collision n Ma i] at hz
    rw [physicalComponentMomentOperator_eq_physical hκ F.compactPath
      (fluxPhysicalComponents_mem F.physical.1) (naturalPathInterior_valid F.physical.2)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (upstreamFlux n Ma) (collisionMomentIndex i) x] at hz
    exact hz
  intro x i
  cases i with
  | mass => exact hc x none
  | energy => exact hc x (some none)
  | momentum j => exact hc x (some (some j))

theorem compactPath_isShockMomentPath (F : FluxShockData n κ hκ (upstreamSpeed n Ma)) :
    F.compactPath.IsShockMomentPath Ma := ⟨F.compactPath_endpoints, F.compactPath_momentOperator_zero⟩

theorem admissible (F : FluxShockData n κ hκ (upstreamSpeed n Ma)) (hMa : 1 < Ma) :
    AdmissibleProfile n Ma F.compactPath.reconstruct := F.compactPath_isShockMomentPath.admissible hMa

end FluxShockData
end BGK

module

public import BGK.ContinuationFluxChart

/-! # The actual bordered BGK equation in the conservative C₀ space -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter MeasureTheory
open scoped Topology ZeroAtInfty BoundedContinuousFunction

def continuationMomentValue {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) (x : ℝ) : ConservativeState :=
  let p := continuationSourcePath hz
  (p.momentOperator (upstreamFlux n z.1) x .mass,
    (p.momentOperator (upstreamFlux n z.1) x (.momentum 0),
      p.momentOperator (upstreamFlux n z.1) x .energy))

theorem continuationMomentValue_eq_flux {n : ℕ} {κ : ℝ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) (hκ : 0 < κ)
    (hA : continuationFluxPath hz ∈ FluxPathGaussianDomain n κ) (x : ℝ) :
    continuationMomentValue hz x = fluxEvaluationL x (longitudinalMomentPathL n
      (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n (upstreamSpeed n z.1))
        (continuationFluxPath hz))) := by
  have h := fullFluxPathMomentOperator_eq_compact (Ma := z.1) hκ (continuationSourcePath hz) hA
    (continuationFluxPath_physical hz)
  exact Prod.ext (h none x).symm
    (Prod.ext (h (some (some 0)) x).symm (h (some none) x).symm)

theorem continuous_continuationMomentValue {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) : Continuous (continuationMomentValue hz) := by
  obtain ⟨κ, hκ, hA⟩ := exists_continuationGaussianBand hz
  rw [funext (continuationMomentValue_eq_flux hz hκ hA)]
  let F := fullFluxPathMomentOperator κ hκ (shockCollisionFlux n (upstreamSpeed n z.1))
    (continuationFluxPath hz)
  exact (F none).continuous.prodMk ((F (some (some 0))).continuous.prodMk (F (some none)).continuous)

theorem continuationMomentValue_zero_at_infty {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) :
    Tendsto (continuationMomentValue hz) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨κ, hκ, hA⟩ := exists_continuationGaussianBand hz
  have h (i : CollisionIndex n) := pathZeroEnds_iff_cocompact.mp
    (continuationMoment_zero_ends hz hκ hA i)
  rw [funext (continuationMomentValue_eq_flux hz hκ hA)]
  exact (h none).prodMk_nhds ((h (some (some 0))).prodMk_nhds (h (some none)))

def continuationMomentC0 {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) : ConservativeDeviation where
  toFun := continuationMomentValue hz
  continuous_toFun := continuous_continuationMomentValue hz
  zero_at_infty' := continuationMomentValue_zero_at_infty hz

@[simp] theorem continuationMomentC0_apply {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) (x : ℝ) :
    continuationMomentC0 hz x = continuationMomentValue hz x := rfl

/-- The three C₀ equations contain all transverse moment equations as well. -/
theorem continuationMomentC0_zero_iff {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) :
    continuationMomentC0 hz = 0 ↔ (continuationSourcePath hz).IsShockMomentPath z.1 := by
  obtain ⟨κ, hκ, hA⟩ := exists_continuationGaussianBand hz
  constructor
  · intro hzero
    have hlong : longitudinalMomentPathL n
        (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n (upstreamSpeed n z.1))
          (continuationFluxPath hz)) = 0 := by
      have hx (x : ℝ) := (continuationMomentValue_eq_flux hz hκ hA x).symm.trans
        (congrArg (fun f : ConservativeDeviation => f x) hzero)
      apply Prod.ext
      · ext x; exact congrArg Prod.fst (hx x)
      · apply Prod.ext
        · ext x; exact congrArg (fun a : ConservativeState => a.2.1) (hx x)
        · ext x; exact congrArg (fun a : ConservativeState => a.2.2) (hx x)
    have hfull := (fullFluxPathMomentOperator_zero_iff_longitudinal hκ hA).mpr hlong
    have he (i : CollisionIndex n) (x : ℝ) :
        (continuationSourcePath hz).momentOperator (upstreamFlux n z.1) x
          (collisionMomentIndex i) = 0 := by
      rw [← fullFluxPathMomentOperator_eq_compact hκ _ hA (continuationFluxPath_physical hz)]
      exact congrArg (fun F : CollisionMomentPaths n => F i x) hfull
    refine ⟨continuationSourcePath_endpoints hz, fun x i => ?_⟩
    cases i with
    | mass => exact he none x
    | momentum j => exact he (some (some j)) x
    | energy => exact he (some none) x
  · intro hp
    apply ZeroAtInftyContinuousMap.ext
    intro x
    change continuationMomentValue hz x = (0, (0, 0))
    unfold continuationMomentValue
    exact Prod.ext (hp.2 x .mass) (Prod.ext (hp.2 x (.momentum 0)) (hp.2 x .energy))

/-- Off the open physical domain the value is immaterial. On it this is
the actual moment residual together with the original specific-volume phase. -/
def borderedBGKMap (n : ℕ) (z : ℝ × ConservativeDeviation) : ConservativeDeviation × ℝ := by
  classical
  exact if hz : z ∈ ConservativeContinuationDomain n then
    (continuationMomentC0 hz, 1 / (continuationSourcePath hz).rho 0 -
      sonicVolume (gasDimension n) (upstreamSpeed n z.1))
  else 0

theorem borderedBGKMap_zero_iff {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) :
    borderedBGKMap n z = 0 ↔ (continuationSourcePath hz).IsShockMomentPath z.1 ∧
      1 / (continuationSourcePath hz).rho 0 = sonicVolume (gasDimension n) (upstreamSpeed n z.1) := by
  simp only [borderedBGKMap, dif_pos hz, Prod.mk_eq_zero, sub_eq_zero,
    continuationMomentC0_zero_iff hz]

end BGK

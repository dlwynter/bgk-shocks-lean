module

public import BGK.ConservativeSourceLocality

/-! # Weighted Gaussian norm limits of the actual conservative tangent coefficients -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction

theorem constantFluxPathL_gaussian_of_limit {n : ℕ} {κ : ℝ} {A : FluxPath}
    (hA : A ∈ FluxPathGaussianDomain n κ) {l : Filter ℝ} [l.NeBot] {b : FluxState}
    (hlim : Tendsto (fun x => fluxEvaluationL x A) l (𝓝 b)) :
    constantFluxPathL b ∈ FluxPathGaussianDomain n κ := by
  obtain ⟨hy, hp⟩ := fluxPath_limit_physical hA.1 hlim
  have hN := fluxNaturalPath_tendsto (n := n) hA.1 hlim
  rw [constantFluxPathL_apply]
  refine ⟨constantFluxPath_mem hy hp, ?_⟩
  obtain ⟨δ, hδ, hmargin⟩ := hA.2
  refine ⟨δ, hδ, fun x => ?_⟩
  rw [fluxNaturalPath_constant (constantFluxPath_mem hy hp)]
  exact ge_of_tendsto' hN.snd_nhds.snd_nhds hmargin

theorem conservativePath_limit_density_pos {U : FluxPath} (hU : U.1 ∈ PositiveScalarPaths)
    {l : Filter ℝ} [l.NeBot] {b : ConservativeState}
    (hlim : Tendsto (fun x => fluxEvaluationL x U) l (𝓝 b)) : 0 < b.1 := by
  obtain ⟨r, hr, hfloor⟩ := hU
  exact hr.trans_le (ge_of_tendsto' hlim.fst_nhds hfloor)

theorem conservativeFluxPath_tendsto {U : FluxPath} (d : ℝ) (hU : U.1 ∈ PositiveScalarPaths)
    {l : Filter ℝ} [l.NeBot] {b : ConservativeState}
    (hlim : Tendsto (fun x => fluxEvaluationL x U) l (𝓝 b)) :
    Tendsto (fun x => fluxEvaluationL x (conservativeFluxPath d U)) l (𝓝 (conservativeFluxState d b)) := by
  have hh := (contDiffAt_conservativeFluxState d (conservativePath_limit_density_pos hU hlim).ne').continuousAt.tendsto.comp hlim
  simpa only [Function.comp_def, ← conservativeFluxPath_eval d hU] using hh

theorem constantConservativeGaussian_of_limit {n : ℕ} {κ : ℝ} {U : FluxPath}
    (hU : U.1 ∈ PositiveScalarPaths)
    (hA : conservativeFluxPath (gasDimension n) U ∈ FluxPathGaussianDomain n κ)
    {l : Filter ℝ} [l.NeBot] {b : ConservativeState}
    (hlim : Tendsto (fun x => fluxEvaluationL x U) l (𝓝 b)) :
    conservativeFluxPath (gasDimension n) (constantFluxPathL b) ∈ FluxPathGaussianDomain n κ := by
  rw [conservativeFluxPath_constant_state _ (conservativePath_limit_density_pos hU hlim)]
  exact constantFluxPathL_gaussian_of_limit hA (conservativeFluxPath_tendsto _ hU hlim)

/-- Convergence is in operator norm with values in the Gaussian weighted
supremum-norm source space, uniformly over all velocities. -/
theorem conservativeSourceCoefficient_tendsto {n : ℕ} {κ : ℝ} (hκ : 0 < κ) {U : FluxPath}
    (hU : U.1 ∈ PositiveScalarPaths)
    (hA : conservativeFluxPath (gasDimension n) U ∈ FluxPathGaussianDomain n κ)
    {l : Filter ℝ} [l.NeBot] {b : ConservativeState}
    (hlim : Tendsto (fun x => fluxEvaluationL x U) l (𝓝 b)) :
    Tendsto (fun x => conservativeSourceCoefficient (n := n) κ hκ (fluxEvaluationL x U)) l
      (𝓝 (conservativeSourceCoefficient κ hκ b)) :=
  (continuousAt_conservativeSourceCoefficient hκ (conservativePath_limit_density_pos hU hlim)
    (constantConservativeGaussian_of_limit hU hA hlim)).tendsto.comp hlim

theorem continuous_conservativeSourceCoefficient_path {n : ℕ} {κ : ℝ} (hκ : 0 < κ) {U : FluxPath}
    (hU : U.1 ∈ PositiveScalarPaths)
    (hA : conservativeFluxPath (gasDimension n) U ∈ FluxPathGaussianDomain n κ) :
    Continuous (fun x => conservativeSourceCoefficient (n := n) κ hκ (fluxEvaluationL x U)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact ContinuousAt.comp (g := conservativeSourceCoefficient (n := n) κ hκ)
    (f := fun y => fluxEvaluationL y U)
    (continuousAt_conservativeSourceCoefficient hκ (positiveScalarPath_pos hU x)
      (constantConservativeGaussian_of_eval hU hA x))
    ((assembleConservativePathL U).continuous.continuousAt)

def conservativeSourceCoefficientPath {n : ℕ} {κ : ℝ} (hκ : 0 < κ) {U : FluxPath}
    (hU : U.1 ∈ PositiveScalarPaths)
    (hA : conservativeFluxPath (gasDimension n) U ∈ FluxPathGaussianDomain n κ)
    {bm bp : ConservativeState}
    (hl : Tendsto (fun x => fluxEvaluationL x U) atBot (𝓝 bm))
    (hr : Tendsto (fun x => fluxEvaluationL x U) atTop (𝓝 bp)) :
    ℝ →ᵇ (ConservativeState →L[ℝ] GaussianSourceSpace n) :=
  let hc := continuous_conservativeSourceCoefficient_path hκ hU hA
  let hl' : Tendsto (fun x => conservativeSourceCoefficient (n := n) κ hκ (fluxEvaluationL x U)) atBot
      (𝓝 (conservativeSourceCoefficient (n := n) κ hκ bm)) := conservativeSourceCoefficient_tendsto hκ hU hA hl
  let hr' : Tendsto (fun x => conservativeSourceCoefficient (n := n) κ hκ (fluxEvaluationL x U)) atTop
      (𝓝 (conservativeSourceCoefficient (n := n) κ hκ bp)) := conservativeSourceCoefficient_tendsto hκ hU hA hr
  let hb := bounded_above_of_two_limits
    (g := fun x => ‖conservativeSourceCoefficient (n := n) κ hκ (fluxEvaluationL x U)‖) (Continuous.norm (E := ConservativeState →L[ℝ] GaussianSourceSpace n) hc)
    (Filter.Tendsto.norm (E := ConservativeState →L[ℝ] GaussianSourceSpace n) hl')
    (Filter.Tendsto.norm (E := ConservativeState →L[ℝ] GaussianSourceSpace n) hr')
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => conservativeSourceCoefficient κ hκ (fluxEvaluationL x U)) hc hb.choose hb.choose_spec

@[simp] theorem conservativeSourceCoefficientPath_apply {n : ℕ} {κ : ℝ} (hκ : 0 < κ) {U : FluxPath}
    (hU : U.1 ∈ PositiveScalarPaths)
    (hA : conservativeFluxPath (gasDimension n) U ∈ FluxPathGaussianDomain n κ)
    {bm bp : ConservativeState}
    (hl : Tendsto (fun x => fluxEvaluationL x U) atBot (𝓝 bm))
    (hr : Tendsto (fun x => fluxEvaluationL x U) atTop (𝓝 bp)) (x : ℝ) :
    conservativeSourceCoefficientPath hκ hU hA hl hr x =
      conservativeSourceCoefficient κ hκ (fluxEvaluationL x U) := rfl

/-- Both actual prescribed endpoint coefficient limits for every point in
the physical continuation domain; no zero equation or smallness is required. -/
theorem continuationSourceCoefficient_limits {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {z : ℝ × ConservativeDeviation} (hz : z ∈ ConservativeContinuationDomain n)
    (hA : conservativeChartPath n z ∈ FluxPathGaussianDomain n κ) :
    Tendsto (fun x => conservativeSourceCoefficient (n := n) κ hκ (conservativeStatePath n z x)) atBot
      (𝓝 (conservativeSourceCoefficient κ hκ (conservativePhysicalState (upstreamPhysicalState n z.1)))) ∧
    Tendsto (fun x => conservativeSourceCoefficient (n := n) κ hκ (conservativeStatePath n z x)) atTop
      (𝓝 (conservativeSourceCoefficient κ hκ (conservativePhysicalState (downstreamPhysicalState n z.1)))) :=
  ⟨conservativeSourceCoefficient_tendsto hκ (conservativeStatePath_density_floor hz) hA
      (conservativeStatePath_limits n z).1,
    conservativeSourceCoefficient_tendsto hκ (conservativeStatePath_density_floor hz) hA
      (conservativeStatePath_limits n z).2⟩

end BGK

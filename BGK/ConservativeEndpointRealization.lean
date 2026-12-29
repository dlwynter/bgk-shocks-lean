module

public import BGK.ConservativeCompactC0

/-! # Common-band endpoint realizations for the actual continuation derivative -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter
open scoped Topology ZeroAtInfty BoundedContinuousFunction

theorem conservativePhysicalState_upstream_flux (n : ℕ) (Ma : ℝ) :
    conservativePhysicalState (upstreamPhysicalState n Ma) =
      fluxConservativeState (gasDimension n)
        (1, (upstreamSpeed n Ma, momentumFlux (upstreamSpeed n Ma))) := by
  have h : fluxPhysicalState n (1, (upstreamSpeed n Ma, momentumFlux (upstreamSpeed n Ma))) =
      upstreamPhysicalState n Ma := by
    simp [fluxPhysicalState, upstreamPhysicalState, fluxChartTemperature, momentumFlux]
  rw [← h]
  exact conservativePhysicalState_fluxPhysicalState n one_ne_zero

theorem conservativePhysicalState_downstream_flux (n : ℕ) {Ma : ℝ} (hMa : 1 < Ma) :
    conservativePhysicalState (downstreamPhysicalState n Ma) =
      fluxConservativeState (gasDimension n)
        (downstreamVolume (gasDimension n) (upstreamSpeed n Ma),
          (upstreamSpeed n Ma, momentumFlux (upstreamSpeed n Ma))) := by
  have h : fluxPhysicalState n
      (downstreamVolume (gasDimension n) (upstreamSpeed n Ma),
        (upstreamSpeed n Ma, momentumFlux (upstreamSpeed n Ma))) = downstreamPhysicalState n Ma := by
    rfl
  rw [← h]
  exact conservativePhysicalState_fluxPhysicalState n (downstreamFluxState_physical n hMa).1.ne'

/-- The endpoint inverse is realized by the actual BCF derivative for the
same Gaussian band, on every continuous C₀ direction. -/
theorem nonsonicConservativeC0Equiv_embedded {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {b : FluxState} (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hj : b.2.1 ≠ 0)
    (hY : fluxEnergyY n b ≠ 0)
    (hA : constantFluxPath b.1 b.2.1 b.2.2 ∈ FluxPathGaussianDomain n κ) :
    conservativeC0Embedding.toContinuousLinearMap.comp
        (nonsonicConservativeC0Equiv hκ hy hp hj hY hA).toContinuousLinearMap =
      (conservativeMomentDerivativeBCF (n := n) κ hκ
        (constantFluxPathL (fluxConservativeState (gasDimension n) b))).comp
          conservativeC0Embedding.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro w
  apply conservativePathComponentsEquiv.injective
  change splitConservativePathL (nonsonicConservativeC0Equiv hκ hy hp hj hY hA w).toBCF = _
  rw [nonsonicConservativeC0Equiv_actual hκ hy hp hj hY hA (fun _ => 0)]
  simp only [conservativeMomentDerivativeBCF, ContinuousLinearMap.comp_apply,
    constantFluxPathL_apply]
  rfl

/-- Both endpoint operators are C₀ isomorphisms in any Gaussian band valid
for the actual physical path. The endpoint band hypotheses are consequences
of its prescribed limits, not separate assumptions. -/
theorem continuationEndpointC0_realizations {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {z : ℝ × ConservativeDeviation} (hz : z ∈ ConservativeContinuationDomain n)
    (hA : conservativeChartPath n z ∈ FluxPathGaussianDomain n κ) :
    ∃ em ep : ConservativeDeviation ≃L[ℝ] ConservativeDeviation,
      conservativeC0Embedding.toContinuousLinearMap.comp em.toContinuousLinearMap =
        (conservativeMomentDerivativeBCF (n := n) κ hκ
          (constantFluxPathL (conservativePhysicalState (upstreamPhysicalState n z.1)))).comp
            conservativeC0Embedding.toContinuousLinearMap ∧
      conservativeC0Embedding.toContinuousLinearMap.comp ep.toContinuousLinearMap =
        (conservativeMomentDerivativeBCF (n := n) κ hκ
          (constantFluxPathL (conservativePhysicalState (downstreamPhysicalState n z.1)))).comp
            conservativeC0Embedding.toContinuousLinearMap := by
  have hd : gasDimension n ≠ 0 := (lt_of_lt_of_le zero_lt_one (gasDimension_ge_one n)).ne'
  have hU := conservativeStatePath_density_floor hz
  have hm := constantConservativeGaussian_of_limit hU hA (conservativeStatePath_limits n z).1
  have hp := constantConservativeGaussian_of_limit hU hA (conservativeStatePath_limits n z).2
  rw [conservativePhysicalState_upstream_flux, constantFluxPathL_apply,
    conservativeFluxPath_constant hd (by norm_num)] at hm
  rw [conservativePhysicalState_downstream_flux n hz.1, constantFluxPathL_apply,
    conservativeFluxPath_constant hd (downstreamFluxState_physical n hz.1).1] at hp
  have hmp : (upstreamSpeed n z.1) ^ 2 * (1 : ℝ) < momentumFlux (upstreamSpeed n z.1) := by
    unfold momentumFlux
    linarith
  let em := nonsonicConservativeC0Equiv hκ (by norm_num : (0 : ℝ) < 1) hmp
    (upstream_supersonic n hz.1).1.ne' (fluxEnergyY_upstream_neg n hz.1).ne hm
  let ep := nonsonicConservativeC0Equiv hκ (downstreamFluxState_physical n hz.1).1
    (downstreamFluxState_physical n hz.1).2 (upstream_supersonic n hz.1).1.ne'
    (fluxEnergyY_downstream_pos n hz.1).ne' hp
  refine ⟨em, ep, ?_, ?_⟩
  · rw [conservativePhysicalState_upstream_flux]
    exact nonsonicConservativeC0Equiv_embedded hκ _ _ _ _ hm
  · rw [conservativePhysicalState_downstream_flux n hz.1]
    exact nonsonicConservativeC0Equiv_embedded hκ _ _ _ _ hp

end BGK

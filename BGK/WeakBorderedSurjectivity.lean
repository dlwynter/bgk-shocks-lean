module

public import BGK.BorderedSonicRange
public import BGK.SonicReconstructionRange

/-! # Full original C₀ surjectivity from the actual regular weak reduction -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology BoundedContinuousFunction ZeroAtInfty
attribute [local irreducible] fluxSonicPhysicalInverseL fluxSonicPhysicalL

theorem fluxSonicPhysicalInverseL_zero_ends {n : ℕ} {m : ℝ} (hm : 0 < m)
    (V : FluxPath) (hV : FluxZeroEnds V) :
    FluxZeroEnds (fluxSonicPhysicalInverseL (n := n) hm V) := by
  have hl := fluxSonicPhysicalInverseL_zero_limit (n := n) hm V
    (fun t => by simpa only [sub_eq_add_neg, id_eq] using tendsto_atBot_add_const_right atBot (-t) tendsto_id)
    hV.limits.1
  have hr := fluxSonicPhysicalInverseL_zero_limit (n := n) hm V
    (fun t => by simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-t) tendsto_id)
    hV.limits.2
  exact ⟨⟨hl.fst_nhds, hr.fst_nhds⟩,
    ⟨hl.snd_nhds.fst_nhds, hr.snd_nhds.fst_nhds⟩,
    ⟨hl.snd_nhds.snd_nhds, hr.snd_nhds.snd_nhds⟩⟩

namespace BGKSlaveMapData
variable {n : ℕ} {κ m M R : ℝ} {hκ : 0 < κ} {hm : 0 < m}

/-- Surjectivity is proved in the original continuous C₀ domain and target.
The scalar inverse only generates a dense part of the range; actual
Fredholm closed range, chart inversion, and the C₀ slave solve complete it. -/
theorem bordered_surjective (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : 0 < amplitude (gasDimension n) m)
    (hends : ∀ w : ScalarPath, ‖w‖ ≤ M → Tendsto w atBot (𝓝 1) → Tendsto w atTop (𝓝 (-1)) →
      NoncenterZeroEnds (D.normalized w))
    (hD : ∀ w : ScalarPath, ‖w‖ < M → ∀ u : ScalarPath, PathZeroEnds u →
      NoncenterZeroEnds (fderiv ℝ D.normalized w u))
    {v : PhaseC1} (hv : ‖(burgersPathJet (weakBurgersSpeed (gasDimension n) m) v).1‖ < M)
    (hsmall : ‖sonicSlaveSolverL (n := n) hm‖ *
      ‖fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m))
        (amplitude (gasDimension n) m • pathScaleL ℝ (amplitude (gasDimension n) m)
            (burgersPathJet (weakBurgersSpeed (gasDimension n) m) v).1,
          D.toFun (pathScaleL ℝ (amplitude (gasDimension n) m)
            (burgersPathJet (weakBurgersSpeed (gasDimension n) m) v).1))‖ < 1)
    (e : PhaseC1 ≃L[ℝ] DecayingFunction)
    (he : HasFDerivAt (burgersReducedMap (weakBurgersSpeed (gasDimension n) m)
      (D.burgersRemainder (weakBurgersSpeed (gasDimension n) m))) e.toContinuousLinearMap v)
    {z : ℝ × ConservativeDeviation} (hz : z ∈ ConservativeContinuationDomain n)
    (hmz : upstreamSpeed n z.1 = m)
    (hchart : conservativeChartPath n z =
      D.reconstructedFluxPath (burgersPathJet (weakBurgersSpeed (gasDimension n) m) v).1) :
    Function.Surjective (borderedBGKDerivative n z) := by
  let w := (burgersPathJet (weakBurgersSpeed (gasDimension n) m) v).1
  let A := D.reconstructedFluxPath w
  let F := fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)
  let L : FluxPath →L[ℝ] FluxPath := (sonicFullSolverL (n := n) hm).comp (fderiv ℝ F A)
  let Rg := (borderedSonicLinear (n := n) hm z).range
  have hA : A ∈ FluxPathGaussianDomain n κ := D.reconstructedFluxPath_physical hv.le
  have hAz : conservativeChartPath n z ∈ FluxPathGaussianDomain n κ := hchart.symm ▸ hA
  have hclosed : IsClosed (Rg : Set (FluxPath × ℝ)) := isClosed_borderedSonicLinear_range hκ hm D.base_mem hz
  have hL (V : FluxPath) (hV : FluxZeroEnds V) : FluxZeroEnds (L V) := by
    have hf := fderiv_fullFluxPathMomentOperator_zero_ends hκ (shockCollisionFlux n m) hA V hV
    exact ⟨sonicCenterSolverL_zero_ends hm _ hf, sonicSlaveSolverL_zero_ends hm _ hf⟩
  have hmem (V : FluxPath) (hV : FluxZeroEnds V) : (L V, V.1 0) ∈ Rg := by
    have hh := mem_borderedSonicLinear_range hκ hm hz hAz V hV
    rw [hmz, hchart] at hh
    exact hh
  have hcenter (f : ScalarPath) (hf : PathZeroEnds f) : ((f, 0), 0) ∈ Rg := by
    apply closed_flux_range_center Rg hclosed _ f hf
    intro g hg
    obtain ⟨V, hV, hp, hLV⟩ := D.reconstructed_resolvent_range ha hends hD hv e he g hg
    have hh := hmem V hV
    change L V = (transportPathL (-1) g, 0) at hLV
    rwa [hLV, hp] at hh
  have hslave (b : NoncenterPath) (hb : NoncenterZeroEnds b) :
      ∃ Z : NoncenterPath, NoncenterZeroEnds Z ∧ (L (0,Z)).2 = b := by
    obtain ⟨Z, hZ, hsolve⟩ := exists_linearized_slave_forcing hκ hm D.base_mem hA hsmall b hb
    exact ⟨Z, hZ, hsolve⟩
  intro b
  let B := sonicOutputEmbedding (n := n) hm b
  have hB : FluxZeroEnds B.1 :=
    fluxSonicPhysicalInverseL_zero_ends hm _ (splitConservativeC0_zero_ends b.1)
  obtain ⟨u, hu⟩ := closed_flux_range_all Rg L hL hmem hcenter hslave B.1 hB B.2
  refine ⟨u, (sonicOutputEmbedding_isClosedEmbedding hκ hm D.base_mem).injective ?_⟩
  exact hu

end BGKSlaveMapData
end BGK

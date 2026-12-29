module

public import BGK.ConservativeEndpointRealization
public import BGK.PartitionedParametrix
public import Mathlib.Analysis.Normed.Operator.Fredholm.Open

/-! # Fredholmness of the actual BGK derivative on the physical C₀ domain -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter
open scoped Topology ZeroAtInfty BoundedContinuousFunction

theorem scalarMultiplyC0L_partition (χ : ScalarPath) :
    scalarMultiplyC0L (1 - χ) + scalarMultiplyC0L χ = 1 := by
  apply ContinuousLinearMap.ext
  intro w
  apply ZeroAtInftyContinuousMap.ext
  intro x
  change ((1 : ℝ) - χ x) • w x + χ x • w x = w x
  rw [← add_smul, sub_add_cancel, one_smul]

/-- Fredholmness on the full physical continuation domain, not only at zeros
or at small shocks. The two-sided parametrix uses the actual endpoint inverses
and the proved compact flight commutators and tail-freezing errors. -/
theorem conservativeMomentDerivativeC0_isFredholm {n : ℕ}
    {z : ℝ × ConservativeDeviation} (hz : z ∈ ConservativeContinuationDomain n) :
    (conservativeMomentDerivativeC0 n z).IsFredholm := by
  obtain ⟨κ, hκ, hA⟩ := exists_continuationGaussianBand hz
  rw [continuationFluxPath_eq_chart hz] at hA
  obtain ⟨em, ep, hem, hep⟩ := continuationEndpointC0_realizations hκ hz hA
  have hreal := conservativeMomentDerivativeC0_embedded hκ hz hA
  have hf := continuationMomentDerivativeBCF_freezing_compact hκ hz hA
  have hU := conservativeStatePath_density_floor hz
  have hl := (conservativeStatePath_limits n z).1
  have hr := (conservativeStatePath_limits n z).2
  have hχl : Tendsto referenceWeightBCF atBot (𝓝 0) := referenceWeight_limits.1
  have hχr : Tendsto referenceWeightBCF atTop (𝓝 1) := referenceWeight_limits.2
  have hcl : Tendsto (1 - referenceWeightBCF : ScalarPath) atBot (𝓝 1) := by
    change Tendsto (fun x => (1 : ℝ) - referenceWeightBCF x) atBot (𝓝 1)
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hχl
  have hcr : Tendsto (1 - referenceWeightBCF : ScalarPath) atTop (𝓝 0) := by
    change Tendsto (fun x => (1 : ℝ) - referenceWeightBCF x) atTop (𝓝 0)
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hχr
  apply isFredholm_of_partitioned_inverses _
    (scalarMultiplyC0L (1 - referenceWeightBCF)) (scalarMultiplyC0L referenceWeightBCF)
    em ep (scalarMultiplyC0L_partition referenceWeightBCF)
  · exact isCompactOperator_C0_freezing_of_realization _ _ _ _ hreal hem _ hf.1
  · exact isCompactOperator_C0_freezing_of_realization _ _ _ _ hreal hep _ hf.2
  · exact conservativeMomentDerivativeC0_commutator_compact hz _ hcl hcr
  · exact conservativeMomentDerivativeC0_commutator_compact hz _ hχl hχr
  · apply isCompactOperator_C0_commutator_of_realization _ _ hem
    have hρ : (constantFluxPathL (conservativePhysicalState (upstreamPhysicalState n z.1))).1 ∈
        PositiveScalarPaths := ⟨_, conservativePath_limit_density_pos hU hl,
      fun _ => by simp only [constantFluxPathL_apply, constantFluxPath]; exact le_rfl⟩
    exact isCompactOperator_conservativeMomentDerivativeBCF_commutator hκ hρ
      (constantConservativeGaussian_of_limit hU hA hl) _ hcl hcr
  · apply isCompactOperator_C0_commutator_of_realization _ _ hep
    have hρ : (constantFluxPathL (conservativePhysicalState (downstreamPhysicalState n z.1))).1 ∈
        PositiveScalarPaths := ⟨_, conservativePath_limit_density_pos hU hr,
      fun _ => by simp only [constantFluxPathL_apply, constantFluxPath]; exact le_rfl⟩
    exact isCompactOperator_conservativeMomentDerivativeBCF_commutator hκ hρ
      (constantConservativeGaussian_of_limit hU hA hr) _ hχl hχr

end BGK

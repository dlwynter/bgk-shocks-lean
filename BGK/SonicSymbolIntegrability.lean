module

public import BGK.SymbolDecay
public import BGK.WeightedInverseEstimates
public import BGK.SymbolOperatorRegularity
public import BGK.ResolvedSymbolLp
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # Resolved-moment expansion of the actual sonic symbol correction -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open Bornology
open scoped Topology ENNReal

theorem kineticSymbol_resolved_expansion {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (k : ℝ) (a : CollisionCoefficients n) :
    kineticSymbol η k a = -velocityMomentSymbol η 0 a +
      (resolvedMomentSymbol η 0 0 k a + resolvedMomentSymbol η 1 0 k a) := by
  funext i
  change (∫ ξ, kineticSymbolIntegrand η k a i ξ ∂velocityMeasure n) =
    -(∫ ξ, velocityMomentIntegrand η 0 a i ξ ∂velocityMeasure n) +
      ((∫ ξ, resolvedMomentIntegrand η 0 0 k a i ξ ∂velocityMeasure n) +
       ∫ ξ, resolvedMomentIntegrand η 1 0 k a i ξ ∂velocityMeasure n)
  rw [← integral_neg, ← integral_add (resolvedMoment_integrable hc 0 0 k a i) (resolvedMoment_integrable hc 1 0 k a i)]
  have hsum := (resolvedMoment_integrable hc 0 0 k a i).add (resolvedMoment_integrable hc 1 0 k a i)
  change Integrable (fun ξ => resolvedMomentIntegrand η 0 0 k a i ξ + resolvedMomentIntegrand η 1 0 k a i ξ) _ at hsum
  have hneg : Integrable (fun ξ => -velocityMomentIntegrand η 0 a i ξ) (velocityMeasure n) :=
    (velocityMoment_integrable hc 0 a i).neg
  rw [← integral_add hneg hsum]
  apply integral_congr_ae
  exact Eventually.of_forall fun ξ => by
    dsimp only
    simp only [kineticSymbolIntegrand, kineticSymbolMultiplier, resolvedMomentIntegrand,
      velocityMomentIntegrand, resolventJet_zero, pow_zero, pow_one]
    ring

theorem centerSymbol_resolved_expansion {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (k : ℝ) (a : CollisionCoefficients n) :
    centerSymbol η k a = velocityMomentSymbol η 0 a + velocityMomentSymbol η 1 a -
      (resolvedMomentSymbol η 0 0 k a + (2 : ℂ) • resolvedMomentSymbol η 1 0 k a +
        resolvedMomentSymbol η 2 0 k a) := by
  funext i
  change (∫ ξ, centerSymbolIntegrand η k a i ξ ∂velocityMeasure n) =
    ((∫ ξ, velocityMomentIntegrand η 0 a i ξ ∂velocityMeasure n) +
      ∫ ξ, velocityMomentIntegrand η 1 a i ξ ∂velocityMeasure n) -
    (((∫ ξ, resolvedMomentIntegrand η 0 0 k a i ξ ∂velocityMeasure n) +
       2 * ∫ ξ, resolvedMomentIntegrand η 1 0 k a i ξ ∂velocityMeasure n) +
       ∫ ξ, resolvedMomentIntegrand η 2 0 k a i ξ ∂velocityMeasure n)
  rw [← integral_add (velocityMoment_integrable hc 0 a i) (velocityMoment_integrable hc 1 a i), ← integral_const_mul]
  rw [← integral_add (resolvedMoment_integrable hc 0 0 k a i) ((resolvedMoment_integrable hc 1 0 k a i).const_mul 2)]
  have hsum := (resolvedMoment_integrable hc 0 0 k a i).add ((resolvedMoment_integrable hc 1 0 k a i).const_mul 2)
  change Integrable (fun ξ => resolvedMomentIntegrand η 0 0 k a i ξ + 2 * resolvedMomentIntegrand η 1 0 k a i ξ) _ at hsum
  rw [← integral_add hsum (resolvedMoment_integrable hc 2 0 k a i)]
  have hright := hsum.add (resolvedMoment_integrable hc 2 0 k a i)
  have hleft := (velocityMoment_integrable hc 0 a i).add (velocityMoment_integrable hc 1 a i)
  change Integrable (fun ξ => velocityMomentIntegrand η 0 a i ξ + velocityMomentIntegrand η 1 a i ξ) _ at hleft
  change Integrable (fun ξ => resolvedMomentIntegrand η 0 0 k a i ξ + 2 * resolvedMomentIntegrand η 1 0 k a i ξ +
    resolvedMomentIntegrand η 2 0 k a i ξ) _ at hright
  rw [← integral_sub hleft hright]
  apply integral_congr_ae
  exact Eventually.of_forall fun ξ => by
    dsimp only
    simp only [centerSymbolIntegrand, kineticSymbolIntegrand, kineticSymbolMultiplier,
      resolvedMomentIntegrand, velocityMomentIntegrand, resolventJet_zero, pow_zero, pow_one]
    ring

def sonicResolvedCorrection {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (q : ℕ) (k : ℝ) (a : CollisionCoefficients n) : CollisionCoefficients n :=
  (resolvedMomentSymbol η 0 q k (a - fluxKernelProjection η hc a) +
    resolvedMomentSymbol η 1 q k (a - fluxKernelProjection η hc a)) -
      (resolvedMomentSymbol η 0 q k (fluxKernelProjection η hc a) +
        (2 : ℂ) • resolvedMomentSymbol η 1 q k (fluxKernelProjection η hc a) +
          resolvedMomentSymbol η 2 q k (fluxKernelProjection η hc a))

theorem sonicSymbolRemainder_apply {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (k : ℝ) (a : CollisionCoefficients n) :
    sonicSymbolRemainder η hc k a = sonicResolvedCorrection η hc 0 k a := by
  change (sonicSymbolL η hc k a) - sonicInfinityEquiv η hc a = _
  rw [sonicSymbolL_apply, kineticSymbol_resolved_expansion hc, centerSymbol_resolved_expansion hc,
    fluxKernelProjection_zero_flux, add_zero]
  have he : sonicInfinityEquiv η hc a =
      (2 : ℂ) • velocityMomentSymbol η 0 (fluxKernelProjection η hc a) - velocityMomentSymbol η 0 a := by
    change (velocityMomentSymbolL η hc 0) ((2 : ℂ) • fluxKernelProjection η hc a - a) = _
    rw [map_sub, map_smul]
    rfl
  have hs : velocityMomentSymbol η 0 (a - fluxKernelProjection η hc a) =
      velocityMomentSymbol η 0 a - velocityMomentSymbol η 0 (fluxKernelProjection η hc a) :=
    (velocityMomentSymbolL η hc 0).map_sub _ _
  rw [he, hs]
  unfold sonicResolvedCorrection
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem hasDerivAt_sonicResolvedCorrection {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (q : ℕ) (k : ℝ) (a : CollisionCoefficients n) (i : CollisionIndex n) :
    HasDerivAt (fun t => sonicResolvedCorrection η hc q t a i)
      (sonicResolvedCorrection η hc (q + 1) k a i) k :=
  ((hasDerivAt_resolvedMomentSymbol hc 0 q k _ i).add
    (hasDerivAt_resolvedMomentSymbol hc 1 q k _ i)).sub
      (((hasDerivAt_resolvedMomentSymbol hc 0 q k _ i).add
        ((hasDerivAt_resolvedMomentSymbol hc 1 q k _ i).const_mul 2)).add
          (hasDerivAt_resolvedMomentSymbol hc 2 q k _ i))

def sonicCorrectionCLM {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (q : ℕ) (k : ℝ) : CollisionOperator n :=
  let P := (fluxKernelProjection η hc).toContinuousLinearMap
  (resolvedMomentCLM η hc 0 q k + resolvedMomentCLM η hc 1 q k) * (1 - P) -
    (resolvedMomentCLM η hc 0 q k + resolvedMomentCLM η hc 1 q k +
      resolvedMomentCLM η hc 1 q k + resolvedMomentCLM η hc 2 q k) * P

theorem sonicCorrectionCLM_apply {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (q : ℕ) (k : ℝ) (a : CollisionCoefficients n) :
    sonicCorrectionCLM η hc q k a = sonicResolvedCorrection η hc q k a := by
  funext i
  change (resolvedMomentSymbol η 0 q k (a - fluxKernelProjection η hc a) i +
    resolvedMomentSymbol η 1 q k (a - fluxKernelProjection η hc a) i) -
      (resolvedMomentSymbol η 0 q k (fluxKernelProjection η hc a) i +
        resolvedMomentSymbol η 1 q k (fluxKernelProjection η hc a) i +
          resolvedMomentSymbol η 1 q k (fluxKernelProjection η hc a) i +
            resolvedMomentSymbol η 2 q k (fluxKernelProjection η hc a) i) = _
  simp only [sonicResolvedCorrection, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem sonicCorrectionCLM_zero {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :
    sonicCorrectionCLM η hc 0 = sonicSymbolRemainder η hc := by
  funext k
  ext a : 1
  rw [sonicCorrectionCLM_apply, sonicSymbolRemainder_apply]

theorem hasDerivAt_sonicCorrectionCLM {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (q : ℕ) (k : ℝ) : HasDerivAt (sonicCorrectionCLM η hc q) (sonicCorrectionCLM η hc (q + 1) k) k :=
  (((hasDerivAt_resolvedMomentCLM η hc 0 q k).add
    (hasDerivAt_resolvedMomentCLM η hc 1 q k)).mul_const _).sub
      (((((hasDerivAt_resolvedMomentCLM η hc 0 q k).add
        (hasDerivAt_resolvedMomentCLM η hc 1 q k)).add
          (hasDerivAt_resolvedMomentCLM η hc 1 q k)).add
            (hasDerivAt_resolvedMomentCLM η hc 2 q k)).mul_const _)

theorem sonicResolvedCorrection_memLp_two {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (q : ℕ) (a : CollisionCoefficients n) (i : CollisionIndex n) :
    MemLp (fun k => sonicResolvedCorrection η hc q k a i) 2 volume :=
  ((resolvedMomentSymbol_memLp_two hc 0 q _ i).add
    (resolvedMomentSymbol_memLp_two hc 1 q _ i)).sub
      (((resolvedMomentSymbol_memLp_two hc 0 q _ i).add
        ((resolvedMomentSymbol_memLp_two hc 1 q _ i).const_mul 2)).add
          (resolvedMomentSymbol_memLp_two hc 2 q _ i))

/-- Every frequency derivative of the actual regularized symbol correction
is square integrable in operator norm, including the zeroth derivative. -/
theorem sonicCorrectionCLM_memLp_two {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (q : ℕ) :
    MemLp (sonicCorrectionCLM η hc q) 2 volume := by
  let e : CollisionOperator n ≃L[ℂ] (CollisionIndex n → CollisionCoefficients n) :=
    ContinuousLinearEquiv.piRing (CollisionIndex n)
  have he : MemLp (fun k => e (sonicCorrectionCLM η hc q k)) 2 volume := by
    apply memLp_pi_iff.mpr
    intro j
    apply memLp_pi_iff.mpr
    intro i
    change MemLp (fun k => sonicCorrectionCLM η hc q k (Pi.single j 1) i) 2 volume
    simp only [sonicCorrectionCLM_apply]
    exact sonicResolvedCorrection_memLp_two η hc q (Pi.single j 1) i
  have hh := e.symm.toContinuousLinearMap.comp_memLp' he
  change MemLp (fun k => e.symm (e (sonicCorrectionCLM η hc q k))) 2 volume at hh
  simpa only [e.symm_apply_apply] using hh

theorem sonicSymbolRemainder_memLp_two {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :
    MemLp (sonicSymbolRemainder η hc) 2 volume := by
  rw [← sonicCorrectionCLM_zero]
  exact sonicCorrectionCLM_memLp_two η hc 0

theorem sonicInverseRemainder_memLp_two {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :
    MemLp (sonicInverseRemainder η hc) 2 volume :=
  sonicInverseRemainder_memLp η hc (sonicSymbolRemainder_memLp_two η hc)

theorem sonicCorrectionCLM_tendsto_zero {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (q : ℕ) :
    Tendsto (sonicCorrectionCLM η hc q) (cobounded ℝ) (𝓝 0) := by
  change Tendsto (fun k => sonicCorrectionCLM η hc q k) (cobounded ℝ) (𝓝 0)
  have hh := (((resolvedMomentCLM_tendsto_zero η hc 0 q).add
    (resolvedMomentCLM_tendsto_zero η hc 1 q)).mul_const
      (1 - (fluxKernelProjection η hc).toContinuousLinearMap)).sub
        (((((resolvedMomentCLM_tendsto_zero η hc 0 q).add
          (resolvedMomentCLM_tendsto_zero η hc 1 q)).add
            (resolvedMomentCLM_tendsto_zero η hc 1 q)).add
              (resolvedMomentCLM_tendsto_zero η hc 2 q)).mul_const
                (fluxKernelProjection η hc).toContinuousLinearMap)
  simpa only [sonicCorrectionCLM, zero_add, zero_mul, sub_zero] using hh

theorem sonicCorrectionCLM_uniform_bound {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, ‖sonicCorrectionCLM η hc q k‖ ≤ C :=
  exists_norm_bound_of_continuous_tendsto_cobounded
    (continuous_iff_continuousAt.mpr fun k => (hasDerivAt_sonicCorrectionCLM η hc q k).continuousAt)
    (sonicCorrectionCLM_tendsto_zero η hc q)

theorem hasDerivAt_sonicSymbolCLM {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (k : ℝ) :
    HasDerivAt (sonicSymbolCLM η hc) (sonicCorrectionCLM η hc 1 k) k := by
  have hh := (hasDerivAt_sonicCorrectionCLM η hc 0 k).add_const
    (sonicInfinityEquiv η hc : CollisionOperator n)
  simpa only [sonicCorrectionCLM_zero, sonicSymbolRemainder, sub_add_cancel] using hh

end BGK

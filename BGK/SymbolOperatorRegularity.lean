module

public import BGK.SymbolRegularity
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Operator-norm derivatives of the Gaussian resolvent moment matrices -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set Bornology
open scoped Topology ContDiff

def resolvedMomentL {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (r q : ℕ) (k : ℝ) :
    CollisionCoefficients n →ₗ[ℂ] CollisionCoefficients n where
  toFun := resolvedMomentSymbol η r q k
  map_add' a b := by
    funext i
    unfold resolvedMomentSymbol resolvedMomentIntegrand velocityMomentIntegrand
    simp only [collisionPolynomial_add, mul_add, add_mul, Pi.add_apply]
    exact integral_add (resolvedMoment_integrable hc r q k a i) (resolvedMoment_integrable hc r q k b i)
  map_smul' c a := by
    funext i
    unfold resolvedMomentSymbol
    have he : resolvedMomentIntegrand η r q k (c • a) i = fun ξ => c * resolvedMomentIntegrand η r q k a i ξ := by
      funext ξ
      unfold resolvedMomentIntegrand velocityMomentIntegrand
      rw [collisionPolynomial_smul]
      ring
    rw [he, integral_const_mul]
    rfl

def resolvedMomentCLM {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (r q : ℕ) (k : ℝ) :
    CollisionCoefficients n →L[ℂ] CollisionCoefficients n := (resolvedMomentL η hc r q k).toContinuousLinearMap

theorem resolvedMomentCLM_apply {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (r q : ℕ) (k : ℝ) (a : CollisionCoefficients n) :
    resolvedMomentCLM η hc r q k a = resolvedMomentSymbol η r q k a := rfl

theorem hasDerivAt_resolvedMomentCLM {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (r q : ℕ) (k : ℝ) :
    HasDerivAt (resolvedMomentCLM η hc r q) (resolvedMomentCLM η hc r (q + 1) k) k := by
  let e : (CollisionCoefficients n →L[ℂ] CollisionCoefficients n) ≃L[ℂ]
      (CollisionIndex n → CollisionCoefficients n) := ContinuousLinearEquiv.piRing (CollisionIndex n)
  have he : HasDerivAt (fun t => e (resolvedMomentCLM η hc r q t))
      (e (resolvedMomentCLM η hc r (q + 1) k)) k := by
    apply hasDerivAt_pi.mpr
    intro j
    apply hasDerivAt_pi.mpr
    intro i
    exact hasDerivAt_resolvedMomentSymbol hc r q k (Pi.single j 1) i
  have hh := ((e.symm.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt k he
  change HasDerivAt (fun t => e.symm (e (resolvedMomentCLM η hc r q t)))
    (e.symm (e (resolvedMomentCLM η hc r (q + 1) k))) k at hh
  simpa only [e.symm_apply_apply] using hh

theorem continuous_resolvedMomentCLM {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (r q : ℕ) :
    Continuous (resolvedMomentCLM η hc r q) :=
  continuous_iff_continuousAt.mpr fun k => (hasDerivAt_resolvedMomentCLM η hc r q k).continuousAt

theorem resolvedMomentSymbol_tendsto_zero {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (r q : ℕ) (a : CollisionCoefficients n) :
    Tendsto (fun k => resolvedMomentSymbol η r q k a) (cobounded ℝ) (𝓝 0) := by
  let : (cobounded ℝ).IsCountablyGenerated := by rw [← comap_norm_atTop]; infer_instance
  apply tendsto_pi_nhds.mpr
  intro i
  have hh : Tendsto (fun k => ∫ ξ, resolvedMomentIntegrand η r q k a i ξ ∂velocityMeasure n)
      (cobounded ℝ) (𝓝 (∫ _ : Velocity n, (0 : ℂ) ∂velocityMeasure n)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun ξ => ((q.factorial : ℝ) * collisionCoefficientBound a) *
        (naturalMaxwellian η ξ * (1 + squaredSpeed ξ) ^ (r + q + 2)))
      (Eventually.of_forall fun k => (resolvedMoment_integrable hc r q k a i).aestronglyMeasurable)
      (Eventually.of_forall fun k => Eventually.of_forall (resolvedMoment_integrand_bound η r q k a i))
      ((naturalMaxwellian_polynomial_integrable hc (r + q + 2)).const_mul _)
    filter_upwards [Measure.ae_eval_ne (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0 0] with ξ hv
    have ht := (((characteristicResolvent_mul_tendsto_zero hv).pow (q + 1)).const_mul
      ((q.factorial : ℂ) * (-Complex.I * (ξ 0 : ℂ)) ^ q)).const_mul
        (velocityMomentIntegrand η r a i ξ)
    simpa only [resolvedMomentIntegrand, resolventJet, zero_pow (Nat.succ_ne_zero q), mul_zero] using ht
  simpa only [integral_zero, resolvedMomentSymbol, Pi.zero_apply] using hh

theorem resolvedMomentCLM_tendsto_zero {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (r q : ℕ) :
    Tendsto (resolvedMomentCLM η hc r q) (cobounded ℝ) (𝓝 0) := by
  let e : (CollisionCoefficients n →L[ℂ] CollisionCoefficients n) ≃L[ℂ]
      (CollisionIndex n → CollisionCoefficients n) := ContinuousLinearEquiv.piRing (CollisionIndex n)
  have he : Tendsto (fun k => e (resolvedMomentCLM η hc r q k)) (cobounded ℝ) (𝓝 (e 0)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    exact resolvedMomentSymbol_tendsto_zero hc r q (Pi.single j 1)
  have hh := e.symm.continuous.continuousAt.tendsto.comp he
  simpa only [Function.comp_def, e.symm_apply_apply] using hh

theorem resolvedMomentCLM_uniform_bound {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (r q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, ‖resolvedMomentCLM η hc r q k‖ ≤ C :=
  exists_norm_bound_of_continuous_tendsto_cobounded (continuous_resolvedMomentCLM η hc r q)
    (resolvedMomentCLM_tendsto_zero η hc r q)

end BGK

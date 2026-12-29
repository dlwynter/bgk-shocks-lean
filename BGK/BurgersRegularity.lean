module

public import BGK.BurgersContraction
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Invertibility of the perturbed scalar linearization

The quadratic term is differentiated as a map between the actual Banach
spaces. The Neumann-series argument uses the proved Burgers inverse bound.
This does not identify the scalar derivative with the full kinetic one.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

def phaseValueL : PhaseC1 →L[ℝ] DecayingFunction := by
  let L : PhaseC1 →ₗ[ℝ] DecayingFunction :=
    { toFun := PhaseC1.value
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (E := PhaseC1) (F := DecayingFunction)
    L 1 (by intro v; change ‖v.value‖ ≤ 1 * ‖v‖; simpa only [one_mul] using v.norm_value_le)

theorem c0ProductBilinear : IsBoundedBilinearMap ℝ
    (fun p : DecayingFunction × DecayingFunction => p.1 * p.2) where
  add_left := add_mul
  add_right := mul_add
  smul_left := by
    intro a f g
    apply ZeroAtInftyContinuousMap.ext
    intro x
    change (a * f x) * g x = a * (f x * g x)
    ring
  smul_right := by
    intro a f g
    apply ZeroAtInftyContinuousMap.ext
    intro x
    change f x * (a * g x) = a * (f x * g x)
    ring
  bound := ⟨1, by norm_num, fun f g => by simpa only [one_mul] using norm_mul_le f g⟩

def burgersQuadraticDerivative (c : ℝ) (v : PhaseC1) : PhaseC1 →L[ℝ] DecayingFunction :=
  c • (c0ProductBilinear.deriv (v.value, v.value)).comp (phaseValueL.prod phaseValueL)

theorem burgersQuadraticDerivative_apply (c : ℝ) (v h : PhaseC1) (x : ℝ) :
    burgersQuadraticDerivative c v h x = 2 * c * v.value x * h.value x := by
  change c * (v.value x * h.value x + h.value x * v.value x) = _
  ring

theorem hasFDerivAt_burgersQuadratic (c : ℝ) (v : PhaseC1) :
    HasFDerivAt (burgersQuadratic c) (burgersQuadraticDerivative c v) v := by
  have h := ((c0ProductBilinear.hasFDerivAt (v.value, v.value)).comp v
    (phaseValueL.hasFDerivAt.prodMk phaseValueL.hasFDerivAt)).const_smul c
  exact h

theorem norm_burgersQuadraticDerivative_le {c : ℝ} (hc : 0 < c) (v : PhaseC1) :
    ‖burgersQuadraticDerivative c v‖ ≤ 2 * c * ‖v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  apply c0_norm_le (by positivity)
  intro x
  rw [burgersQuadraticDerivative_apply, abs_mul, abs_mul, abs_mul,
    abs_of_pos hc, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left ((c0_abs_apply_le_norm v.value x).trans v.norm_value_le)
      (by positivity))
    ((c0_abs_apply_le_norm h.value x).trans h.norm_value_le) (abs_nonneg _) (by positivity)

theorem norm_burgersInverseL_le {c : ℝ} (hc : 0 < c) :
    ‖burgersInverseL c hc‖ ≤ burgersInverseBound c :=
  ContinuousLinearMap.opNorm_le_bound _ (burgersInverseBound_pos hc).le
    (norm_burgersInverseC1_le hc)

/-- A quantitative stability theorem for the actual phase-fixed Burgers isomorphism. -/
theorem burgersLinear_perturbation_isomorphism {c : ℝ} (hc : 0 < c)
    (E : PhaseC1 →L[ℝ] DecayingFunction) (hsmall : burgersInverseBound c * ‖E‖ < 1) :
    ∃ e : PhaseC1 ≃L[ℝ] DecayingFunction,
      ∀ v, e v = burgersLinearL c v + E v := by
  let A : PhaseC1 →L[ℝ] PhaseC1 := -(burgersInverseL c hc).comp E
  have hA : ‖A‖ < 1 := by
    change ‖-(burgersInverseL c hc).comp E‖ < 1
    rw [norm_neg]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_burgersInverseL_le hc) (norm_nonneg E))).trans_lt hsmall
  obtain ⟨u, hu⟩ := IsUnit.one_sub_of_norm_lt_one hA
  refine ⟨(ContinuousLinearEquiv.unitsEquiv ℝ PhaseC1 u).trans (burgersEquiv c hc), ?_⟩
  intro v
  change burgersLinearL c ((u : PhaseC1 →L[ℝ] PhaseC1) v) = _
  rw [hu]
  change burgersLinearL c (v - (-(burgersInverseL c hc (E v)))) = _
  rw [sub_neg_eq_add, map_add, burgersLinear_inverse hc]

def burgersReducedMap (c : ℝ) (R : PhaseC1 → DecayingFunction) (v : PhaseC1) :
    DecayingFunction := burgersLinearL c v - burgersQuadratic c v + R v

theorem hasFDerivAt_burgersReducedMap {c : ℝ} {R : PhaseC1 → DecayingFunction}
    {v : PhaseC1} {DR : PhaseC1 →L[ℝ] DecayingFunction} (hR : HasFDerivAt R DR v) :
    HasFDerivAt (burgersReducedMap c R)
      (burgersLinearL c - burgersQuadraticDerivative c v + DR) v :=
  ((burgersLinearL c).hasFDerivAt.sub (hasFDerivAt_burgersQuadratic c v)).add hR

/-- The reduced derivative is invertible whenever the same quantitative
smallness condition used in the contraction controls the remainder derivative. -/
theorem burgersReduced_derivative_isomorphism {c r η : ℝ} (hc : 0 < c)
    {R : PhaseC1 → DecayingFunction} {v : PhaseC1}
    {DR : PhaseC1 →L[ℝ] DecayingFunction} (hR : HasFDerivAt R DR v)
    (hv : ‖v‖ ≤ r) (hDR : ‖DR‖ ≤ η)
    (hsmall : burgersInverseBound c * (2 * c * r + η) < 1) :
    ∃ e : PhaseC1 ≃L[ℝ] DecayingFunction,
      HasFDerivAt (burgersReducedMap c R) e.toContinuousLinearMap v := by
  let E : PhaseC1 →L[ℝ] DecayingFunction := DR - burgersQuadraticDerivative c v
  have hE : ‖E‖ ≤ 2 * c * r + η := by
    have h := norm_sub_le DR (burgersQuadraticDerivative c v)
    have hD := (norm_burgersQuadraticDerivative_le hc v).trans
      (mul_le_mul_of_nonneg_left hv (show 0 ≤ 2 * c by positivity))
    change ‖DR - burgersQuadraticDerivative c v‖ ≤ _
    linarith
  obtain ⟨e, he⟩ := burgersLinear_perturbation_isomorphism hc E
    ((mul_le_mul_of_nonneg_left hE (burgersInverseBound_pos hc).le).trans_lt hsmall)
  refine ⟨e, ?_⟩
  have heq : e.toContinuousLinearMap = burgersLinearL c - burgersQuadraticDerivative c v + DR := by
    apply ContinuousLinearMap.ext
    intro w
    change e w = _
    rw [he]
    change burgersLinearL c w + (DR w - burgersQuadraticDerivative c v w) =
      burgersLinearL c w - burgersQuadraticDerivative c v w + DR w
    abel
  rw [heq]
  exact hasFDerivAt_burgersReducedMap hR

theorem burgers_remainder_lipschitz {r η : ℝ} {R : PhaseC1 → DecayingFunction}
    (DR : PhaseC1 → PhaseC1 →L[ℝ] DecayingFunction)
    (hderiv : ∀ v, ‖v‖ ≤ r → HasFDerivAt R (DR v) v)
    (hbound : ∀ v, ‖v‖ ≤ r → ‖DR v‖ ≤ η)
    {v w : PhaseC1} (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ r) :
    ‖R v - R w‖ ≤ η * ‖v - w‖ := by
  apply Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := DR) (s := Metric.closedBall (0 : PhaseC1) r)
    (fun z hz => (hderiv z (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz)).hasFDerivWithinAt)
    (fun z hz => hbound z (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz))
    (convex_closedBall 0 r)
  · simpa only [Metric.mem_closedBall, dist_zero_right] using hw
  · simpa only [Metric.mem_closedBall, dist_zero_right] using hv

/-- Scalar existence and a regular phase-fixed zero from remainder value and
Fréchet-derivative bounds. The Lipschitz condition is derived, not an additional
assumption. This is the scalar analytic core of the manuscript's weak construction. -/
theorem exists_regular_burgers_shock {c r ε η : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (R : PhaseC1 → DecayingFunction) (DR : PhaseC1 → PhaseC1 →L[ℝ] DecayingFunction)
    (hsize : ∀ v, ‖v‖ ≤ r → ‖R v‖ ≤ ε)
    (hderiv : ∀ v, ‖v‖ ≤ r → HasFDerivAt R (DR v) v)
    (hbound : ∀ v, ‖v‖ ≤ r → ‖DR v‖ ≤ η)
    (hball : burgersInverseBound c * (c * r ^ 2 + ε) ≤ r)
    (hcontract : burgersInverseBound c * (2 * c * r + η) ≤ 1 / 2) :
    ∃ v : PhaseC1, ‖v‖ ≤ r ∧ burgersReducedMap c R v = 0 ∧
      (∀ x, HasDerivAt (correctedBurgersProfile c v)
        (-c * (1 - correctedBurgersProfile c v x ^ 2) - R v x) x) ∧
      ∃ e : PhaseC1 ≃L[ℝ] DecayingFunction,
        HasFDerivAt (burgersReducedMap c R) e.toContinuousLinearMap v := by
  obtain ⟨v, hv, he⟩ := exists_burgers_correction hc hr R hsize
    (fun v w hv hw => burgers_remainder_lipschitz DR hderiv hbound hv hw) hball hcontract
  refine ⟨v, hv, ?_, correctedBurgersProfile_equation he, ?_⟩
  · unfold burgersReducedMap
    rw [he]
    abel
  · exact burgersReduced_derivative_isomorphism hc (hderiv v hv) hv (hbound v hv)
      (hcontract.trans_lt (by norm_num))

end BGK

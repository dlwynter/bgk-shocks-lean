module

public import BGK.SonicSymbol
public import Mathlib.Analysis.Normed.Ring.Units

/-! # Operator-norm continuity and uniform bounds for the regularized symbol

These are uniform frequency bounds at each fixed physical state. They do
not identify the inverse as an integrable convolution kernel.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set Bornology
open scoped Topology

def sonicSymbolCLM {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (k : ℝ) :
    CollisionCoefficients n →L[ℂ] CollisionCoefficients n := sonicSymbolEquiv η hc k

def sonicSymbolInverseCLM {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (k : ℝ) :
    CollisionCoefficients n →L[ℂ] CollisionCoefficients n := Ring.inverse (sonicSymbolCLM η hc k)

theorem sonicSymbolInverseCLM_eq {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (k : ℝ) :
    sonicSymbolInverseCLM η hc k = (sonicSymbolEquiv η hc k).symm :=
  Ring.inverse_unit (sonicSymbolEquiv η hc k).toUnit

theorem sonicSymbolInverse_left {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (k : ℝ) (a : CollisionCoefficients n) :
    sonicSymbolInverseCLM η hc k (sonicSymbolCLM η hc k a) = a := by
  rw [sonicSymbolInverseCLM_eq]
  exact (sonicSymbolEquiv η hc k).symm_apply_apply a

theorem sonicSymbolInverse_right {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (k : ℝ) (a : CollisionCoefficients n) :
    sonicSymbolCLM η hc k (sonicSymbolInverseCLM η hc k a) = a := by
  rw [sonicSymbolInverseCLM_eq]
  exact (sonicSymbolEquiv η hc k).apply_symm_apply a

theorem continuous_sonicSymbolCLM {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :
    Continuous (sonicSymbolCLM η hc) :=
  continuous_clm_apply.mpr (continuous_sonicSymbol η hc)

theorem continuous_sonicSymbolInverseCLM {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :
    Continuous (sonicSymbolInverseCLM η hc) := by
  apply continuous_iff_continuousAt.mpr
  intro k
  have hi : ContinuousAt (Ring.inverse : (CollisionCoefficients n →L[ℂ] CollisionCoefficients n) → _)
      (sonicSymbolCLM η hc k) := NormedRing.inverse_continuousAt (sonicSymbolEquiv η hc k).toUnit
  exact hi.comp (continuous_sonicSymbolCLM η hc).continuousAt

/-- Convergence at infinity holds in operator norm, not only on each
individual amplitude. Finite dimensionality supplies this upgrade. -/
theorem sonicSymbolCLM_tendsto_infinity {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :
    Tendsto (sonicSymbolCLM η hc) (cobounded ℝ)
      (𝓝 (sonicInfinityEquiv η hc : CollisionCoefficients n →L[ℂ] CollisionCoefficients n)) := by
  let e : (CollisionCoefficients n →L[ℂ] CollisionCoefficients n) ≃L[ℂ]
      (CollisionIndex n → CollisionCoefficients n) := ContinuousLinearEquiv.piRing (CollisionIndex n)
  have he : Tendsto (fun k => e (sonicSymbolCLM η hc k)) (cobounded ℝ)
      (𝓝 (e (sonicInfinityEquiv η hc))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact sonicSymbol_tendsto_infinity η hc (Pi.single i 1)
  have hh := e.symm.continuous.continuousAt.tendsto.comp he
  simpa only [Function.comp_def, e.symm_apply_apply] using hh

theorem sonicSymbolInverseCLM_tendsto_infinity {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :
    Tendsto (sonicSymbolInverseCLM η hc) (cobounded ℝ)
      (𝓝 ((sonicInfinityEquiv η hc).symm : CollisionCoefficients n →L[ℂ] CollisionCoefficients n)) := by
  have hh := (NormedRing.inverse_continuousAt (sonicInfinityEquiv η hc).toUnit).tendsto.comp
    (sonicSymbolCLM_tendsto_infinity η hc)
  have hi : Ring.inverse (sonicInfinityEquiv η hc : CollisionCoefficients n →L[ℂ] CollisionCoefficients n) =
      ((sonicInfinityEquiv η hc).symm : CollisionCoefficients n →L[ℂ] CollisionCoefficients n) :=
    Ring.inverse_unit (sonicInfinityEquiv η hc).toUnit
  change Tendsto (sonicSymbolInverseCLM η hc) (cobounded ℝ)
    (𝓝 (Ring.inverse (sonicInfinityEquiv η hc : CollisionCoefficients n →L[ℂ] CollisionCoefficients n))) at hh
  rwa [hi] at hh

theorem exists_norm_bound_of_continuous_tendsto_cobounded {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : Continuous f) {b : E} (hb : Tendsto f (cobounded ℝ) (𝓝 b)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, ‖f k‖ ≤ C := by
  have htail : ∀ᶠ k in cobounded ℝ, ‖f k‖ < ‖b‖ + 1 :=
    hb.norm.eventually_lt_const (by linarith)
  obtain ⟨R, _, hR⟩ := hasBasis_cobounded_norm.mem_iff.mp htail
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ) R).bddAbove_image hf.norm.continuousOn
  refine ⟨max C (‖b‖ + 1), lt_of_lt_of_le (by positivity) (le_max_right _ _), ?_⟩
  intro k
  by_cases hk : R ≤ ‖k‖
  · exact (hR hk).le.trans (le_max_right _ _)
  · have hkin : k ∈ Metric.closedBall (0 : ℝ) R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using (not_le.mp hk).le
    exact (hC (mem_image_of_mem _ hkin)).trans (le_max_left _ _)

theorem sonicSymbol_uniform_bound {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, ‖sonicSymbolCLM η hc k‖ ≤ C :=
  exists_norm_bound_of_continuous_tendsto_cobounded (continuous_sonicSymbolCLM η hc)
    (sonicSymbolCLM_tendsto_infinity η hc)

theorem sonicSymbolInverse_uniform_bound {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, ‖sonicSymbolInverseCLM η hc k‖ ≤ C :=
  exists_norm_bound_of_continuous_tendsto_cobounded (continuous_sonicSymbolInverseCLM η hc)
    (sonicSymbolInverseCLM_tendsto_infinity η hc)

/-- A uniform lower bound for the regularized symbol on every amplitude
and every real frequency, with a finite constant depending on the state. -/
theorem sonicSymbol_coercive_bound {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :
    ∃ C : ℝ, 0 < C ∧ ∀ k a, ‖a‖ ≤ C * ‖sonicSymbolCLM η hc k a‖ := by
  obtain ⟨C, hC, hbound⟩ := sonicSymbolInverse_uniform_bound η hc
  refine ⟨C, hC, fun k a => ?_⟩
  calc
    ‖a‖ = ‖sonicSymbolInverseCLM η hc k (sonicSymbolCLM η hc k a)‖ := by rw [sonicSymbolInverse_left]
    _ ≤ ‖sonicSymbolInverseCLM η hc k‖ * ‖sonicSymbolCLM η hc k a‖ :=
      (sonicSymbolInverseCLM η hc k).le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_right (hbound k) (norm_nonneg _)

end BGK

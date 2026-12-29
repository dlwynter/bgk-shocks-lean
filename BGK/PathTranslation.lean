module

public import BGK.FluxPathCoordinates
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Translation of bounded continuous paths and differentiation of smooth orbits -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set Metric Asymptotics
open scoped Topology BoundedContinuousFunction

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

def pathTranslateL (s : ℝ) : (ℝ →ᵇ E) →L[ℝ] (ℝ →ᵇ E) :=
  BoundedContinuousFunction.compContinuousCLM E ℝ ⟨fun x => x + s, continuous_id.add_const s⟩

@[simp] theorem pathTranslateL_apply (s : ℝ) (f : ℝ →ᵇ E) (x : ℝ) :
    pathTranslateL E s f x = f (x + s) := rfl

@[simp] theorem pathTranslateL_zero (f : ℝ →ᵇ E) : pathTranslateL E 0 f = f := by
  ext x
  simp

@[simp] theorem pathTranslateL_add (s t : ℝ) (f : ℝ →ᵇ E) :
    pathTranslateL E s (pathTranslateL E t f) = pathTranslateL E (s + t) f := by
  ext x
  simp [add_assoc]

theorem norm_pathTranslateL_le (s : ℝ) (f : ℝ →ᵇ E) : ‖pathTranslateL E s f‖ ≤ ‖f‖ :=
  f.norm_compContinuous_le _

@[simp] theorem norm_pathTranslateL (s : ℝ) (f : ℝ →ᵇ E) : ‖pathTranslateL E s f‖ = ‖f‖ := by
  apply le_antisymm (norm_pathTranslateL_le E s f)
  have hh := norm_pathTranslateL_le E (-s) (pathTranslateL E s f)
  simpa using hh

@[simp] theorem pathTranslateL_const (s : ℝ) (v : E) :
    pathTranslateL E s (BoundedContinuousFunction.const ℝ v) = BoundedContinuousFunction.const ℝ v := by
  ext x
  rfl

/-- Uniform continuity of the bounded spatial derivative makes translation
differentiable in the supremum norm. No such assertion is made for arbitrary
bounded continuous paths. -/
theorem hasDerivAt_pathTranslateL_zero (f f' : ℝ →ᵇ E)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hu : UniformContinuous f') :
    HasDerivAt (fun s => pathTranslateL E s f) f' 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  filter_upwards [ball_mem_nhds (0 : ℝ) hδ] with h hh
  have hh' : ‖h‖ < δ := by simpa only [mem_ball, dist_zero_right] using hh
  simp only [zero_add, pathTranslateL_zero]
  apply (BoundedContinuousFunction.norm_le (by positivity : 0 ≤ ε * ‖h‖)).mpr
  intro x
  let φ : ℝ →L[ℝ] E := (1 : ℝ →L[ℝ] ℝ).smulRight (f' x)
  have hbound (y : ℝ) (hy : y ∈ ball x δ) :
      ‖(1 : ℝ →L[ℝ] ℝ).smulRight (f' y) - φ‖ ≤ ε := by
    have hv : ‖f' y - f' x‖ ≤ ε := by
      rw [← dist_eq_norm]
      exact (hδf (by simpa only [mem_ball] using hy)).le
    have he : (1 : ℝ →L[ℝ] ℝ).smulRight (f' y) - φ =
        (1 : ℝ →L[ℝ] ℝ).smulRight (f' y - f' x) := by
      ext z
      simp [φ, smul_sub]
    rw [he]
    simpa only [ContinuousLinearMap.norm_smulRight_apply, norm_one, one_mul] using hv
  have ht := (convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun y _ => (hd y).hasFDerivAt.hasFDerivWithinAt) hbound (mem_ball_self hδ)
    (show x + h ∈ ball x δ by simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left] using hh')
  simpa only [φ, pathTranslateL_apply, sub_apply, smul_apply,
    add_sub_cancel_left, ContinuousLinearMap.smulRight_apply, one_apply_eq_self] using ht

end BGK

module

public import BGK.PathTranslation
public import BGK.PathZeroEnds

/-! # Slow spatial dilation as an operator on bounded continuous paths -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology BoundedContinuousFunction

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

def pathScaleL (a : ℝ) : (ℝ →ᵇ E) →L[ℝ] (ℝ →ᵇ E) :=
  BoundedContinuousFunction.compContinuousCLM E ℝ ⟨fun x : ℝ => a * x, continuous_const.mul continuous_id⟩

@[simp] theorem pathScaleL_apply (a : ℝ) (f : ℝ →ᵇ E) (x : ℝ) : pathScaleL E a f x = f (a * x) := rfl

@[simp] theorem pathScaleL_one (f : ℝ →ᵇ E) : pathScaleL E 1 f = f := by
  ext x
  simp only [pathScaleL_apply, one_mul]

theorem pathScaleL_mul (a b : ℝ) (f : ℝ →ᵇ E) :
    pathScaleL E a (pathScaleL E b f) = pathScaleL E (a * b) f := by
  ext x
  simp only [pathScaleL_apply]
  congr 1
  ring

theorem norm_pathScaleL_le (a : ℝ) (f : ℝ →ᵇ E) : ‖pathScaleL E a f‖ ≤ ‖f‖ :=
  f.norm_compContinuous_le _

theorem pathScaleL_norm_le (a : ℝ) : ‖pathScaleL E a‖ ≤ 1 :=
  BoundedContinuousFunction.norm_compContinuousCLM_le_one _

@[simp] theorem norm_pathScaleL {a : ℝ} (ha : a ≠ 0) (f : ℝ →ᵇ E) : ‖pathScaleL E a f‖ = ‖f‖ := by
  apply le_antisymm (norm_pathScaleL_le E a f)
  have hh := norm_pathScaleL_le E a⁻¹ (pathScaleL E a f)
  simpa only [pathScaleL_mul, inv_mul_cancel₀ ha, pathScaleL_one] using hh

theorem hasDerivAt_pathScaleL {a : ℝ} {f f' : ℝ →ᵇ E}
    (hd : ∀ x, HasDerivAt f (f' x) x) (x : ℝ) :
    HasDerivAt (pathScaleL E a f) ((a • pathScaleL E a f') x) x := by
  change HasDerivAt (fun y => f (a * y)) (a • f' (a * x)) x
  simpa only [Function.comp_def, mul_one] using
    (hd (a * x)).scomp x ((hasDerivAt_id x).const_mul a)

theorem uniformContinuous_pathScaleL {a : ℝ} {f : ℝ →ᵇ E} (hf : UniformContinuous f) :
    UniformContinuous (pathScaleL E a f) :=
  hf.comp (uniformContinuous_id.const_mul' a)

theorem hasDerivAt_amplitude_pathScale {a : ℝ} {f f' : ℝ →ᵇ E}
    (hd : ∀ x, HasDerivAt f (f' x) x) (x : ℝ) :
    HasDerivAt (a • pathScaleL E a f) ((a ^ 2 • pathScaleL E a f') x) x := by
  change HasDerivAt (fun y => a • pathScaleL E a f y) (a ^ 2 • pathScaleL E a f' x) x
  simpa only [Pi.smul_def, smul_apply, smul_smul, ← pow_two] using (hasDerivAt_pathScaleL E (a := a) hd x).const_smul a

theorem uniformContinuous_smul_pathScaleL {a c : ℝ} {f : ℝ →ᵇ E} (hf : UniformContinuous f) :
    UniformContinuous (c • pathScaleL E a f) := by
  exact (uniformContinuous_pathScaleL E hf).const_smul c

end BGK

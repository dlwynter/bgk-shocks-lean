module

public import BGK.FluxPathCoordinates
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Smooth pointwise logarithm of uniformly positive bounded paths

Banach-algebra exponentiation agrees with pointwise real exponentiation.
Its derivative at a logarithm is multiplication by a positive invertible
path. The inverse-function theorem and injectivity of the real exponential
therefore establish smoothness of the actual pointwise logarithm.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction

def pathEvalRingHom (x : ℝ) : ScalarPath →+* ℝ where
  toFun f := f x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem pathExp_apply (f : ScalarPath) (x : ℝ) : NormedSpace.exp f x = Real.exp (f x) := by
  have hh := NormedSpace.map_exp (pathEvalRingHom x) (BoundedContinuousFunction.evalCLM ℝ x).continuous f
  simpa only [pathEvalRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    ← Real.exp_eq_exp_ℝ] using hh

theorem pathExp_injective : Function.Injective (NormedSpace.exp : ScalarPath → ScalarPath) := by
  intro f g hfg
  ext x
  exact Real.exp_injective (by simpa only [pathExp_apply] using congrArg (fun h : ScalarPath => h x) hfg)

theorem exists_pointwise_log {f : ScalarPath} (hf : f ∈ PositiveScalarPaths) :
    ∃ g : ScalarPath, ∀ x, g x = Real.log (f x) := by
  obtain ⟨c, hc, hf⟩ := hf
  let K : Set ℝ := Metric.closedBall 0 ‖f‖ ∩ Ici c
  have hK : IsCompact K := (isCompact_closedBall (0 : ℝ) ‖f‖).inter_right isClosed_Ici
  have hmem (x : ℝ) : f x ∈ K :=
    ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using f.norm_coe_le_norm x, hf x⟩
  have hcont : ContinuousOn Real.log K := fun y hy =>
    (Real.continuousAt_log (hc.trans_le hy.2).ne').continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun x => Real.log (f x))
    (f.continuous.log (fun x => (hc.trans_le (hf x)).ne')) C (fun x => hC _ (hmem x)), fun _ => rfl⟩

open scoped Classical in
def pathLog (f : ScalarPath) : ScalarPath :=
  if hf : f ∈ PositiveScalarPaths then (exists_pointwise_log hf).choose else 0

theorem pathLog_apply {f : ScalarPath} (hf : f ∈ PositiveScalarPaths) (x : ℝ) :
    pathLog f x = Real.log (f x) := by
  rw [pathLog, dite_eq_left hf]
  exact (exists_pointwise_log hf).choose_spec x

theorem pathExp_pathLog {f : ScalarPath} (hf : f ∈ PositiveScalarPaths) :
    NormedSpace.exp (pathLog f) = f := by
  ext x
  rw [pathExp_apply, pathLog_apply hf, Real.exp_log (positiveScalarPath_pos hf x)]

theorem contDiffAt_pathLog {f : ScalarPath} (hf : f ∈ PositiveScalarPaths) :
    ContDiffAt ℝ ∞ pathLog f := by
  obtain ⟨c, hc, hfloor⟩ := hf
  have hf : f ∈ PositiveScalarPaths := ⟨c, hc, hfloor⟩
  let e : ScalarPath ≃L[ℝ] ScalarPath := ContinuousLinearEquiv.smulLeft (positivePathUnit f hc hfloor)
  have hExp : ContDiffAt ℝ ∞ (NormedSpace.exp : ScalarPath → ScalarPath) (pathLog f) :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) (pathLog f)).contDiffAt
  have hDer : HasFDerivAt (NormedSpace.exp : ScalarPath → ScalarPath) (e : ScalarPath →L[ℝ] ScalarPath) (pathLog f) := by
    convert (hasFDerivAt_exp (𝕂 := ℝ) (x := pathLog f)) using 1
    ext h x
    change f x * h x = NormedSpace.exp (pathLog f) x * h x
    rw [pathExp_pathLog hf]
  let g := hExp.localInverse hDer (by simp)
  have hg : ContDiffAt ℝ ∞ g f := by
    simpa only [g, pathExp_pathLog hf] using hExp.to_localInverse hDer (by simp)
  have hinv : ∀ᶠ y in 𝓝 f, NormedSpace.exp (g y) = y := by
    simpa only [g, ContDiffAt.localInverse, pathExp_pathLog hf] using
      (hExp.hasStrictFDerivAt' hDer (by simp)).eventually_right_inverse
  apply hg.congr_of_eventuallyEq
  filter_upwards [hinv, isOpen_positiveScalarPaths.mem_nhds hf] with y hy hypos
  apply pathExp_injective
  rw [pathExp_pathLog hypos, hy]

theorem contDiffOn_pathLog : ContDiffOn ℝ ∞ pathLog PositiveScalarPaths :=
  fun _ hf => (contDiffAt_pathLog hf).contDiffWithinAt

theorem hasFDerivAt_pathLog {f : ScalarPath} (hf : f ∈ PositiveScalarPaths) :
    HasFDerivAt pathLog (Ring.inverse f • (1 : ScalarPath →L[ℝ] ScalarPath)) f := by
  obtain ⟨c, hc, hfloor⟩ := hf
  have hf : f ∈ PositiveScalarPaths := ⟨c, hc, hfloor⟩
  let e : ScalarPath ≃L[ℝ] ScalarPath := ContinuousLinearEquiv.smulLeft (positivePathUnit f hc hfloor)
  have hDer : HasFDerivAt (NormedSpace.exp : ScalarPath → ScalarPath) (e : ScalarPath →L[ℝ] ScalarPath) (pathLog f) := by
    convert (hasFDerivAt_exp (𝕂 := ℝ) (x := pathLog f)) using 1
    ext h x
    change f x * h x = NormedSpace.exp (pathLog f) x * h x
    rw [pathExp_pathLog hf]
  have hpos : ∀ᶠ y in 𝓝 f, y ∈ PositiveScalarPaths := isOpen_positiveScalarPaths.mem_nhds hf
  have hh := HasFDerivAt.of_local_left_inverse (contDiffAt_pathLog hf).continuousAt hDer
    (hpos.mono (fun y hy => pathExp_pathLog hy))
  convert hh using 1
  ext h x
  change Ring.inverse f x * h x = (f x)⁻¹ * h x
  rw [pathInverse_apply hf]

theorem pathLog_derivative_norm_le {f : ScalarPath} {c : ℝ} (hc : 0 < c)
    (hf : ∀ x, c ≤ f x) : ‖fderiv ℝ pathLog f‖ ≤ c⁻¹ := by
  rw [(hasFDerivAt_pathLog ⟨c, hc, hf⟩).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le)
  intro h
  change ‖Ring.inverse f * h‖ ≤ c⁻¹ * ‖h‖
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (pathInverse_norm_le hc hf) (norm_nonneg h))

end BGK

module

public import BGK.CaptureRoughSlave
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Spatial regularity through translation in the bounded path space -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology ContDiff BoundedContinuousFunction

theorem uniformContinuous_of_bounded_path_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f f' : ℝ →ᵇ E) (hd : ∀ x, HasDerivAt f (f' x) x) : UniformContinuous f := by
  apply (lipschitzWith_of_nnnorm_deriv_le (C := ‖f'‖₊) (fun x => (hd x).differentiableAt) ?_).uniformContinuous
  intro x
  rw [(hd x).deriv]
  exact_mod_cast f'.norm_coe_le_norm x

/-- Different finite limits at the two ends also imply uniform continuity.
A fixed smooth connecting path reduces the claim to the existing C0 result. -/
theorem uniformContinuous_of_path_two_limits (f : ScalarPath) {a b : ℝ}
    (hl : Tendsto f atBot (𝓝 a)) (hr : Tendsto f atTop (𝓝 b)) : UniformContinuous f := by
  let v : ScalarPath := BoundedContinuousFunction.const ℝ ((a + b) / 2) + ((a - b) / 2) • burgersPath 1
  let v' : ScalarPath := ((a - b) / 2) • burgersSlopePath 1
  have hd (x : ℝ) : HasDerivAt v (v' x) x := by
    simpa only [v, v', FunLike.coe_add, FunLike.coe_smul, Pi.add_def, Pi.smul_def, smul_eq_mul,
      BoundedContinuousFunction.const_apply, zero_add] using
      (hasDerivAt_const x ((a + b) / 2)).add ((burgersPath_hasDerivAt 1 x).const_mul ((a - b) / 2))
  have hv := uniformContinuous_of_bounded_path_derivative v v' hd
  have hvl : Tendsto v atBot (𝓝 a) := by
    have hh := (tendsto_const_nhds (x := (a + b) / 2)).add ((burgersProfile_tendsto_atBot (by norm_num : (0 : ℝ) < 1)).const_mul ((a - b) / 2))
    convert hh using 1
    · funext x; rfl
    · congr 1 <;> ring
  have hvr : Tendsto v atTop (𝓝 b) := by
    have hh := (tendsto_const_nhds (x := (a + b) / 2)).add ((burgersProfile_tendsto_atTop (by norm_num : (0 : ℝ) < 1)).const_mul ((a - b) / 2))
    convert hh using 1
    · funext x; rfl
    · congr 1 <;> ring
  have hz : PathZeroEnds (f - v) := by
    constructor
    · simpa only [FunLike.coe_sub, Pi.sub_def, sub_self] using hl.sub hvl
    · simpa only [FunLike.coe_sub, Pi.sub_def, sub_self] using hr.sub hvr
  simpa only [FunLike.coe_sub, Pi.sub_def, sub_add_cancel] using hz.uniformContinuous.add hv

theorem continuousAt_pathTranslateL_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ →ᵇ E) (hu : UniformContinuous f) :
    ContinuousAt (fun s => pathTranslateL E s f) 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hf⟩ := Metric.uniformContinuous_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have hb : ‖pathTranslateL E s f - f‖ ≤ ε / 2 := by
    apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
    intro x
    have hh := hf (show dist (x + s) x < δ by simpa only [Real.dist_eq, add_sub_cancel_left, sub_zero] using hs)
    simpa only [dist_eq_norm, pathTranslateL_apply, sub_apply] using hh.le
  rw [pathTranslateL_zero, dist_eq_norm]
  linarith

/-- A continuous curve is differentiable if its image under a smooth local
change with derivative close to the identity is differentiable. Invertibility
is proved by the Banach-algebra Neumann theorem. -/
theorem differentiableAt_of_near_identity_image
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} {u : ℝ → E} {t : ℝ}
    (hf : ContDiffAt ℝ ∞ f (u t))
    (hsmall : ‖fderiv ℝ f (u t) - 1‖ < 1)
    (hu : ContinuousAt u t) (him : DifferentiableAt ℝ (f ∘ u) t) : DifferentiableAt ℝ u t := by
  have hi : IsUnit (fderiv ℝ f (u t)) := by
    have hh := isUnit_one_sub_of_norm_lt_one
      (show ‖1 - fderiv ℝ f (u t)‖ < 1 by rw [norm_sub_rev]; exact hsmall)
    simpa only [sub_sub_cancel] using hh
  obtain ⟨U, hU⟩ := hi
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.ofUnit U
  have hd : HasFDerivAt f (e : E →L[ℝ] E) (u t) := by
    have he : (e : E →L[ℝ] E) = fderiv ℝ f (u t) := hU
    rw [he]
    exact (hf.differentiableAt (by simp)).hasFDerivAt
  have hs := hf.hasStrictFDerivAt' hd (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hcomp := hs.to_localInverse.hasFDerivAt.differentiableAt.comp t him
  have heq : (hs.localInverse f e (u t) ∘ (f ∘ u)) =ᶠ[𝓝 t] u := by
    exact hu.tendsto hs.eventually_left_inverse
  exact hcomp.congr_of_eventuallyEq heq.symm

theorem hasDerivAt_transportPath_minus_one (f : ScalarPath) (x : ℝ) :
    HasDerivAt (transportPathL (-1) f) ((transportPathL (-1) f - f) x) x := by
  change HasDerivAt (transportAverage (-1) f) (transportAverage (-1) f x - f x) x
  simpa only [div_neg, div_one, neg_sub] using
    hasDerivAt_transportAverage (v := -1) (by norm_num) f.continuous (fun y => f.norm_coe_le_norm y) x

theorem hasDerivAt_resolvent_translation_orbit (f : ScalarPath) (hu : UniformContinuous f) :
    HasDerivAt (fun s => pathTranslateL ℝ s (transportPathL (-1) f))
      (transportPathL (-1) f - f) 0 := by
  have hR := uniformContinuous_of_bounded_path_derivative (transportPathL (-1) f)
    (transportPathL (-1) f - f) (hasDerivAt_transportPath_minus_one f)
  exact hasDerivAt_pathTranslateL_zero ℝ _ _ (hasDerivAt_transportPath_minus_one f) (hR.sub hu)

/-- A derivative in the translation norm is a uniform limit of uniformly
continuous difference quotients. -/
theorem uniformContinuous_of_translation_orbit_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f f' : ℝ →ᵇ E) (hu : UniformContinuous f)
    (hd : HasDerivAt (fun s => pathTranslateL E s f) f' 0) : UniformContinuous f' := by
  apply (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hd.tendsto_slope).uniformContinuous
  apply Filter.Eventually.frequently
  filter_upwards [] with s
  simpa only [slope_def_module, sub_zero, pathTranslateL_zero, FunLike.coe_smul,
    FunLike.coe_sub, Pi.smul_def, Pi.sub_def, pathTranslateL_apply, Function.comp_def, id_eq] using
    ((hu.comp (uniformContinuous_id.add_const s)).sub hu).const_smul s⁻¹

def FluxUniformContinuous (W : FluxPath) : Prop :=
  UniformContinuous W.1 ∧ UniformContinuous W.2.1 ∧ UniformContinuous W.2.2

theorem FluxUniformContinuous.sub {W V : FluxPath}
    (hW : FluxUniformContinuous W) (hV : FluxUniformContinuous V) :
    FluxUniformContinuous (W - V) :=
  ⟨hW.1.sub hV.1, hW.2.1.sub hV.2.1, hW.2.2.sub hV.2.2⟩

theorem fluxUniformContinuous_sonicFluxPath (n : ℕ) (m : ℝ) :
    FluxUniformContinuous (sonicFluxPath n m) :=
  ⟨uniformContinuous_const, uniformContinuous_const, uniformContinuous_const⟩

theorem FluxUniformContinuous.continuousAt_orbit {W : FluxPath}
    (hW : FluxUniformContinuous W) : ContinuousAt (fun s => fluxTranslateL s W) 0 :=
  (continuousAt_pathTranslateL_zero W.1 hW.1).prodMk
    ((continuousAt_pathTranslateL_zero W.2.1 hW.2.1).prodMk
      (continuousAt_pathTranslateL_zero W.2.2 hW.2.2))

theorem hasDerivAt_flux_of_orbit {W W' : FluxPath}
    (h : HasDerivAt (fun s => fluxTranslateL s W) W' 0) (x : ℝ) :
    HasDerivAt (fun y => fluxEvaluationL y W) (fluxEvaluationL x W') x := by
  have he := (fluxEvaluationL x).hasFDerivAt.comp_hasDerivAt 0 h
  have he' : HasDerivAt (fun s => fluxEvaluationL (x + s) W)
      (fluxEvaluationL x W') (x - x) := by
    simpa only [sub_self, Function.comp_def, fluxEvaluationL_apply,
      fluxTranslateL_apply, noncenterTranslateL_apply, pathTranslateL_apply] using he
  have ht := he'.scomp (h := fun y : ℝ => y - x) x ((hasDerivAt_id x).sub_const x)
  simpa only [Function.comp_def, id_eq, ← add_sub_assoc, add_sub_cancel_left, one_smul] using ht

theorem FluxUniformContinuous.of_orbit_derivative {W W' : FluxPath}
    (hW : FluxUniformContinuous W) (hd : HasDerivAt (fun s => fluxTranslateL s W) W' 0) :
    FluxUniformContinuous W' := by
  exact ⟨uniformContinuous_of_translation_orbit_derivative W.1 W'.1 hW.1 hd.fst,
    uniformContinuous_of_translation_orbit_derivative W.2.1 W'.2.1 hW.2.1 hd.snd.fst,
    uniformContinuous_of_translation_orbit_derivative W.2.2 W'.2.2 hW.2.2 hd.snd.snd⟩

end BGK

module

public import BGK.ConvolutionPathOperator
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! # Spatial derivatives and endpoint limits of convolution path operators -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A bounded continuous spatial derivative passes through an integrable operator
kernel. -/
theorem hasDerivAt_operatorKernelPathL {K : ℝ → E →L[ℂ] E} (hK : Integrable K)
    (f f' : ℝ →ᵇ E) (hd : ∀ x, HasDerivAt f (f' x) x) (x : ℝ) :
    HasDerivAt (operatorKernelPathL hK f) (operatorKernelPathL hK f' x) x := by
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := univ) (μ := volume)
    (F := fun y t => K t (f (y - t)))
    (F' := fun y t => K t (f' (y - t)))
    (bound := fun t => ‖K t‖ * ‖f'‖) univ_mem
    (Eventually.of_forall fun y => (operatorKernel_path_integrable hK f y).aestronglyMeasurable)
    (operatorKernel_path_integrable hK f x)
    (operatorKernel_path_integrable hK f' x).aestronglyMeasurable
    (Eventually.of_forall fun t y _ =>
      (K t).le_opNorm_of_le (f'.norm_coe_le_norm (y - t)))
    (hK.norm.mul_const ‖f'‖) ?_).2
  exact Eventually.of_forall fun t y _ => by
    simpa only [one_smul, Function.comp_def, id_eq, ContinuousLinearMap.coe_restrictScalars'] using
      ((K t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt y
        ((hd (y - t)).scomp y ((hasDerivAt_id y).sub_const t))

/-- The unitized convolution operator commutes with the actual spatial derivative. -/
theorem hasDerivAt_unitizedKernelPathL (A : E →L[ℂ] E)
    {K : ℝ → E →L[ℂ] E} (hK : Integrable K)
    (f f' : ℝ →ᵇ E) (hd : ∀ x, HasDerivAt f (f' x) x) (x : ℝ) :
    HasDerivAt (unitizedKernelPathL A hK f) (unitizedKernelPathL A hK f' x) x :=
  (((A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x (hd x)).add
    (hasDerivAt_operatorKernelPathL hK f f' hd x))

/-- Endpoint limits pass through convolution whenever the source filter is
preserved by every finite translation. -/
theorem tendsto_operatorKernelPathL {K : ℝ → E →L[ℂ] E} (hK : Integrable K)
    (f : ℝ →ᵇ E) {l : Filter ℝ} [l.IsCountablyGenerated] {a : E}
    (hshift : ∀ t : ℝ, Tendsto (fun x => x - t) l l) (hf : Tendsto f l (𝓝 a)) :
    Tendsto (operatorKernelPathL hK f) l (𝓝 (∫ t, K t a)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖K t‖ * ‖f‖)
  · exact Eventually.of_forall fun x => (operatorKernel_path_integrable hK f x).aestronglyMeasurable
  · exact Eventually.of_forall fun x => Eventually.of_forall fun t =>
      (K t).le_opNorm_of_le (f.norm_coe_le_norm (x - t))
  · exact hK.norm.mul_const ‖f‖
  · exact Eventually.of_forall fun t => (K t).continuous.continuousAt.tendsto.comp
      (hf.comp (hshift t))

theorem tendsto_operatorKernelPathL_atTop {K : ℝ → E →L[ℂ] E} (hK : Integrable K)
    (f : ℝ →ᵇ E) {a : E} (hf : Tendsto f atTop (𝓝 a)) :
    Tendsto (operatorKernelPathL hK f) atTop (𝓝 (∫ t, K t a)) := by
  exact tendsto_operatorKernelPathL hK f (fun t => by simpa only [sub_eq_add_neg, id_eq] using
    (tendsto_atTop_add_const_right atTop (-t) tendsto_id)) hf

theorem tendsto_operatorKernelPathL_atBot {K : ℝ → E →L[ℂ] E} (hK : Integrable K)
    (f : ℝ →ᵇ E) {a : E} (hf : Tendsto f atBot (𝓝 a)) :
    Tendsto (operatorKernelPathL hK f) atBot (𝓝 (∫ t, K t a)) := by
  exact tendsto_operatorKernelPathL hK f (fun t => by simpa only [sub_eq_add_neg, id_eq] using
    (tendsto_atBot_add_const_right atBot (-t) tendsto_id)) hf

theorem tendsto_unitizedKernelPathL (A : E →L[ℂ] E)
    {K : ℝ → E →L[ℂ] E} (hK : Integrable K)
    (f : ℝ →ᵇ E) {l : Filter ℝ} [l.IsCountablyGenerated] {a : E}
    (hshift : ∀ t : ℝ, Tendsto (fun x => x - t) l l) (hf : Tendsto f l (𝓝 a)) :
    Tendsto (unitizedKernelPathL A hK f) l (𝓝 (A a + ∫ t, K t a)) :=
  (A.continuous.continuousAt.tendsto.comp hf).add
    (tendsto_operatorKernelPathL hK f hshift hf)

/-- In particular, the actual inverse operator preserves zero endpoint limits. -/
theorem tendsto_unitizedKernelPathL_zero (A : E →L[ℂ] E)
    {K : ℝ → E →L[ℂ] E} (hK : Integrable K)
    (f : ℝ →ᵇ E) {l : Filter ℝ} [l.IsCountablyGenerated]
    (hshift : ∀ t : ℝ, Tendsto (fun x => x - t) l l) (hf : Tendsto f l (𝓝 0)) :
    Tendsto (unitizedKernelPathL A hK f) l (𝓝 0) := by
  simpa only [map_zero, integral_zero, add_zero] using
    tendsto_unitizedKernelPathL A hK f hshift hf

/-- Convolution preserves every actual bounded continuous spatial derivative. -/
theorem iteratedDeriv_operatorKernelPathL {K : ℝ → E →L[ℂ] E} (hK : Integrable K)
    (f : ℕ → ℝ →ᵇ E) (hd : ∀ q x, HasDerivAt (f q) (f (q + 1) x) x) (q : ℕ) :
    iteratedDeriv q (operatorKernelPathL hK (f 0)) = operatorKernelPathL hK (f q) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (hasDerivAt_operatorKernelPathL hK (f q) (f (q + 1)) (hd q) x).deriv

/-- The unitized operator acts on the entire bounded derivative family. -/
theorem iteratedDeriv_unitizedKernelPathL (A : E →L[ℂ] E)
    {K : ℝ → E →L[ℂ] E} (hK : Integrable K)
    (f : ℕ → ℝ →ᵇ E) (hd : ∀ q x, HasDerivAt (f q) (f (q + 1) x) x) (q : ℕ) :
    iteratedDeriv q (unitizedKernelPathL A hK (f 0)) = unitizedKernelPathL A hK (f q) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (hasDerivAt_unitizedKernelPathL A hK (f q) (f (q + 1)) (hd q) x).deriv

/-- The same convolution norm bound controls each derivative independently. -/
theorem norm_iteratedDeriv_operatorKernelPathL_le
    {K : ℝ → E →L[ℂ] E} (hK : Integrable K)
    (f : ℕ → ℝ →ᵇ E) (hd : ∀ q x, HasDerivAt (f q) (f (q + 1) x) x)
    (q : ℕ) (x : ℝ) :
    ‖iteratedDeriv q (operatorKernelPathL hK (f 0)) x‖ ≤ (∫ t, ‖K t‖) * ‖f q‖ := by
  rw [iteratedDeriv_operatorKernelPathL hK f hd]
  exact operatorKernel_path_norm_le hK (f q) x

end BGK

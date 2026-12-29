module

public import Mathlib.Analysis.Convolution
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import BGK.BGKConvolutionCertification

/-! # Integrable operator kernels on bounded continuous paths

The action is the actual Bochner integral. Its boundedness and continuity
are proved from integrability of the kernel, with no uniform continuity
assumption on the path.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology Convolution BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem operatorKernel_path_integrable {K : ℝ → E →L[ℂ] E} (hK : Integrable K)
    (f : ℝ →ᵇ E) (x : ℝ) : Integrable (fun t => K t (f (x - t))) := by
  apply (hK.norm.mul_const ‖f‖).mono'
    ((ContinuousLinearMap.id ℂ (E →L[ℂ] E)).aestronglyMeasurable_comp₂
      hK.aestronglyMeasurable ((f.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable))
  exact Eventually.of_forall fun t =>
    (K t).le_opNorm_of_le (f.norm_coe_le_norm (x - t))

omit [CompleteSpace E] in
theorem operatorKernel_path_norm_le {K : ℝ → E →L[ℂ] E} (hK : Integrable K)
    (f : ℝ →ᵇ E) (x : ℝ) :
    ‖∫ t, K t (f (x - t))‖ ≤ (∫ t, ‖K t‖) * ‖f‖ := by
  calc
    _ ≤ ∫ t, ‖K t (f (x - t))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, ‖K t‖ * ‖f‖ := integral_mono
      (operatorKernel_path_integrable hK f x).norm (hK.norm.mul_const ‖f‖)
      (fun t => (K t).le_opNorm_of_le (f.norm_coe_le_norm (x - t)))
    _ = _ := integral_mul_const _ _

def operatorKernelPath {K : ℝ → E →L[ℂ] E} (hK : Integrable K)
    (f : ℝ →ᵇ E) : ℝ →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => ∫ t, K t (f (x - t)))
    (show Continuous (K ⋆[ContinuousLinearMap.id ℂ (E →L[ℂ] E)] (f : ℝ → E)) from
      (show BddAbove (range fun x => ‖f x‖) from ⟨‖f‖, by rintro _ ⟨x, rfl⟩; exact f.norm_coe_le_norm x⟩).continuous_convolution_right_of_integrable _ hK f.continuous)
    ((∫ t, ‖K t‖) * ‖f‖) (operatorKernel_path_norm_le hK f)

omit [CompleteSpace E] in
@[simp] theorem operatorKernelPath_apply {K : ℝ → E →L[ℂ] E} (hK : Integrable K)
    (f : ℝ →ᵇ E) (x : ℝ) : operatorKernelPath hK f x = ∫ t, K t (f (x - t)) := rfl

omit [CompleteSpace E] in
theorem operatorKernelPath_norm_le {K : ℝ → E →L[ℂ] E} (hK : Integrable K)
    (f : ℝ →ᵇ E) : ‖operatorKernelPath hK f‖ ≤ (∫ t, ‖K t‖) * ‖f‖ :=
  (BoundedContinuousFunction.norm_le (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (norm_nonneg _))).mpr
    (operatorKernel_path_norm_le hK f)

def operatorKernelPathL {K : ℝ → E →L[ℂ] E} (hK : Integrable K) :
    (ℝ →ᵇ E) →L[ℂ] (ℝ →ᵇ E) :=
  LinearMap.mkContinuous
    { toFun := operatorKernelPath hK
      map_add' := by
        intro f g
        ext x
        change (∫ t, K t (f (x - t) + g (x - t))) =
          (∫ t, K t (f (x - t))) + ∫ t, K t (g (x - t))
        simp_rw [map_add]
        exact integral_add (operatorKernel_path_integrable hK f x) (operatorKernel_path_integrable hK g x)
      map_smul' := by
        intro c f
        ext x
        change (∫ t, K t (c • f (x - t))) = c • ∫ t, K t (f (x - t))
        simp_rw [map_smul]
        exact integral_smul _ _ }
    (∫ t, ‖K t‖) (operatorKernelPath_norm_le hK)

omit [CompleteSpace E] in
@[simp] theorem operatorKernelPathL_apply {K : ℝ → E →L[ℂ] E} (hK : Integrable K)
    (f : ℝ →ᵇ E) (x : ℝ) : operatorKernelPathL hK f x = ∫ t, K t (f (x - t)) := rfl

omit [CompleteSpace E] in
theorem operatorKernelPathL_norm_le {K : ℝ → E →L[ℂ] E} (hK : Integrable K) :
    ‖operatorKernelPathL hK‖ ≤ ∫ t, ‖K t‖ :=
  (operatorKernelPathL hK).opNorm_le_bound (integral_nonneg fun _ => norm_nonneg _)
    (operatorKernelPath_norm_le hK)

omit [CompleteSpace E] in
theorem operatorKernelPathL_congr {K J : ℝ → E →L[ℂ] E}
    (hK : Integrable K) (hJ : Integrable J) (h : K =ᵐ[volume] J) :
    operatorKernelPathL hK = operatorKernelPathL hJ := by
  ext f x
  apply integral_congr_ae
  exact h.mono fun t ht => by dsimp only; rw [ht]

theorem operatorKernelPathL_mul {K J : ℝ → E →L[ℂ] E}
    (hK : Integrable K) (hJ : Integrable J) :
    operatorKernelPathL (hK.integrable_convolution (ContinuousLinearMap.mul ℂ (E →L[ℂ] E)) hJ) =
      operatorKernelPathL hK * operatorKernelPathL hJ := by
  ext f x
  apply convolution_assoc' (ContinuousLinearMap.mul ℂ (E →L[ℂ] E))
    (ContinuousLinearMap.id ℂ (E →L[ℂ] E)) (ContinuousLinearMap.id ℂ (E →L[ℂ] E))
    (ContinuousLinearMap.id ℂ (E →L[ℂ] E)) (fun _ _ _ => rfl)
    (hK.ae_convolution_exists _ hJ) (Eventually.of_forall fun y => operatorKernel_path_integrable hJ f y)
  have hm := hK.convolution_integrand (ContinuousLinearMap.mul ℂ (E →L[ℂ] E)) hJ
  have hnorm := (hK.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hJ.norm).mul_const ‖f‖
  apply hnorm.mono'
    ((ContinuousLinearMap.id ℂ (E →L[ℂ] E)).aestronglyMeasurable_comp₂
      hm.aestronglyMeasurable ((f.continuous.comp (continuous_const.sub continuous_fst)).aestronglyMeasurable))
  exact Eventually.of_forall fun p => by
    change ‖K p.2 (J (p.1 - p.2) (f (x - p.1)))‖ ≤ (‖K p.2‖ * ‖J (p.1 - p.2)‖) * ‖f‖
    calc
      _ ≤ ‖K p.2‖ * ‖J (p.1 - p.2) (f (x - p.1))‖ := (K p.2).le_opNorm _
      _ ≤ ‖K p.2‖ * (‖J (p.1 - p.2)‖ * ‖f‖) := mul_le_mul_of_nonneg_left
        ((J (p.1 - p.2)).le_opNorm_of_le (f.norm_coe_le_norm _)) (norm_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm

omit [CompleteSpace E] in
theorem operatorKernelPathL_add {K J : ℝ → E →L[ℂ] E}
    (hK : Integrable K) (hJ : Integrable J) :
    operatorKernelPathL (hK.add hJ) = operatorKernelPathL hK + operatorKernelPathL hJ := by
  ext f x
  change (∫ t, (K t + J t) (f (x - t))) = _
  simp only [add_apply]
  exact integral_add (operatorKernel_path_integrable hK f x) (operatorKernel_path_integrable hJ f x)

theorem operatorKernelPathL_const_mul (A : E →L[ℂ] E)
    {K : ℝ → E →L[ℂ] E} (hK : Integrable K) :
    operatorKernelPathL (hK.const_mul A) = A.compLeftContinuousBounded ℝ * operatorKernelPathL hK := by
  ext f x
  exact A.integral_comp_comm (operatorKernel_path_integrable hK f x)

omit [CompleteSpace E] in
theorem operatorKernelPathL_mul_const (B : E →L[ℂ] E)
    {K : ℝ → E →L[ℂ] E} (hK : Integrable K) :
    operatorKernelPathL (hK.mul_const B) = operatorKernelPathL hK * B.compLeftContinuousBounded ℝ := by
  ext f x
  rfl

omit [CompleteSpace E] in
theorem operatorKernelPathL_eq_zero {K : ℝ → E →L[ℂ] E} (hK : Integrable K)
    (h : ∀ᵐ t, K t = 0) : operatorKernelPathL hK = 0 := by
  ext f x
  change (∫ t, K t (f (x - t))) = 0
  apply integral_eq_zero_of_ae
  exact h.mono fun t ht => by dsimp only; rw [ht]; rfl

def unitizedKernelPathL (A : E →L[ℂ] E) {K : ℝ → E →L[ℂ] E} (hK : Integrable K) :
    (ℝ →ᵇ E) →L[ℂ] (ℝ →ᵇ E) := A.compLeftContinuousBounded ℝ + operatorKernelPathL hK

omit [CompleteSpace E] in
@[simp] theorem unitizedKernelPathL_apply (A : E →L[ℂ] E)
    {K : ℝ → E →L[ℂ] E} (hK : Integrable K) (f : ℝ →ᵇ E) (x : ℝ) :
    unitizedKernelPathL A hK f x = A (f x) + ∫ t, K t (f (x - t)) := rfl

/-- Spatial kernel multiplication lifts to composition on the entire space
of bounded continuous paths. -/
theorem unitizedKernelPathL_mul (A B : E →L[ℂ] E)
    {K J : ℝ → E →L[ℂ] E} (hK : Integrable K) (hJ : Integrable J) :
    unitizedKernelPathL A hK * unitizedKernelPathL B hJ =
      (A * B).compLeftContinuousBounded ℝ +
        operatorKernelPathL (convolutionProductDensity_integrable A B hK hJ) := by
  change (A.compLeftContinuousBounded ℝ + operatorKernelPathL hK) *
    (B.compLeftContinuousBounded ℝ + operatorKernelPathL hJ) = _ +
      operatorKernelPathL (((hJ.const_mul A).add (hK.mul_const B)).add
        (hK.integrable_convolution (ContinuousLinearMap.mul ℂ (E →L[ℂ] E)) hJ))
  rw [operatorKernelPathL_add ((hJ.const_mul A).add (hK.mul_const B))
      (hK.integrable_convolution (ContinuousLinearMap.mul ℂ (E →L[ℂ] E)) hJ),
    operatorKernelPathL_add (hJ.const_mul A) (hK.mul_const B),
    operatorKernelPathL_const_mul A hJ, operatorKernelPathL_mul_const B hK,
    operatorKernelPathL_mul hK hJ]
  have he : (A * B).compLeftContinuousBounded ℝ =
      A.compLeftContinuousBounded ℝ * B.compLeftContinuousBounded ℝ := by ext f x; rfl
  rw [he, add_mul, mul_add, mul_add]
  abel

theorem unitizedKernelPathL_mul_eq_one (A B : E →L[ℂ] E)
    {K J : ℝ → E →L[ℂ] E} (hK : Integrable K) (hJ : Integrable J)
    (hAB : A * B = 1) (hres : ∀ᵐ t, convolutionProductDensity A B K J t = 0) :
    unitizedKernelPathL A hK * unitizedKernelPathL B hJ = 1 := by
  rw [unitizedKernelPathL_mul, operatorKernelPathL_eq_zero _ hres, add_zero, hAB]
  ext f x
  rfl

def unitizedKernelPathEquiv (A B : E →L[ℂ] E)
    {K J : ℝ → E →L[ℂ] E} (hK : Integrable K) (hJ : Integrable J)
    (hAB : A * B = 1) (hBA : B * A = 1)
    (hres : ∀ᵐ t, convolutionProductDensity A B K J t = 0)
    (hres' : ∀ᵐ t, convolutionProductDensity B A J K t = 0) :
    (ℝ →ᵇ E) ≃L[ℂ] (ℝ →ᵇ E) :=
  ContinuousLinearEquiv.equivOfInverse' (unitizedKernelPathL A hK) (unitizedKernelPathL B hJ)
    (unitizedKernelPathL_mul_eq_one A B hK hJ hAB hres)
    (unitizedKernelPathL_mul_eq_one B A hJ hK hBA hres')

end BGK

module

public import BGK.SonicReducedLinearization

/-! # Dense range of the actual characteristic resolvent on C₀ -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set MeasureTheory
open scoped Topology BoundedContinuousFunction ZeroAtInfty

theorem uniformContinuous_pathTranslate_orbit (f : ScalarPath) (hu : UniformContinuous f) :
    UniformContinuous (fun s => pathTranslateL ℝ s f) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, hf⟩ := Metric.uniformContinuous_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun s t hst => ?_⟩
  have hb : ‖pathTranslateL ℝ s f - pathTranslateL ℝ t f‖ ≤ ε / 2 := by
    apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
    intro x
    have hh := hf (show dist (x + s) (x + t) < δ by simpa using hst)
    simpa only [dist_eq_norm, pathTranslateL_apply, sub_apply] using hh.le
  rw [dist_eq_norm]
  exact hb.trans_lt (half_lt_self hε)

theorem integrable_transport_path_orbit (f : ScalarPath) (hu : UniformContinuous f) (v : ℝ) :
    IntegrableOn (fun s => Real.exp (-s) • pathTranslateL ℝ (-v * s) f) (Ioi (0 : ℝ)) := by
  apply ((integrableOn_exp_neg_Ioi 0).mul_const ‖f‖).mono'
  · exact ((Real.continuous_exp.comp continuous_neg).smul
      ((uniformContinuous_pathTranslate_orbit f hu).continuous.comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable
  · exact Eventually.of_forall fun s => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_pathTranslateL]

theorem transportPathL_eq_integral_orbit (f : ScalarPath) (hu : UniformContinuous f) (v : ℝ) :
    transportPathL v f = ∫ s in Ioi (0 : ℝ), Real.exp (-s) • pathTranslateL ℝ (-v * s) f := by
  ext x
  change (transportPathL v f) x = (BoundedContinuousFunction.evalCLM ℝ x) _
  rw [← (BoundedContinuousFunction.evalCLM ℝ x).integral_comp_comm
    (integrable_transport_path_orbit f hu v)]
  change (∫ s in Ioi (0 : ℝ), Real.exp (-s) * f (x - v * s)) =
    ∫ s in Ioi (0 : ℝ), Real.exp (-s) * f (x + -v * s)
  congr 1
  funext s
  rw [neg_mul, sub_eq_add_neg]

/-- The small-flight characteristic resolvent converges in supremum norm,
not only pointwise, on every uniformly continuous bounded path. -/
theorem tendsto_transportPathL_zero (f : ScalarPath) (hu : UniformContinuous f) :
    Tendsto (fun v => transportPathL v f) (𝓝 0) (𝓝 f) := by
  have hlim : Tendsto (fun v : ℝ => ∫ s in Ioi (0 : ℝ),
      Real.exp (-s) • pathTranslateL ℝ (-v * s) f) (𝓝 0)
      (𝓝 (∫ s in Ioi (0 : ℝ), Real.exp (-s) • f)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun s => Real.exp (-s) * ‖f‖)
    · exact Eventually.of_forall fun v => (integrable_transport_path_orbit f hu v).aestronglyMeasurable
    · exact Eventually.of_forall fun v => Eventually.of_forall fun s => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_pathTranslateL]
    · exact (integrableOn_exp_neg_Ioi 0).mul_const ‖f‖
    · exact Eventually.of_forall fun s => by
        have ht : Tendsto (fun v : ℝ => -v * s) (𝓝 0) (𝓝 0) := by
          simpa only [neg_zero, zero_mul] using (continuous_neg.mul_const s).continuousAt.tendsto (x := 0)
        simpa only [pathTranslateL_zero, Function.comp_def] using
          (tendsto_const_nhds (x := Real.exp (-s))).smul
            ((continuousAt_pathTranslateL_zero f hu).tendsto.comp ht)
  simpa only [← transportPathL_eq_integral_orbit f hu, integral_smul_const,
    integral_exp_neg_Ioi_zero, one_smul] using hlim

theorem PathZeroEnds.transport (v : ℝ) {f : ScalarPath} (hf : PathZeroEnds f) :
    PathZeroEnds (transportPathL v f) := by
  exact ⟨tendsto_transportAverage_atBot v f.continuous (fun x => f.norm_coe_le_norm x) hf.1,
    tendsto_transportAverage_atTop v f.continuous (fun x => f.norm_coe_le_norm x) hf.2⟩

/-- Every C₀ path is a supremum-norm limit of characteristic-resolvent outputs
of C₀ paths. This supplies density in the original continuous path space. -/
theorem mem_closure_transportC0_range (f : ScalarPath) (hf : PathZeroEnds f) :
    f ∈ closure {g : ScalarPath | ∃ h : ScalarPath, PathZeroEnds h ∧ transportPathL (-1) h = g} := by
  apply isClosed_closure.mem_of_tendsto
    ((tendsto_transportPathL_zero f hf.uniformContinuous).mono_left
      (show (𝓝[≠] (0 : ℝ)) ≤ 𝓝 0 from nhdsWithin_le_nhds))
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hv' : v ≠ 0 := hv
  let g := transportPathL v f
  let g' := v⁻¹ • (f - g)
  have hg : PathZeroEnds g := hf.transport v
  have hg' : PathZeroEnds g' := (hf.sub hg).smul _
  apply subset_closure
  refine ⟨g - g', hg.sub hg', transportPathL_minus_derivative g g' ?_⟩
  intro x
  have hd := hasDerivAt_transportAverage hv' f.continuous (fun y => f.norm_coe_le_norm y) x
  convert hd using 1
  · funext y
    exact transportPathL_apply v f y
  · change v⁻¹ * (f x - g x) = (f x - g x) / v
    rw [div_eq_mul_inv, mul_comm]

end BGK

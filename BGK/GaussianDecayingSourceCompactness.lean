module

public import BGK.SpatialCompactApproximation
public import BGK.GaussianLocalizedCompactness
public import BGK.NaturalEndpointMap

/-! # Compactness of actual transport acting on spatially vanishing sources -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

def gaussianScalarLift (n : ℕ) (e : ScalarPath) : GaussianSourceSpace n :=
  e.compContinuous ⟨Prod.fst, continuous_fst⟩

@[simp] theorem gaussianScalarLift_apply (n : ℕ) (e : ScalarPath) (x : ℝ) (ξ : Velocity n) :
    gaussianScalarLift n e (x, ξ) = e x := rfl

theorem abs_gaussianTransport_le_scalar_envelope {n : ℕ} (F : GaussianSourceSpace n)
    (e : ScalarPath) (c : ℝ) (hb : ∀ y ξ, |F (y, ξ)| ≤ e y * c) (x : ℝ) (ξ : Velocity n) :
    |gaussianTransportL n F (x, ξ)| ≤ gaussianTransportL n (gaussianScalarLift n e) (x, ξ) * c := by
  change |∫ s in Ioi (0 : ℝ), Real.exp (-s) * F (x - ξ 0 * s, ξ)| ≤
    (∫ s in Ioi (0 : ℝ), Real.exp (-s) * e (x - ξ 0 * s)) * c
  rw [← integral_mul_const]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae
    (transportAverage_integrable (ξ 0) x (gaussianSource_continuous_spatial F ξ)
      (fun y => gaussianSource_abs_le F (y, ξ))).abs
    ((transportAverage_integrable (ξ 0) x e.continuous (fun y => e.norm_coe_le_norm y)).mul_const c)
  exact Eventually.of_forall fun s => by
    dsimp only
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb _ ξ) (Real.exp_pos _).le

theorem gaussianTransportMoment_scalar_envelope {n : ℕ} (κ : ℝ) (w : Velocity n → ℝ)
    (hw : Continuous w)
    (hi : Integrable (fun ξ => w ξ * Real.exp (-κ * squaredSpeed ξ)) (velocityMeasure n))
    (F : GaussianSourceSpace n) (e : ScalarPath) (c : ℝ)
    (hb : ∀ y ξ, |F (y, ξ)| ≤ e y * c) (x : ℝ) :
    |gaussianMomentL κ w hw hi (gaussianTransportL n F) x| ≤
      gaussianMomentL κ (fun ξ => |w ξ|) hw.abs (gaussian_abs_weight_integrable hi)
        (gaussianTransportL n (gaussianScalarLift n e)) x * c := by
  rw [gaussianMomentL_apply, gaussianMomentL_apply, ← integral_mul_const]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae (gaussianMoment_integrable κ w hw hi (gaussianTransportL n F) x).abs
    ((gaussianMoment_integrable κ (fun ξ => |w ξ|) hw.abs (gaussian_abs_weight_integrable hi)
      (gaussianTransportL n (gaussianScalarLift n e)) x).mul_const c)
  exact Eventually.of_forall fun ξ => by
    dsimp only
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc (|w ξ| * Real.exp _) _ c]
    exact mul_le_mul_of_nonneg_left (abs_gaussianTransport_le_scalar_envelope F e c hb x ξ) (by positivity)

theorem gaussianTransportMoment_scalar_zero_limits {n : ℕ} (κ : ℝ) (w : Velocity n → ℝ)
    (hw : Continuous w)
    (hi : Integrable (fun ξ => w ξ * Real.exp (-κ * squaredSpeed ξ)) (velocityMeasure n))
    (e : ScalarPath) (hl : Tendsto e atBot (𝓝 0)) (hr : Tendsto e atTop (𝓝 0)) :
    Tendsto (gaussianMomentL κ w hw hi (gaussianTransportL n (gaussianScalarLift n e))) atBot (𝓝 0) ∧
    Tendsto (gaussianMomentL κ w hw hi (gaussianTransportL n (gaussianScalarLift n e))) atTop (𝓝 0) := by
  constructor
  · have ht := tendsto_gaussianMomentL κ w hw hi (gaussianTransportL n (gaussianScalarLift n e))
      (g := fun _ => 0) (l := atBot) (fun ξ =>
        tendsto_transportAverage_atBot (ξ 0) e.continuous (fun y => e.norm_coe_le_norm y) hl)
    simpa only [mul_zero, integral_zero] using ht
  · have ht := tendsto_gaussianMomentL κ w hw hi (gaussianTransportL n (gaussianScalarLift n e))
      (g := fun _ => 0) (l := atTop) (fun ξ =>
        tendsto_transportAverage_atTop (ξ 0) e.continuous (fun y => e.norm_coe_le_norm y) hr)
    simpa only [mul_zero, integral_zero] using ht

theorem exists_radius_of_scalar_zero_limits {q : ℝ → ℝ}
    (hl : Tendsto q atBot (𝓝 0)) (hr : Tendsto q atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ x, R ≤ |x| → |q x| < ε := by
  have hleft := (Metric.tendsto_nhds.mp hl) ε hε
  have hright := (Metric.tendsto_nhds.mp hr) ε hε
  simp only [Real.dist_eq, sub_zero] at hleft hright
  obtain ⟨L, hL⟩ := eventually_atBot.mp hleft
  obtain ⟨R, hR⟩ := eventually_atTop.mp hright
  refine ⟨max (-L) R, fun x hx => ?_⟩
  by_cases hp : 0 ≤ x
  · rw [abs_of_nonneg hp] at hx
    exact hR x ((le_max_right _ _).trans hx)
  · rw [abs_of_neg (lt_of_not_ge hp)] at hx
    exact hL x (by linarith [le_max_left (-L) R])

/-- The substantive Gaussian domination and global operator tails are proved
here. Only the source envelope is supplied, to be instantiated by the actual
state coefficient differences. -/
theorem isCompactOperator_gaussianTransport_of_source_envelope {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (κ : ℝ) (w : Velocity n → ℝ) (hw : Continuous w)
    (hi : Integrable (fun ξ => w ξ * Real.exp (-κ * squaredSpeed ξ)) (velocityMeasure n))
    (S : E →L[ℝ] GaussianSourceSpace n) (e : ScalarPath)
    (hl : Tendsto e atBot (𝓝 0)) (hr : Tendsto e atTop (𝓝 0))
    (hb : ∀ u x ξ, |S u (x, ξ)| ≤ e x * ‖u‖) :
    IsCompactOperator (((gaussianMomentL κ w hw hi).comp (gaussianTransportL n)).comp S) := by
  apply isCompactOperator_of_localized_and_uniform_tails
  · intro χ hχ
    exact (isCompactOperator_localized_gaussianMoment κ w hw hi χ hχ).comp_clm S
  · intro ε hε
    let q := gaussianMomentL κ (fun ξ => |w ξ|) hw.abs (gaussian_abs_weight_integrable hi)
      (gaussianTransportL n (gaussianScalarLift n e))
    have hq := gaussianTransportMoment_scalar_zero_limits κ (fun ξ => |w ξ|) hw.abs
      (gaussian_abs_weight_integrable hi) e hl hr
    obtain ⟨R, hR⟩ := exists_radius_of_scalar_zero_limits hq.1 hq.2 hε
    refine ⟨R, fun u x hx => ?_⟩
    exact (gaussianTransportMoment_scalar_envelope κ w hw hi (S u) e ‖u‖ (hb u) x).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self (q x)).trans (hR x hx).le) (norm_nonneg u))

end BGK

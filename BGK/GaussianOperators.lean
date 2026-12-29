module

public import BGK.NaturalNemytskii
public import BGK.MomentOperator

/-!
# Bounded characteristic and velocity-moment operators

Integrals are taken pointwise and then bundled as bounded continuous
functions. No norm-continuity of translations of an arbitrary bounded
continuous function is assumed.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction ContDiff

theorem gaussianSource_continuous_spatial {n : ℕ} (F : GaussianSourceSpace n) (ξ : Velocity n) :
    Continuous (fun x => F (x, ξ)) := F.continuous.comp (continuous_id.prodMk continuous_const)

theorem gaussianSource_abs_le {n : ℕ} (F : GaussianSourceSpace n) (z : ℝ × Velocity n) :
    |F z| ≤ ‖F‖ := F.norm_coe_le_norm z

theorem continuous_gaussianTransport {n : ℕ} (F : GaussianSourceSpace n) :
    Continuous (fun z : ℝ × Velocity n => transportAverage (z.2 0) (fun x => F (x, z.2)) z.1) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_exponentialAverage (C := ‖F‖)
  · intro w
    exact (gaussianSource_continuous_spatial F w.2).comp
      (continuous_const.sub (continuous_const.mul continuous_id))
  · intro w s
    exact gaussianSource_abs_le F _
  · intro s
    have h : Continuous (fun w : ℝ × Velocity n => (w.1 - w.2 0 * s, w.2)) := by fun_prop
    exact (F.continuous.comp h).continuousAt

def gaussianTransport {n : ℕ} (F : GaussianSourceSpace n) : GaussianSourceSpace n :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => transportAverage (z.2 0) (fun x => F (x, z.2)) z.1)
    (continuous_gaussianTransport F) ‖F‖ (fun z =>
      abs_transportAverage_le _ _ (gaussianSource_continuous_spatial F z.2)
        (fun x => gaussianSource_abs_le F (x, z.2)))

theorem gaussianTransport_apply {n : ℕ} (F : GaussianSourceSpace n) (x : ℝ) (ξ : Velocity n) :
    gaussianTransport F (x, ξ) = transportAverage (ξ 0) (fun y => F (y, ξ)) x := rfl

theorem gaussianTransport_norm_le {n : ℕ} (F : GaussianSourceSpace n) :
    ‖gaussianTransport F‖ ≤ ‖F‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).2
  intro z
  exact abs_transportAverage_le _ _ (gaussianSource_continuous_spatial F z.2)
    (fun x => gaussianSource_abs_le F (x, z.2))

def gaussianTransportL (n : ℕ) : GaussianSourceSpace n →L[ℝ] GaussianSourceSpace n := by
  let L : GaussianSourceSpace n →ₗ[ℝ] GaussianSourceSpace n :=
    { toFun := gaussianTransport
      map_add' := by
        intro F G
        ext z
        change transportAverage (z.2 0) (fun x => F (x, z.2) + G (x, z.2)) z.1 =
          transportAverage (z.2 0) (fun x => F (x, z.2)) z.1 +
            transportAverage (z.2 0) (fun x => G (x, z.2)) z.1
        unfold transportAverage exponentialAverage
        simp_rw [mul_add]
        exact integral_add
          (transportAverage_integrable _ _ (gaussianSource_continuous_spatial F z.2)
            (fun x => gaussianSource_abs_le F (x, z.2)))
          (transportAverage_integrable _ _ (gaussianSource_continuous_spatial G z.2)
            (fun x => gaussianSource_abs_le G (x, z.2)))
      map_smul' := by
        intro c F
        ext z
        change transportAverage (z.2 0) (fun x => c * F (x, z.2)) z.1 =
          c * transportAverage (z.2 0) (fun x => F (x, z.2)) z.1
        unfold transportAverage exponentialAverage
        simp_rw [mul_left_comm (Real.exp _ ) c]
        exact integral_const_mul _ _ }
  exact L.mkContinuous 1 (fun F => by
    change ‖gaussianTransport F‖ ≤ 1 * ‖F‖
    simpa only [one_mul] using gaussianTransport_norm_le F)

theorem gaussianTransportL_apply {n : ℕ} (F : GaussianSourceSpace n) (x : ℝ) (ξ : Velocity n) :
    gaussianTransportL n F (x, ξ) = transportAverage (ξ 0) (fun y => F (y, ξ)) x := rfl

theorem gaussianTransportL_norm_le (n : ℕ) : ‖gaussianTransportL n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro F
  change ‖gaussianTransport F‖ ≤ 1 * ‖F‖
  simpa only [one_mul] using gaussianTransport_norm_le F

def gaussianWeightIntegral {n : ℕ} (κ : ℝ) (w : Velocity n → ℝ) : ℝ :=
  ∫ ξ, |w ξ| * Real.exp (-κ * squaredSpeed ξ) ∂velocityMeasure n

theorem gaussianWeightIntegral_nonneg {n : ℕ} (κ : ℝ) (w : Velocity n → ℝ) :
    0 ≤ gaussianWeightIntegral κ w := integral_nonneg (fun ξ => by positivity)

theorem gaussian_abs_weight_integrable {n : ℕ} {κ : ℝ} {w : Velocity n → ℝ}
    (hw : Integrable (fun ξ => w ξ * Real.exp (-κ * squaredSpeed ξ)) (velocityMeasure n)) :
    Integrable (fun ξ => |w ξ| * Real.exp (-κ * squaredSpeed ξ)) (velocityMeasure n) := by
  simpa only [abs_mul, abs_of_pos (Real.exp_pos _)] using hw.abs

theorem gaussianMoment_integrable {n : ℕ} (κ : ℝ) (w : Velocity n → ℝ) (hw : Continuous w)
    (hi : Integrable (fun ξ => w ξ * Real.exp (-κ * squaredSpeed ξ)) (velocityMeasure n))
    (F : GaussianSourceSpace n) (x : ℝ) :
    Integrable (fun ξ => w ξ * Real.exp (-κ * squaredSpeed ξ) * F (x, ξ)) (velocityMeasure n) := by
  apply ((gaussian_abs_weight_integrable hi).mul_const ‖F‖).mono'
    ((hw.mul (Real.continuous_exp.comp (continuous_const.mul continuous_squaredSpeed))).mul
      (F.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  exact Eventually.of_forall fun ξ => by
    change |w ξ * Real.exp (-κ * squaredSpeed ξ) * F (x, ξ)| ≤ _
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (gaussianSource_abs_le F _) (by positivity)

theorem gaussianMoment_bound {n : ℕ} (κ : ℝ) (w : Velocity n → ℝ) (hw : Continuous w)
    (hi : Integrable (fun ξ => w ξ * Real.exp (-κ * squaredSpeed ξ)) (velocityMeasure n))
    (F : GaussianSourceSpace n) (x : ℝ) :
    |∫ ξ, w ξ * Real.exp (-κ * squaredSpeed ξ) * F (x, ξ) ∂velocityMeasure n| ≤
      gaussianWeightIntegral κ w * ‖F‖ := by
  calc
    _ ≤ ∫ ξ, |w ξ * Real.exp (-κ * squaredSpeed ξ) * F (x, ξ)| ∂velocityMeasure n :=
      abs_integral_le_integral_abs
    _ ≤ ∫ ξ, (|w ξ| * Real.exp (-κ * squaredSpeed ξ)) * ‖F‖ ∂velocityMeasure n := by
      apply integral_mono_ae (gaussianMoment_integrable κ w hw hi F x).abs
        ((gaussian_abs_weight_integrable hi).mul_const ‖F‖)
      exact Eventually.of_forall fun ξ => by
        change |w ξ * Real.exp (-κ * squaredSpeed ξ) * F (x, ξ)| ≤ _
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (gaussianSource_abs_le F _) (by positivity)
    _ = _ := integral_mul_const _ _

theorem continuous_gaussianMoment {n : ℕ} (κ : ℝ) (w : Velocity n → ℝ) (hw : Continuous w)
    (hi : Integrable (fun ξ => w ξ * Real.exp (-κ * squaredSpeed ξ)) (velocityMeasure n))
    (F : GaussianSourceSpace n) :
    Continuous (fun x => ∫ ξ, w ξ * Real.exp (-κ * squaredSpeed ξ) * F (x, ξ) ∂velocityMeasure n) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_integral_filter_of_dominated_convergence
    (fun ξ => (|w ξ| * Real.exp (-κ * squaredSpeed ξ)) * ‖F‖)
  · exact Eventually.of_forall fun y => (gaussianMoment_integrable κ w hw hi F y).aestronglyMeasurable
  · exact Eventually.of_forall fun y => Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (gaussianSource_abs_le F _) (by positivity)
  · exact (gaussian_abs_weight_integrable hi).mul_const ‖F‖
  · exact Eventually.of_forall fun ξ => tendsto_const_nhds.mul
      (gaussianSource_continuous_spatial F ξ).continuousAt

def gaussianMomentPath {n : ℕ} (κ : ℝ) (w : Velocity n → ℝ) (hw : Continuous w)
    (hi : Integrable (fun ξ => w ξ * Real.exp (-κ * squaredSpeed ξ)) (velocityMeasure n))
    (F : GaussianSourceSpace n) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => ∫ ξ, w ξ * Real.exp (-κ * squaredSpeed ξ) * F (x, ξ) ∂velocityMeasure n)
    (continuous_gaussianMoment κ w hw hi F) (gaussianWeightIntegral κ w * ‖F‖)
    (gaussianMoment_bound κ w hw hi F)

def gaussianMomentL {n : ℕ} (κ : ℝ) (w : Velocity n → ℝ) (hw : Continuous w)
    (hi : Integrable (fun ξ => w ξ * Real.exp (-κ * squaredSpeed ξ)) (velocityMeasure n)) :
    GaussianSourceSpace n →L[ℝ] (ℝ →ᵇ ℝ) := by
  let L : GaussianSourceSpace n →ₗ[ℝ] (ℝ →ᵇ ℝ) :=
    { toFun := gaussianMomentPath κ w hw hi
      map_add' := by
        intro F G
        ext x
        change (∫ ξ, w ξ * Real.exp (-κ * squaredSpeed ξ) * (F (x, ξ) + G (x, ξ)) ∂velocityMeasure n) = _
        simp_rw [mul_add]
        exact integral_add (gaussianMoment_integrable κ w hw hi F x) (gaussianMoment_integrable κ w hw hi G x)
      map_smul' := by
        intro c F
        ext x
        change (∫ ξ, w ξ * Real.exp (-κ * squaredSpeed ξ) * (c * F (x, ξ)) ∂velocityMeasure n) = _
        simp_rw [mul_left_comm (w _ * Real.exp _) c]
        exact integral_const_mul _ _ }
  exact L.mkContinuous (gaussianWeightIntegral κ w) (fun F =>
    (BoundedContinuousFunction.norm_le (mul_nonneg (gaussianWeightIntegral_nonneg κ w) (norm_nonneg _))).2
      (gaussianMoment_bound κ w hw hi F))

theorem gaussianMomentL_apply {n : ℕ} (κ : ℝ) (w : Velocity n → ℝ) (hw : Continuous w)
    (hi : Integrable (fun ξ => w ξ * Real.exp (-κ * squaredSpeed ξ)) (velocityMeasure n))
    (F : GaussianSourceSpace n) (x : ℝ) :
    gaussianMomentL κ w hw hi F x =
      ∫ ξ, w ξ * Real.exp (-κ * squaredSpeed ξ) * F (x, ξ) ∂velocityMeasure n := rfl

theorem gaussianMomentL_norm_le {n : ℕ} (κ : ℝ) (w : Velocity n → ℝ) (hw : Continuous w)
    (hi : Integrable (fun ξ => w ξ * Real.exp (-κ * squaredSpeed ξ)) (velocityMeasure n)) :
    ‖gaussianMomentL κ w hw hi‖ ≤ gaussianWeightIntegral κ w := by
  apply ContinuousLinearMap.opNorm_le_bound _ (gaussianWeightIntegral_nonneg κ w)
  intro F
  exact (BoundedContinuousFunction.norm_le (mul_nonneg (gaussianWeightIntegral_nonneg κ w) (norm_nonneg _))).2
    (gaussianMoment_bound κ w hw hi F)

end BGK

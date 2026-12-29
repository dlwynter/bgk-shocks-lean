module

public import BGK.GaussianOperators
public import BGK.ReconstructionModulus
public import Mathlib.Topology.MetricSpace.Equicontinuity

/-! # Uniform spatial modulus of actual Gaussian transport moment operators

The source varies over its whole norm ball; no source equicontinuity or
spatial derivative is assumed. This applies in particular to BGK tangent
sources and is the analytic input for localized operator compactness.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

def gaussianTransportMomentModulus {n : ℕ} (κ : ℝ) (w : Velocity n → ℝ) (h : ℝ) : ℝ :=
  ∫ ξ, (|w ξ| * Real.exp (-κ * squaredSpeed ξ)) *
    (2 * flightSpatialModulus (ξ 0) h) ∂velocityMeasure n

theorem gaussianTransportMomentModulus_nonneg {n : ℕ} (κ : ℝ) (w : Velocity n → ℝ) (h : ℝ) :
    0 ≤ gaussianTransportMomentModulus κ w h :=
  integral_nonneg fun ξ => by positivity [flightSpatialModulus_nonneg (ξ 0) h]

theorem gaussianTransportMomentModulus_abs {n : ℕ} (κ : ℝ) (w : Velocity n → ℝ) (h : ℝ) :
    gaussianTransportMomentModulus κ w |h| = gaussianTransportMomentModulus κ w h := by
  simp only [gaussianTransportMomentModulus, flightSpatialModulus, abs_abs]

theorem gaussianTransportMomentModulus_bound {n : ℕ} (κ : ℝ) (w : Velocity n → ℝ)
    (h : ℝ) (ξ : Velocity n) :
    |(|w ξ| * Real.exp (-κ * squaredSpeed ξ)) * (2 * flightSpatialModulus (ξ 0) h)| ≤
      (|w ξ| * Real.exp (-κ * squaredSpeed ξ)) * 2 := by
  rw [abs_of_nonneg (by positivity [flightSpatialModulus_nonneg (ξ 0) h])]
  have hh := mul_le_mul_of_nonneg_left (flightSpatialModulus_le_one (ξ 0) h)
    (show 0 ≤ (|w ξ| * Real.exp (-κ * squaredSpeed ξ)) * 2 by positivity)
  nlinarith

theorem gaussianTransportMomentModulus_integrable {n : ℕ} (κ : ℝ) (w : Velocity n → ℝ)
    (hw : Continuous w)
    (hi : Integrable (fun ξ => w ξ * Real.exp (-κ * squaredSpeed ξ)) (velocityMeasure n)) (h : ℝ) :
    Integrable (fun ξ => (|w ξ| * Real.exp (-κ * squaredSpeed ξ)) *
      (2 * flightSpatialModulus (ξ 0) h)) (velocityMeasure n) := by
  have hm : Measurable (fun ξ : Velocity n => (|w ξ| * Real.exp (-κ * squaredSpeed ξ)) *
      (2 * flightSpatialModulus (ξ 0) h)) := by
    unfold flightSpatialModulus
    have hs := (continuous_squaredSpeed (n := n)).measurable
    have hw' := hw.measurable
    fun_prop
  apply ((gaussian_abs_weight_integrable hi).mul_const 2).mono' hm.aestronglyMeasurable
  exact Eventually.of_forall fun ξ => gaussianTransportMomentModulus_bound κ w h ξ

theorem gaussianTransportMomentModulus_tendsto_zero {n : ℕ} (κ : ℝ) (w : Velocity n → ℝ)
    (hw : Continuous w)
    (hi : Integrable (fun ξ => w ξ * Real.exp (-κ * squaredSpeed ξ)) (velocityMeasure n)) :
    Tendsto (gaussianTransportMomentModulus κ w) (𝓝 0) (𝓝 0) := by
  have ht := tendsto_integral_filter_of_dominated_convergence
    (μ := velocityMeasure n) (l := 𝓝 (0 : ℝ))
    (F := fun h ξ => (|w ξ| * Real.exp (-κ * squaredSpeed ξ)) * (2 * flightSpatialModulus (ξ 0) h))
    (f := fun _ => (0 : ℝ)) (fun ξ => (|w ξ| * Real.exp (-κ * squaredSpeed ξ)) * 2)
    (Eventually.of_forall fun h => (gaussianTransportMomentModulus_integrable κ w hw hi h).aestronglyMeasurable)
    (Eventually.of_forall fun h => Eventually.of_forall fun ξ => gaussianTransportMomentModulus_bound κ w h ξ)
    ((gaussian_abs_weight_integrable hi).mul_const 2)
    (Eventually.of_forall fun ξ => by
      simpa only [mul_zero] using ((flightSpatialModulus_tendsto (ξ 0)).const_mul 2).const_mul
        (|w ξ| * Real.exp (-κ * squaredSpeed ξ)))
  unfold gaussianTransportMomentModulus
  simpa only [integral_zero] using ht

theorem gaussianTransportMoment_sub_le_modulus {n : ℕ} (κ : ℝ) (w : Velocity n → ℝ)
    (hw : Continuous w)
    (hi : Integrable (fun ξ => w ξ * Real.exp (-κ * squaredSpeed ξ)) (velocityMeasure n))
    (F : GaussianSourceSpace n) (x y : ℝ) :
    |gaussianMomentL κ w hw hi (gaussianTransportL n F) x -
      gaussianMomentL κ w hw hi (gaussianTransportL n F) y| ≤
        ‖F‖ * gaussianTransportMomentModulus κ w (x - y) := by
  rw [gaussianMomentL_apply, gaussianMomentL_apply,
    ← integral_sub (gaussianMoment_integrable κ w hw hi (gaussianTransportL n F) x)
      (gaussianMoment_integrable κ w hw hi (gaussianTransportL n F) y),
    gaussianTransportMomentModulus, ← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae
    ((gaussianMoment_integrable κ w hw hi (gaussianTransportL n F) x).sub
      (gaussianMoment_integrable κ w hw hi (gaussianTransportL n F) y)).abs
    ((gaussianTransportMomentModulus_integrable κ w hw hi (x - y)).const_mul ‖F‖)
  filter_upwards [Measure.ae_eval_ne (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0 0] with ξ hξ
  simp only [Pi.sub_apply]
  rw [← mul_sub, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hh := abs_transportAverage_sub_le_modulus hξ (gaussianSource_continuous_spatial F ξ)
    (fun z => gaussianSource_abs_le F (z, ξ)) x y
  calc
    _ ≤ (|w ξ| * Real.exp (-κ * squaredSpeed ξ)) *
        (2 * ‖F‖ * flightSpatialModulus (ξ 0) (x - y)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

/-- Actual transported moments of the entire Gaussian source unit ball
are uniformly equicontinuous. -/
theorem uniformEquicontinuous_gaussianTransportMoment {n : ℕ} (κ : ℝ) (w : Velocity n → ℝ)
    (hw : Continuous w)
    (hi : Integrable (fun ξ => w ξ * Real.exp (-κ * squaredSpeed ξ)) (velocityMeasure n)) :
    UniformEquicontinuous (fun F : {F : GaussianSourceSpace n // ‖F‖ ≤ 1} =>
      (gaussianMomentL κ w hw hi (gaussianTransportL n F) : ℝ → ℝ)) := by
  apply Metric.uniformEquicontinuous_of_continuity_modulus (gaussianTransportMomentModulus κ w)
    (gaussianTransportMomentModulus_tendsto_zero κ w hw hi)
  intro x y F
  rw [Real.dist_eq, Real.dist_eq, gaussianTransportMomentModulus_abs]
  exact (gaussianTransportMoment_sub_le_modulus κ w hw hi F x y).trans
    ((mul_le_mul_of_nonneg_right F.property (gaussianTransportMomentModulus_nonneg κ w (x - y))).trans_eq (one_mul _))

end BGK

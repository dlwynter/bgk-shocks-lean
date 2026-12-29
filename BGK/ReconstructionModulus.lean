module

public import BGK.WeakCanonicalRange
public import Mathlib.Analysis.Calculus.MeanValue

/-! # A common spatial modulus for reconstructed collision moments

The source need only be continuous and bounded by its Gaussian envelope.
Differentiating the characteristic average away from grazing velocities,
then dominated convergence in velocity, gives a modulus without assuming
uniform continuity of the input state family.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

def flightSpatialModulus (v h : ℝ) : ℝ := min 1 (|h| / |v|)

theorem flightSpatialModulus_nonneg (v h : ℝ) : 0 ≤ flightSpatialModulus v h := by
  unfold flightSpatialModulus
  positivity

theorem flightSpatialModulus_le_one (v h : ℝ) : flightSpatialModulus v h ≤ 1 := min_le_left _ _

theorem flightSpatialModulus_tendsto (v : ℝ) :
    Tendsto (flightSpatialModulus v) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (flightSpatialModulus v) := by unfold flightSpatialModulus; fun_prop
  simpa only [flightSpatialModulus, abs_zero, zero_div, min_eq_right zero_le_one] using hc.tendsto 0

theorem abs_transportAverage_sub_le_modulus {v : ℝ} (hv : v ≠ 0) {q : ℝ → ℝ} {C : ℝ}
    (hq : Continuous q) (hC : ∀ y, |q y| ≤ C) (x y : ℝ) :
    |transportAverage v q x - transportAverage v q y| ≤ 2 * C * flightSpatialModulus v (x - y) := by
  have hb : |transportAverage v q x - transportAverage v q y| ≤ 2 * C :=
    (abs_sub _ _).trans (by linarith [abs_transportAverage_le v x hq hC, abs_transportAverage_le v y hq hC])
  have hd (z : ℝ) : ‖deriv (transportAverage v q) z‖ ≤ 2 * C / |v| := by
    rw [(hasDerivAt_transportAverage hv hq hC z).deriv, Real.norm_eq_abs, abs_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg v)
    exact (abs_sub _ _).trans (by linarith [hC z, abs_transportAverage_le v z hq hC])
  have hl := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hasDerivAt_transportAverage hv hq hC z).differentiableAt)
    (fun z _ => hd z) (x := y) (y := x) (mem_univ _) (mem_univ _)
  simp only [Real.norm_eq_abs] at hl
  unfold flightSpatialModulus
  rcases le_total 1 (|x - y| / |v|) with hh | hh
  · rw [min_eq_left hh, mul_one]
    exact hb
  · rw [min_eq_right hh]
    exact hl.trans_eq (by ring)

namespace CompactMaxwellianPath
variable {n : ℕ} (p : CompactMaxwellianPath n)

def momentSpatialModulus (i : MomentIndex n) (h : ℝ) : ℝ :=
  ∫ ξ, (|momentWeight i ξ| * p.envelope ξ) * (2 * flightSpatialModulus (ξ 0) h) ∂velocityMeasure n

theorem momentSpatialModulus_integrand_bound (i : MomentIndex n) (h : ℝ) (ξ : Velocity n) :
    |(|momentWeight i ξ| * p.envelope ξ) * (2 * flightSpatialModulus (ξ 0) h)| ≤
      (|momentWeight i ξ| * p.envelope ξ) * 2 := by
  have hn := flightSpatialModulus_nonneg (ξ 0) h
  rw [abs_of_nonneg (by positivity [p.envelope_pos ξ])]
  have hm := mul_le_mul_of_nonneg_left (flightSpatialModulus_le_one (ξ 0) h)
    (show 0 ≤ (|momentWeight i ξ| * p.envelope ξ) * 2 by positivity [p.envelope_pos ξ])
  nlinarith

theorem momentSpatialModulus_integrable (i : MomentIndex n) (h : ℝ) :
    Integrable (fun ξ => (|momentWeight i ξ| * p.envelope ξ) *
      (2 * flightSpatialModulus (ξ 0) h)) (velocityMeasure n) := by
  have hm : Measurable (fun ξ : Velocity n => (|momentWeight i ξ| * p.envelope ξ) *
      (2 * flightSpatialModulus (ξ 0) h)) := by
    unfold envelope flightSpatialModulus
    have hw := (continuous_momentWeight i).measurable
    have hs := (continuous_squaredSpeed (n := n)).measurable
    fun_prop
  apply ((p.moment_envelope_integrable i).mul_const 2).mono' hm.aestronglyMeasurable
  exact Eventually.of_forall fun ξ => p.momentSpatialModulus_integrand_bound i h ξ

theorem momentSpatialModulus_tendsto_zero (i : MomentIndex n) :
    Tendsto (p.momentSpatialModulus i) (𝓝 0) (𝓝 0) := by
  have ht := tendsto_integral_filter_of_dominated_convergence
    (μ := velocityMeasure n) (l := 𝓝 (0 : ℝ))
    (F := fun h ξ => (|momentWeight i ξ| * p.envelope ξ) * (2 * flightSpatialModulus (ξ 0) h))
    (f := fun _ => (0 : ℝ)) (fun ξ => (|momentWeight i ξ| * p.envelope ξ) * 2)
    (Eventually.of_forall fun h => (p.momentSpatialModulus_integrable i h).aestronglyMeasurable)
    (Eventually.of_forall fun h => Eventually.of_forall fun ξ => p.momentSpatialModulus_integrand_bound i h ξ)
    ((p.moment_envelope_integrable i).mul_const 2)
    (Eventually.of_forall fun ξ => by
      simpa only [mul_zero] using ((flightSpatialModulus_tendsto (ξ 0)).const_mul 2).const_mul (|momentWeight i ξ| * p.envelope ξ))
  unfold momentSpatialModulus
  simpa only [integral_zero] using ht

theorem abs_reconstruct_moment_sub_le_modulus (i : MomentIndex n) (x y : ℝ) :
    |kineticMoment i (p.reconstruct x) - kineticMoment i (p.reconstruct y)| ≤ p.momentSpatialModulus i (x - y) := by
  rw [kineticMoment, kineticMoment, ← integral_sub (p.reconstruct_moment_integrable i x) (p.reconstruct_moment_integrable i y)]
  apply (abs_integral_le_integral_abs).trans
  apply integral_mono_ae ((p.reconstruct_moment_integrable i x).sub (p.reconstruct_moment_integrable i y)).abs
    (p.momentSpatialModulus_integrable i (x - y))
  filter_upwards [Measure.ae_eval_ne (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0 0] with ξ hξ
  change |momentWeight i ξ * p.reconstruct x ξ - momentWeight i ξ * p.reconstruct y ξ| ≤ _
  rw [← mul_sub, abs_mul]
  have hh := abs_transportAverage_sub_le_modulus hξ (p.continuous_source_spatial ξ)
    (fun z => p.abs_source_le_envelope z ξ) x y
  calc
    _ ≤ |momentWeight i ξ| * (2 * p.envelope ξ * flightSpatialModulus (ξ 0) (x - y)) :=
      mul_le_mul_of_nonneg_left hh (abs_nonneg _)
    _ = _ := by ring

/-- The modulus depends only on the four stored range constants. -/
theorem momentSpatialModulus_eq_of_bounds {q : CompactMaxwellianPath n}
    (hρ : p.densityCeiling = q.densityCeiling) (hu : p.speedSquaredCeiling = q.speedSquaredCeiling)
    (hl : p.temperatureFloor = q.temperatureFloor) (ht : p.temperatureCeiling = q.temperatureCeiling)
    (i : MomentIndex n) : p.momentSpatialModulus i = q.momentSpatialModulus i := by
  funext h
  unfold momentSpatialModulus
  simp only [envelope, envelopeCoefficient, envelopeRate, hρ, hu, hl, ht]

end CompactMaxwellianPath
end BGK

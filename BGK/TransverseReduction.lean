module

public import BGK.TransverseGaussian
public import BGK.MomentProblem

/-! # Vanishing transverse mean for every admissible BGK shock

The fixed-point identity is derived from transverse Gaussian cancellation
and justified Fubini exchanges. The actual-kernel strict averaging theorem
then applies with the prescribed zero transverse endpoint means.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology

namespace CompactMaxwellianPath

variable {n : ℕ} (p : CompactMaxwellianPath n)

theorem centeredFlight_integrable (i : Fin (n + 1)) (x : ℝ) :
    Integrable (fun z : Velocity n × ℝ => Real.exp (-z.2) * p.centeredFlightSource i x z.2 z.1)
      ((velocityMeasure n).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  apply ((p.centeredFlightMajorant_integrable i).mul_prod (integrableOn_exp_neg_Ioi 0)).mono'
    (((Real.continuous_exp.comp continuous_snd.neg).mul (p.continuous_centeredFlightSource i x)).aestronglyMeasurable)
  exact Eventually.of_forall fun z => by
    change |Real.exp (-z.2) * p.centeredFlightSource i x z.2 z.1| ≤ p.centeredFlightMajorant i z.1 * Real.exp (-z.2)
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm (p.centeredFlightMajorant i z.1)]
    exact mul_le_mul_of_nonneg_left (p.centeredFlightSource_bound i x z.2 z.1) (Real.exp_pos _).le

theorem centeredFlight_integral_zero (i : Fin (n + 1)) (hi : i ≠ 0) (x : ℝ) :
    (∫ ξ, (∫ s in Ioi (0 : ℝ), Real.exp (-s) * p.centeredFlightSource i x s ξ) ∂velocityMeasure n) = 0 := by
  let : SigmaFinite (velocityMeasure n) := by unfold velocityMeasure; infer_instance
  rw [integral_integral_swap (p.centeredFlight_integrable i x)]
  simp_rw [integral_const_mul, p.centeredFlightSource_integral_zero i hi, mul_zero]
  exact integral_zero _ _

theorem centeredFlight_integral_inner (i : Fin (n + 1)) (x : ℝ) (ξ : Velocity n) :
    (∫ s in Ioi (0 : ℝ), Real.exp (-s) * p.centeredFlightSource i x s ξ) =
      ξ i * p.reconstruct x ξ - p.weightedReconstruct (fun y => p.mean y i) x ξ := by
  have h1 := (transportAverage_integrable (ξ 0) x (p.continuous_source_spatial ξ)
    (fun y => p.abs_source_le_envelope y ξ)).const_mul (ξ i)
  have h2 := transportAverage_integrable (ξ 0) x (C := p.envelope ξ * (1 + p.speedSquaredCeiling))
    ((p.continuous_source_spatial ξ).mul ((continuous_apply i).comp p.continuous_mean))
    (fun y => by
      change |p.source y ξ * p.mean y i| ≤ _
      rw [abs_mul]
      exact mul_le_mul (p.abs_source_le_envelope y ξ) (p.mean_coordinate_bound i y)
        (abs_nonneg _) (p.envelope_pos ξ).le)
  change IntegrableOn (fun s => Real.exp (-s) *
    (p.source (x - ξ 0 * s) ξ * p.mean (x - ξ 0 * s) i)) (Ioi 0) volume at h2
  have he : (fun s => Real.exp (-s) * p.centeredFlightSource i x s ξ) =
      fun s => ξ i * (Real.exp (-s) * p.source (x - ξ 0 * s) ξ) -
        Real.exp (-s) * (p.source (x - ξ 0 * s) ξ * p.mean (x - ξ 0 * s) i) := by
    funext s
    unfold centeredFlightSource
    ring
  rw [he, integral_sub h1 h2, integral_const_mul]
  rfl

/-- The full reconstructed transverse momentum equals the Maxwellian
flight average of the source transverse mean. -/
theorem transverse_momentum_average (i : Fin (n + 1)) (hi : i ≠ 0) (x : ℝ) :
    (∫ ξ, ξ i * p.reconstruct x ξ ∂velocityMeasure n) =
      p.characteristicAverage (fun y => p.mean y i) x := by
  have hz := p.centeredFlight_integral_zero i hi x
  simp_rw [p.centeredFlight_integral_inner] at hz
  have hcoord := p.reconstruct_moment_integrable (.momentum i) x
  change Integrable (fun ξ => ξ i * p.reconstruct x ξ) (velocityMeasure n) at hcoord
  have hw := p.weightedReconstruct_integrable
    ((continuous_apply i).comp p.continuous_mean) (p.mean_coordinate_bound i) x
  change Integrable (fun ξ => p.weightedReconstruct (fun y => p.mean y i) x ξ) (velocityMeasure n) at hw
  rw [integral_sub hcoord hw] at hz
  exact sub_eq_zero.mp hz

theorem transverse_mean_fixed_point (hm : p.MomentsMatch) (i : Fin (n + 1)) (hi : i ≠ 0) (x : ℝ) :
    p.characteristicAverage (fun y => p.mean y i) x = density (p.reconstruct x) * p.mean x i := by
  rw [← p.transverse_momentum_average i hi]
  have hh := congrFun (hm.mean_eq x) i
  change (∫ ξ, ξ i * p.reconstruct x ξ ∂velocityMeasure n) / density (p.reconstruct x) = p.mean x i at hh
  have hden : density (p.reconstruct x) ≠ 0 := by rw [hm.density_eq]; exact (p.positive_rho x).ne'
  exact ((div_eq_iff hden).mp hh).trans (mul_comm _ _)

theorem IsShockMomentPath.transverse_mean_zero {p : CompactMaxwellianPath n} {Ma : ℝ}
    (hp : p.IsShockMomentPath Ma) (i : Fin (n + 1)) (hi : i ≠ 0) :
    (fun x => p.mean x i) = 0 := by
  apply p.characteristicAverage_fixed_point_zero ((continuous_apply i).comp p.continuous_mean)
  · change Tendsto (fun x => p.mean x i) atBot (𝓝 0)
    simpa only [normalMean, ite_eq_right hi] using (tendsto_pi_nhds.mp hp.1.mean_minus) i
  · change Tendsto (fun x => p.mean x i) atTop (𝓝 0)
    simpa only [normalMean, ite_eq_right hi] using (tendsto_pi_nhds.mp hp.1.mean_plus) i
  · exact p.transverse_mean_fixed_point hp.momentsMatch i hi

end CompactMaxwellianPath

/-- The unchanged admissible-profile definition implies zero transverse
mean; no symmetry or small-amplitude hypothesis is imposed. -/
theorem AdmissibleProfile.transverse_mean_zero {n : ℕ} {Ma : ℝ}
    {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma)
    (i : Fin (n + 1)) (hi : i ≠ 0) (x : ℝ) : meanVelocity (f x) i = 0 := by
  obtain ⟨p, hp, he⟩ := hf.exists_shockMomentPath hMa
  have hh := meanVelocity_congr_ae (he x)
  rw [hp.momentsMatch.mean_eq] at hh
  rw [congrFun hh i]
  exact congrFun (hp.transverse_mean_zero i hi) x

end BGK

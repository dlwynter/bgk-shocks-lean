module

public import BGK.TransverseReduction

/-! # Transverse second-moment averaging for the actual BGK reconstruction -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

theorem centered_variance_gaussian_product_integral {n : ℕ} (u : Velocity n)
    {T : ℝ} (hT : 0 < T) (i : Fin (n + 1)) :
    (∫ ξ, ((ξ i - u i) ^ 2 - T) * (∏ j, gaussianKernel T (ξ j - u j)) ∂velocityMeasure n) = 0 := by
  let N := Real.sqrt (2 * Real.pi * T) ^ (n + 1)
  have hN : N ≠ 0 := by dsimp [N]; positivity
  have he (ξ : Velocity n) : maxwellian N u T ξ = ∏ j, gaussianKernel T (ξ j - u j) := by
    rw [maxwellian_eq_gaussian_product, div_self hN, one_mul]
  have hi := maxwellian_centered_power_integrable N u hT i 2
  have h0 := (maxwellian_integrable N u hT).const_mul T
  have hz : (∫ ξ, ((ξ i - u i) ^ 2 - T) * maxwellian N u T ξ ∂velocityMeasure n) = 0 := by
    simp_rw [sub_mul]
    rw [integral_sub hi h0, maxwellian_centered_second N u hT i, integral_const_mul]
    change N * T - T * density (maxwellian N u T) = 0
    rw [maxwellian_mass N u hT]
    ring
  simpa only [he] using hz

namespace CompactMaxwellianPath
variable {n : ℕ} (p : CompactMaxwellianPath n)

def varianceFlightSource (i : Fin (n + 1)) (x s : ℝ) (ξ : Velocity n) : ℝ :=
  (ξ i ^ 2 - p.temp (x - ξ 0 * s)) * p.source (x - ξ 0 * s) ξ

def varianceFlightMajorant (ξ : Velocity n) : ℝ :=
  (velocityWeight ξ + p.temperatureCeiling) * p.envelope ξ

theorem varianceFlightMajorant_integrable : Integrable p.varianceFlightMajorant (velocityMeasure n) := by
  convert p.weighted_envelope_integrable.add (p.envelope_integrable.const_mul p.temperatureCeiling) using 1
  funext ξ
  simp only [varianceFlightMajorant, Pi.add_apply, add_mul]

theorem varianceFlightSource_bound (i : Fin (n + 1)) (x s : ℝ) (ξ : Velocity n) :
    |p.varianceFlightSource i x s ξ| ≤ p.varianceFlightMajorant ξ := by
  unfold varianceFlightSource varianceFlightMajorant
  rw [abs_mul]
  apply mul_le_mul _ (p.abs_source_le_envelope _ _) (abs_nonneg _) _
  · calc
      |ξ i ^ 2 - p.temp (x - ξ 0 * s)| ≤ |ξ i ^ 2| + |p.temp (x - ξ 0 * s)| := abs_sub _ _
      _ ≤ velocityWeight ξ + p.temperatureCeiling := by
        rw [abs_of_nonneg (sq_nonneg _), abs_of_pos (p.temp_pos _)]
        exact add_le_add ((coordinate_square_le_squaredSpeed ξ i).trans (squaredSpeed_le_velocityWeight ξ)) (p.temp_le _)
  · positivity [velocityWeight_ge_one ξ, p.temperatureCeiling_pos]

theorem continuous_varianceFlightSource (i : Fin (n + 1)) (x : ℝ) :
    Continuous (fun z : Velocity n × ℝ => p.varianceFlightSource i x z.2 z.1) := by
  have ht : Continuous (fun z : Velocity n × ℝ => x - z.1 0 * z.2) := by fun_prop
  exact ((((continuous_apply i).comp continuous_fst).pow 2).sub (p.continuous_temp.comp ht)).mul
    (p.continuous_source.comp (ht.prodMk continuous_fst))

theorem varianceFlightSource_integrable (i : Fin (n + 1)) (x s : ℝ) :
    Integrable (p.varianceFlightSource i x s) (velocityMeasure n) := by
  apply p.varianceFlightMajorant_integrable.mono'
    (((p.continuous_varianceFlightSource i x).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
  exact Eventually.of_forall fun ξ => p.varianceFlightSource_bound i x s ξ

/-- After fixing normal velocity, the transverse Gaussian variance is
exactly the source temperature. All Fubini integrability is proved. -/
theorem varianceFlightSource_integral_zero (i : Fin (n + 1)) (hi : i ≠ 0)
    (hmean : ∀ y, p.mean y i = 0) (x s : ℝ) :
    (∫ ξ, p.varianceFlightSource i x s ξ ∂velocityMeasure n) = 0 := by
  cases n with
  | zero => exact (hi (by apply Fin.ext; omega)).elim
  | succ n =>
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) 0).symm
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => (volume : Measure ℝ)) 0).symm
    have hint := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr
      (p.varianceFlightSource_integrable j.succ x s)
    unfold velocityMeasure
    rw [← hmp.integral_comp']
    change (∫ z, (p.varianceFlightSource j.succ x s ∘
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) 0).symm) z
        ∂volume.prod (Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) = 0
    rw [integral_prod _ hint]
    apply integral_eq_zero_of_ae
    apply Eventually.of_forall
    intro v
    have he (ξ : Velocity n) : p.varianceFlightSource j.succ x s (e (v, ξ)) =
        (p.rho (x - v * s) / Real.sqrt (2 * Real.pi * p.temp (x - v * s)) ^ (n + 2) *
          gaussianKernel (p.temp (x - v * s)) (v - p.mean (x - v * s) 0)) *
        ((ξ j ^ 2 - p.temp (x - v * s)) *
          ∏ k, gaussianKernel (p.temp (x - v * s)) (ξ k - p.mean (x - v * s) k.succ)) := by
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.insertNth_zero, Equiv.coe_fn_mk, varianceFlightSource, source,
        maxwellian_eq_gaussian_product, Fin.cons_zero, Fin.cons_succ, cast_eq,
        Fin.prod_univ_succ]
      ring
    change (∫ ξ : Velocity n, p.varianceFlightSource j.succ x s (e (v, ξ)) ∂velocityMeasure n) = 0
    simp_rw [he]
    rw [integral_const_mul]
    have hz := centered_variance_gaussian_product_integral
      (fun k => p.mean (x - v * s) k.succ) (p.temp_pos (x - v * s)) j
    simp only [hmean, sub_zero] at hz
    rw [hz, mul_zero]

theorem varianceFlight_integrable (i : Fin (n + 1)) (x : ℝ) :
    Integrable (fun z : Velocity n × ℝ => Real.exp (-z.2) * p.varianceFlightSource i x z.2 z.1)
      ((velocityMeasure n).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  apply (p.varianceFlightMajorant_integrable.mul_prod (integrableOn_exp_neg_Ioi 0)).mono'
    (((Real.continuous_exp.comp continuous_snd.neg).mul (p.continuous_varianceFlightSource i x)).aestronglyMeasurable)
  exact Eventually.of_forall fun z => by
    change |Real.exp (-z.2) * p.varianceFlightSource i x z.2 z.1| ≤ p.varianceFlightMajorant z.1 * Real.exp (-z.2)
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm (p.varianceFlightMajorant z.1)]
    exact mul_le_mul_of_nonneg_left (p.varianceFlightSource_bound i x z.2 z.1) (Real.exp_pos _).le

theorem varianceFlight_integral_zero (i : Fin (n + 1)) (hi : i ≠ 0)
    (hmean : ∀ y, p.mean y i = 0) (x : ℝ) :
    (∫ ξ, (∫ s in Ioi (0 : ℝ), Real.exp (-s) * p.varianceFlightSource i x s ξ) ∂velocityMeasure n) = 0 := by
  let : SigmaFinite (velocityMeasure n) := by unfold velocityMeasure; infer_instance
  rw [integral_integral_swap (p.varianceFlight_integrable i x)]
  simp_rw [integral_const_mul, p.varianceFlightSource_integral_zero i hi hmean, mul_zero]
  exact integral_zero _ _

theorem varianceFlight_integral_inner (i : Fin (n + 1)) (x : ℝ) (ξ : Velocity n) :
    (∫ s in Ioi (0 : ℝ), Real.exp (-s) * p.varianceFlightSource i x s ξ) =
      ξ i ^ 2 * p.reconstruct x ξ - p.weightedReconstruct p.temp x ξ := by
  have h1 := (transportAverage_integrable (ξ 0) x (p.continuous_source_spatial ξ)
    (fun y => p.abs_source_le_envelope y ξ)).const_mul (ξ i ^ 2)
  have h2 := transportAverage_integrable (ξ 0) x (C := p.envelope ξ * p.temperatureCeiling)
    ((p.continuous_source_spatial ξ).mul p.continuous_temp)
    (fun y => by
      change |p.source y ξ * p.temp y| ≤ _
      rw [abs_mul, abs_of_pos (p.temp_pos y)]
      exact mul_le_mul (p.abs_source_le_envelope y ξ) (p.temp_le y) (p.temp_pos y).le (p.envelope_pos ξ).le)
  change IntegrableOn (fun s => Real.exp (-s) *
    (p.source (x - ξ 0 * s) ξ * p.temp (x - ξ 0 * s))) (Ioi 0) volume at h2
  have he : (fun s => Real.exp (-s) * p.varianceFlightSource i x s ξ) =
      fun s => ξ i ^ 2 * (Real.exp (-s) * p.source (x - ξ 0 * s) ξ) -
        Real.exp (-s) * (p.source (x - ξ 0 * s) ξ * p.temp (x - ξ 0 * s)) := by
    funext s
    unfold varianceFlightSource
    ring
  rw [he, integral_sub h1 h2, integral_const_mul]
  rfl

theorem transverse_second_moment_average (i : Fin (n + 1)) (hi : i ≠ 0)
    (hmean : ∀ y, p.mean y i = 0) (x : ℝ) :
    (∫ ξ, ξ i ^ 2 * p.reconstruct x ξ ∂velocityMeasure n) =
      p.characteristicAverage p.temp x := by
  have hz := p.varianceFlight_integral_zero i hi hmean x
  simp_rw [p.varianceFlight_integral_inner] at hz
  have hcoord : Integrable (fun ξ => ξ i ^ 2 * p.reconstruct x ξ) (velocityMeasure n) := by
    simpa only [sub_zero] using (p.reconstruct_finiteWeightedMass x).coordinate_second_integrable i 0
  have hw := p.weightedReconstruct_integrable p.continuous_temp
    (fun y => (abs_of_pos (p.temp_pos y)).trans_le (p.temp_le y)) x
  rw [integral_sub hcoord hw] at hz
  exact sub_eq_zero.mp hz

theorem IsShockMomentPath.transverse_second_moment {p : CompactMaxwellianPath n} {Ma : ℝ}
    (hp : p.IsShockMomentPath Ma) (i : Fin (n + 1)) (hi : i ≠ 0) (x : ℝ) :
    (∫ ξ, ξ i ^ 2 * p.reconstruct x ξ ∂velocityMeasure n) =
      p.characteristicAverage p.temp x :=
  p.transverse_second_moment_average i hi (fun y => congrFun (hp.transverse_mean_zero i hi) y) x

end CompactMaxwellianPath
end BGK

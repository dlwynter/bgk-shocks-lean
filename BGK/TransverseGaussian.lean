module

public import BGK.TransverseAveraging
public import BGK.NaturalKernelMoments
public import BGK.MomentOperator

/-! # Transverse Gaussian cancellation at a fixed flight time -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology

theorem centered_gaussian_product_integral {n : ℕ} (u : Velocity n) {T : ℝ}
    (hT : 0 < T) (i : Fin (n + 1)) :
    (∫ ξ, (ξ i - u i) * (∏ j, gaussianKernel T (ξ j - u j)) ∂velocityMeasure n) = 0 := by
  have hne : Real.sqrt (2 * Real.pi * T) ^ (n + 1) ≠ 0 := by positivity
  have he (ξ : Velocity n) : maxwellian (Real.sqrt (2 * Real.pi * T) ^ (n + 1)) u T ξ =
      ∏ j, gaussianKernel T (ξ j - u j) := by
    rw [maxwellian_eq_gaussian_product, div_self hne, one_mul]
  simpa only [he] using maxwellian_centered_first (Real.sqrt (2 * Real.pi * T) ^ (n + 1)) u hT i

namespace CompactMaxwellianPath

variable {n : ℕ} (p : CompactMaxwellianPath n)

theorem mean_coordinate_bound (i : Fin (n + 1)) (x : ℝ) :
    |p.mean x i| ≤ 1 + p.speedSquaredCeiling :=
  (abs_coordinate_le_one_add_squaredSpeed (p.mean x) i).trans (add_le_add le_rfl (p.speed_le x))

def centeredFlightSource (i : Fin (n + 1)) (x s : ℝ) (ξ : Velocity n) : ℝ :=
  (ξ i - p.mean (x - ξ 0 * s) i) * p.source (x - ξ 0 * s) ξ

def centeredFlightMajorant (i : Fin (n + 1)) (ξ : Velocity n) : ℝ :=
  (|ξ i| + (1 + p.speedSquaredCeiling)) * p.envelope ξ

theorem centeredFlightMajorant_integrable (i : Fin (n + 1)) :
    Integrable (p.centeredFlightMajorant i) (velocityMeasure n) := by
  have hh := (p.moment_envelope_integrable (.momentum i)).add
    (p.envelope_integrable.const_mul (1 + p.speedSquaredCeiling))
  convert hh using 1
  funext ξ
  simp only [centeredFlightMajorant, momentWeight, Pi.add_apply]
  ring

theorem centeredFlightSource_bound (i : Fin (n + 1)) (x s : ℝ) (ξ : Velocity n) :
    |p.centeredFlightSource i x s ξ| ≤ p.centeredFlightMajorant i ξ := by
  unfold centeredFlightSource centeredFlightMajorant
  rw [abs_mul]
  exact mul_le_mul ((abs_sub _ _).trans (add_le_add le_rfl (p.mean_coordinate_bound i _)))
    (p.abs_source_le_envelope _ _) (abs_nonneg _) (by positivity [p.speedSquaredCeiling_nonneg])

theorem continuous_centeredFlightSource (i : Fin (n + 1)) (x : ℝ) :
    Continuous (fun z : Velocity n × ℝ => p.centeredFlightSource i x z.2 z.1) := by
  have ht : Continuous (fun z : Velocity n × ℝ => x - z.1 0 * z.2) := by fun_prop
  exact (((continuous_apply i).comp continuous_fst).sub
    ((continuous_apply i).comp (p.continuous_mean.comp ht))).mul
      (p.continuous_source.comp (ht.prodMk continuous_fst))

theorem centeredFlightSource_integrable (i : Fin (n + 1)) (x s : ℝ) :
    Integrable (p.centeredFlightSource i x s) (velocityMeasure n) := by
  apply (p.centeredFlightMajorant_integrable i).mono'
    (((p.continuous_centeredFlightSource i x).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
  exact Eventually.of_forall fun ξ => p.centeredFlightSource_bound i x s ξ

/-- Integration in every transverse coordinate cancels its centered
Gaussian moment even though the state depends on the normal velocity. -/
theorem centeredFlightSource_integral_zero (i : Fin (n + 1)) (hi : i ≠ 0) (x s : ℝ) :
    (∫ ξ, p.centeredFlightSource i x s ξ ∂velocityMeasure n) = 0 := by
  cases n with
  | zero => exact (hi (by apply Fin.ext; omega)).elim
  | succ n =>
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) 0).symm
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => (volume : Measure ℝ)) 0).symm
    have hint := ((hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _))).mpr
      (p.centeredFlightSource_integrable j.succ x s)
    unfold velocityMeasure
    rw [← hmp.integral_comp']
    change (∫ z, (p.centeredFlightSource j.succ x s ∘
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) 0).symm) z
        ∂volume.prod (Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) = 0
    rw [integral_prod _ hint]
    apply integral_eq_zero_of_ae
    apply Eventually.of_forall
    intro v
    have he (ξ : Velocity n) : p.centeredFlightSource j.succ x s (e (v, ξ)) =
        (p.rho (x - v * s) / Real.sqrt (2 * Real.pi * p.temp (x - v * s)) ^ (n + 2) *
          gaussianKernel (p.temp (x - v * s)) (v - p.mean (x - v * s) 0)) *
        ((ξ j - p.mean (x - v * s) j.succ) *
          ∏ k, gaussianKernel (p.temp (x - v * s)) (ξ k - p.mean (x - v * s) k.succ)) := by
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.insertNth_zero, Equiv.coe_fn_mk, centeredFlightSource, source,
        maxwellian_eq_gaussian_product, Fin.cons_zero, Fin.cons_succ, cast_eq,
        Fin.prod_univ_succ]
      ring
    change (∫ ξ : Velocity n, p.centeredFlightSource j.succ x s (e (v, ξ)) ∂velocityMeasure n) = 0
    simp_rw [he]
    rw [integral_const_mul,
      centered_gaussian_product_integral (fun k => p.mean (x - v * s) k.succ) (p.temp_pos _) j,
      mul_zero]

end CompactMaxwellianPath

end BGK

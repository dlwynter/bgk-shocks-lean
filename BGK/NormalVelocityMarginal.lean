module

public import BGK.TransverseTemperatureAverage
public import BGK.GaussianBounds

/-! # Normal-velocity marginals and characteristic reconstruction -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

def normalVelocityMarginal {n : ℕ} (g : Velocity n → ℝ) (v : ℝ) : ℝ :=
  ∫ w : Fin n → ℝ, g (Fin.cons v w) ∂Measure.pi (fun _ => (volume : Measure ℝ))

theorem maxwellian_normal_marginal {n : ℕ} (ρ : ℝ) (u : Velocity n)
    {T : ℝ} (hT : 0 < T) (v : ℝ) :
    normalVelocityMarginal (maxwellian ρ u T) v =
      ρ / Real.sqrt (2 * Real.pi * T) * Real.exp (-(v - u 0) ^ 2 / (2 * T)) := by
  have he (w : Fin n → ℝ) : maxwellian ρ u T (Fin.cons v w) =
      (ρ / Real.sqrt (2 * Real.pi * T) ^ (n + 1) * Real.exp (-(v - u 0) ^ 2 / (2 * T))) *
        ∏ j, Real.exp (-(w j - u j.succ) ^ 2 / (2 * T)) := by
    rw [maxwellian_eq_product, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring
  have hp := integral_fintype_prod_eq_prod
    (μ := fun _ : Fin n => (volume : Measure ℝ))
    (fun (i : Fin n) (y : ℝ) => Real.exp (-(y - u i.succ) ^ 2 / (2 * T)))
  simp only [shifted_gaussian_integral, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
  unfold normalVelocityMarginal
  simp_rw [he]
  rw [integral_const_mul, hp, pow_succ]
  have hs : Real.sqrt (2 * Real.pi * T) ≠ 0 := by positivity
  field_simp

theorem normalVelocityMarginal_integrable {n : ℕ} {g : Velocity n → ℝ}
    (hg : Integrable g (velocityMeasure n)) : Integrable (normalVelocityMarginal g) := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0).symm
  have hi := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hg
  have he : (g ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm) =
      fun z : ℝ × (Fin n → ℝ) => g (Fin.cons z.1 z.2) := by
    funext z
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Fin.insertNth_zero, Equiv.coe_fn_mk, cast_eq]
  rw [he] at hi
  exact hi.integral_prod_left

/-- Integrate the slow strip in one velocity coordinate. This also holds
for arbitrary integrable representatives, without a positivity assumption. -/
theorem integral_slowVelocities_eq_marginal {n : ℕ} {g : Velocity n → ℝ}
    (hg : Integrable g (velocityMeasure n)) (ε : ℝ) :
    (∫ ξ in slowVelocities ε, g ξ ∂velocityMeasure n) =
      ∫ v in Ioo (-ε) ε, normalVelocityMarginal g v := by
  classical
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0).symm
  have hgi := hg.indicator (measurableSet_slowVelocities ε)
  have hi := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hgi
  rw [← integral_indicator (measurableSet_slowVelocities ε)]
  unfold velocityMeasure
  rw [← hmp.integral_comp']
  simp only [Function.comp_def] at hi
  rw [integral_prod _ hi, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro v
  by_cases hv : |v| < ε
  · have hv' : v ∈ Ioo (-ε) ε := abs_lt.mp hv
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Fin.insertNth_zero, Equiv.coe_fn_mk, cast_eq, normalVelocityMarginal]
    rw [indicator_of_mem hv']
    apply integral_congr_ae
    exact Eventually.of_forall fun w => indicator_of_mem (show Fin.cons v w ∈ slowVelocities ε from hv) g
  · have hv' : v ∉ Ioo (-ε) ε := fun h => hv (abs_lt.mpr h)
    rw [indicator_of_notMem hv']
    apply integral_eq_zero_of_ae
    apply Eventually.of_forall
    intro w
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Fin.insertNth_zero, Equiv.coe_fn_mk, cast_eq]
    exact indicator_of_notMem (show Fin.cons v w ∉ slowVelocities ε from hv) g

namespace CompactMaxwellianPath
variable {n : ℕ} (p : CompactMaxwellianPath n)

def transverseEnvelope (w : Fin n → ℝ) : ℝ :=
  p.envelopeCoefficient * ∏ j, Real.exp (-p.envelopeRate * w j ^ 2)

theorem transverseEnvelope_integrable :
    Integrable p.transverseEnvelope (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) :=
  (Integrable.fintype_prod (fun _ : Fin n => integrable_exp_neg_mul_sq p.envelopeRate_pos)).const_mul _

theorem envelope_cons_le (v : ℝ) (w : Fin n → ℝ) : p.envelope (Fin.cons v w) ≤ p.transverseEnvelope w := by
  have he : p.envelope (Fin.cons v w) = Real.exp (-p.envelopeRate * v ^ 2) * p.transverseEnvelope w := by
    unfold envelope transverseEnvelope squaredSpeed
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [mul_add, Real.exp_add, Finset.mul_sum, Real.exp_sum]
    ring
  rw [he]
  apply mul_le_of_le_one_left
  · unfold transverseEnvelope
    positivity [p.envelopeCoefficient_pos]
  · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.envelopeRate_pos.le) (sq_nonneg v))

def normalSource (x v : ℝ) : ℝ :=
  p.rho x / Real.sqrt (2 * Real.pi * p.temp x) * Real.exp (-(v - p.mean x 0) ^ 2 / (2 * p.temp x))

theorem normalSource_eq_marginal (x v : ℝ) :
    p.normalSource x v = normalVelocityMarginal (p.source x) v :=
  (maxwellian_normal_marginal (p.rho x) (p.mean x) (p.temp_pos x) v).symm

theorem normalFlight_integrable (x v : ℝ) :
    Integrable (fun z : (Fin n → ℝ) × ℝ => Real.exp (-z.2) * p.source (x - v * z.2) (Fin.cons v z.1))
      ((Measure.pi fun _ : Fin n => (volume : Measure ℝ)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hc : Continuous (fun z : (Fin n → ℝ) × ℝ => p.source (x - v * z.2) (Fin.cons v z.1)) := by
    have ht : Continuous (fun z : (Fin n → ℝ) × ℝ => x - v * z.2) := by fun_prop
    have hw : Continuous (fun z : (Fin n → ℝ) × ℝ => (Fin.cons v z.1 : Velocity n)) := by
      apply continuous_pi
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact continuous_const
      · simpa only [Fin.cons_succ, Function.comp_def] using
          ((continuous_apply j).comp (continuous_fst : Continuous (fun z : (Fin n → ℝ) × ℝ => z.1)))
    exact p.continuous_source.comp (ht.prodMk hw)
  apply (p.transverseEnvelope_integrable.mul_prod (integrableOn_exp_neg_Ioi 0)).mono'
    (((Real.continuous_exp.comp continuous_snd.neg).mul hc).aestronglyMeasurable)
  exact Eventually.of_forall fun z => by
    change |Real.exp (-z.2) * p.source (x - v * z.2) (Fin.cons v z.1)| ≤ p.transverseEnvelope z.1 * Real.exp (-z.2)
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm (p.transverseEnvelope z.1)]
    exact mul_le_mul_of_nonneg_left
      ((p.abs_source_le_envelope _ _).trans (p.envelope_cons_le v z.1)) (Real.exp_pos _).le

/-- The marginal of the actual full-velocity reconstruction is the
one-dimensional characteristic average of the Maxwellian marginal. -/
theorem normal_marginal_reconstruct (x v : ℝ) :
    normalVelocityMarginal (p.reconstruct x) v = transportAverage v (fun y => p.normalSource y v) x := by
  unfold normalVelocityMarginal reconstruct transportAverage exponentialAverage
  simp only [Fin.cons_zero]
  rw [integral_integral_swap (p.normalFlight_integrable x v)]
  simp only [integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun s => congrArg (fun r : ℝ => Real.exp (-s) * r)
    (p.normalSource_eq_marginal (x - v * s) v).symm

end CompactMaxwellianPath
end BGK

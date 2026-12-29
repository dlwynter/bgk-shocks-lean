module

public import BGK.CaptureEntropyBounds

/-! # Entropy differentiation for the actual BGK reconstruction

The logarithmic estimates used below are constructed from the physical
moment bounds. They justify the velocity integrals and differentiation;
no entropy integrability assumption is required at the shock interface.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology

def kineticEntropyFlux {n : ℕ} (f : Velocity n → ℝ) : ℝ :=
  ∫ ξ, ξ 0 * f ξ * Real.log (f ξ) ∂velocityMeasure n

def kineticDissipation {n : ℕ} (f M : Velocity n → ℝ) : ℝ :=
  ∫ ξ, entropyDissipationDensity (f ξ) (M ξ) ∂velocityMeasure n

namespace CompactMaxwellianPath

variable {n : ℕ} (p : CompactMaxwellianPath n)

structure EntropyControl where
  constant : ℝ
  constant_pos : 0 < constant
  reconstruct_pos : ∀ x ξ, 0 < p.reconstruct x ξ
  source_log_bound : ∀ x ξ, |Real.log (p.source x ξ)| ≤ constant * (1 + squaredSpeed ξ)
  reconstruct_log_bound : ∀ x ξ, |Real.log (p.reconstruct x ξ)| ≤ constant * (1 + squaredSpeed ξ)

def entropyControl {r : ℝ} (hr : 0 < r) (hfloor : ∀ x, r ≤ p.rho x) : p.EntropyControl :=
  let C := Classical.choose (p.exists_source_reconstruct_log_bound hr hfloor)
  let h := Classical.choose_spec (p.exists_source_reconstruct_log_bound hr hfloor)
  ⟨C, h.1, fun x ξ => (h.2 x ξ).1, fun x ξ => (h.2 x ξ).2.1,
    fun x ξ => (h.2 x ξ).2.2⟩

namespace EntropyControl

variable {p} (c : p.EntropyControl)
include c

theorem continuous_log_reconstruct :
    Continuous (fun z : ℝ × Velocity n => Real.log (p.reconstruct z.1 z.2)) :=
  p.continuous_reconstruct.log (fun z => (c.reconstruct_pos z.1 z.2).ne')

omit c in theorem continuous_log_source :
    Continuous (fun z : ℝ × Velocity n => Real.log (p.source z.1 z.2)) :=
  p.continuous_source.log (fun z => (p.source_pos z.1 z.2).ne')

theorem entropyFlux_integrable (x : ℝ) :
    Integrable (fun ξ => ξ 0 * p.reconstruct x ξ * Real.log (p.reconstruct x ξ))
      (velocityMeasure n) := by
  apply ((p.polynomial_envelope_integrable 2).const_mul c.constant).mono'
    (((continuous_apply 0).mul (p.continuous_reconstruct_velocity x)).mul
      (c.continuous_log_reconstruct.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  exact Eventually.of_forall fun ξ => by
    change |ξ 0 * p.reconstruct x ξ * Real.log (p.reconstruct x ξ)| ≤ _
    simp only [abs_mul]
    calc
      _ ≤ ((1 + squaredSpeed ξ) * p.envelope ξ) *
          (c.constant * (1 + squaredSpeed ξ)) :=
        mul_le_mul (mul_le_mul (abs_coordinate_le_one_add_squaredSpeed ξ 0)
          (p.abs_reconstruct_le_envelope x ξ) (abs_nonneg _) (by positivity [squaredSpeed_nonneg ξ]))
          (c.reconstruct_log_bound x ξ) (abs_nonneg _) (by positivity [p.envelope_pos ξ, squaredSpeed_nonneg ξ])
      _ = _ := by ring

theorem collision_log_bound (x : ℝ) (ξ : Velocity n) :
    |(p.source x ξ - p.reconstruct x ξ) * (1 + Real.log (p.reconstruct x ξ))| ≤
      (2 * (1 + c.constant)) * ((1 + squaredSpeed ξ) * p.envelope ξ) := by
  have hd : |p.source x ξ - p.reconstruct x ξ| ≤ 2 * p.envelope ξ := by
    exact (abs_sub _ _).trans (by linarith [p.abs_source_le_envelope x ξ, p.abs_reconstruct_le_envelope x ξ])
  have hl : |1 + Real.log (p.reconstruct x ξ)| ≤
      (1 + c.constant) * (1 + squaredSpeed ξ) := by
    apply (abs_add_le _ _).trans
    rw [abs_one]
    nlinarith [c.reconstruct_log_bound x ξ, squaredSpeed_nonneg ξ]
  rw [abs_mul]
  calc
    _ ≤ (2 * p.envelope ξ) * ((1 + c.constant) * (1 + squaredSpeed ξ)) :=
      mul_le_mul hd hl (abs_nonneg _) (by positivity [p.envelope_pos ξ])
    _ = _ := by ring

theorem collision_log_integrable (x : ℝ) :
    Integrable (fun ξ => (p.source x ξ - p.reconstruct x ξ) *
      (1 + Real.log (p.reconstruct x ξ))) (velocityMeasure n) := by
  apply ((p.polynomial_envelope_integrable 1).const_mul (2 * (1 + c.constant))).mono'
    (((p.continuous_source.comp (continuous_const.prodMk continuous_id)).sub
      (p.continuous_reconstruct_velocity x)).mul
      (continuous_const.add (c.continuous_log_reconstruct.comp
        (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
  exact Eventually.of_forall fun ξ => by
    change |(p.source x ξ - p.reconstruct x ξ) * (1 + Real.log (p.reconstruct x ξ))| ≤ _
    simpa only [pow_one] using c.collision_log_bound x ξ

theorem dissipation_bound (x : ℝ) (ξ : Velocity n) :
    |entropyDissipationDensity (p.reconstruct x ξ) (p.source x ξ)| ≤
      (4 * c.constant) * ((1 + squaredSpeed ξ) * p.envelope ξ) := by
  have hd : |p.reconstruct x ξ - p.source x ξ| ≤ 2 * p.envelope ξ := by
    exact (abs_sub _ _).trans (by linarith [p.abs_reconstruct_le_envelope x ξ, p.abs_source_le_envelope x ξ])
  have hl : |Real.log (p.reconstruct x ξ / p.source x ξ)| ≤
      2 * c.constant * (1 + squaredSpeed ξ) := by
    rw [Real.log_div (c.reconstruct_pos x ξ).ne' (p.source_pos x ξ).ne']
    exact (abs_sub _ _).trans (by linarith [c.reconstruct_log_bound x ξ, c.source_log_bound x ξ])
  rw [entropyDissipationDensity, abs_mul]
  calc
    _ ≤ (2 * p.envelope ξ) * (2 * c.constant * (1 + squaredSpeed ξ)) :=
      mul_le_mul hd hl (abs_nonneg _) (by positivity [p.envelope_pos ξ])
    _ = _ := by ring

theorem dissipation_integrable (x : ℝ) :
    Integrable (fun ξ => entropyDissipationDensity (p.reconstruct x ξ) (p.source x ξ))
      (velocityMeasure n) := by
  have hc : Continuous (fun ξ => entropyDissipationDensity (p.reconstruct x ξ) (p.source x ξ)) := by
    unfold entropyDissipationDensity
    have hr := p.continuous_reconstruct_velocity x
    have hs : Continuous (p.source x) := p.continuous_source.comp
      (continuous_const.prodMk continuous_id)
    exact (hr.sub hs).mul ((hr.div hs (fun ξ => (p.source_pos x ξ).ne')).log
      (fun ξ => (div_pos (c.reconstruct_pos x ξ) (p.source_pos x ξ)).ne'))
  apply ((p.polynomial_envelope_integrable 1).const_mul (4 * c.constant)).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall fun ξ => by
    change |entropyDissipationDensity (p.reconstruct x ξ) (p.source x ξ)| ≤ _
    simpa only [pow_one] using c.dissipation_bound x ξ

theorem dissipation_nonneg (x : ℝ) : 0 ≤ kineticDissipation (p.reconstruct x) (p.source x) :=
  integral_nonneg (fun ξ => entropy_dissipation_nonneg (c.reconstruct_pos x ξ) (p.source_pos x ξ))

theorem dissipation_eq_zero_iff (x : ℝ) :
    kineticDissipation (p.reconstruct x) (p.source x) = 0 ↔
      p.reconstruct x =ᵐ[velocityMeasure n] p.source x :=
  zero_dissipation_iff _ _ _ (Eventually.of_forall (c.reconstruct_pos x))
    (Eventually.of_forall (p.source_pos x)) (c.dissipation_integrable x)

theorem hasDerivAt_entropyFlux_integral (x : ℝ) :
    HasDerivAt (fun y => kineticEntropyFlux (p.reconstruct y))
      (∫ ξ, (p.source x ξ - p.reconstruct x ξ) *
        (1 + Real.log (p.reconstruct x ξ)) ∂velocityMeasure n) x := by
  let F : ℝ → Velocity n → ℝ := fun y ξ => ξ 0 * p.reconstruct y ξ * Real.log (p.reconstruct y ξ)
  let F' : ℝ → Velocity n → ℝ := fun y ξ =>
    (p.source y ξ - p.reconstruct y ξ) * (1 + Real.log (p.reconstruct y ξ))
  have hd : ∀ᵐ ξ ∂velocityMeasure n, ∀ y ∈ (univ : Set ℝ),
      HasDerivAt (fun t => F t ξ) (F' y ξ) y := by
    filter_upwards [Measure.ae_eval_ne (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0 0] with ξ hξ
    intro y _
    have h := p.hasDerivAt_reconstruct y ξ hξ
    convert (h.const_mul (ξ 0)).mul (h.log (c.reconstruct_pos y ξ).ne') using 1
    dsimp [F']
    field_simp [(c.reconstruct_pos y ξ).ne', hξ]
    ring
  have hb : ∀ᵐ ξ ∂velocityMeasure n, ∀ y ∈ (univ : Set ℝ),
      ‖F' y ξ‖ ≤ (2 * (1 + c.constant)) * ((1 + squaredSpeed ξ) ^ 1 * p.envelope ξ) :=
    Eventually.of_forall fun ξ y _ => by simpa only [Real.norm_eq_abs, pow_one] using c.collision_log_bound y ξ
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (μ := velocityMeasure n)
    (F := F) (F' := F') (bound := fun ξ => (2 * (1 + c.constant)) *
      ((1 + squaredSpeed ξ) ^ 1 * p.envelope ξ)) Filter.univ_mem
    (Eventually.of_forall fun y => (c.entropyFlux_integrable y).aestronglyMeasurable)
    (c.entropyFlux_integrable x) (c.collision_log_integrable x).aestronglyMeasurable hb
    ((p.polynomial_envelope_integrable 1).const_mul (2 * (1 + c.constant))) hd).2

end EntropyControl

end CompactMaxwellianPath

end BGK

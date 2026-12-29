module

public import BGK.KineticReconstruction
public import BGK.DensityRange
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Strict averaging for the actual Maxwellian flight kernel

This is the maximum-principle part of transverse reduction. All flight and
velocity integrability and the strictness of the average are proved here.
Identifying each transverse mean with a fixed point of this averaging
operator requires the separate transverse Gaussian moment/Fubini calculation.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology

namespace CompactMaxwellianPath

variable {n : ℕ} (p : CompactMaxwellianPath n)

def weightedReconstruct (q : ℝ → ℝ) (x : ℝ) (ξ : Velocity n) : ℝ :=
  transportAverage (ξ 0) (fun y => p.source y ξ * q y) x

def characteristicAverage (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ ξ, p.weightedReconstruct q x ξ ∂velocityMeasure n

theorem abs_weightedReconstruct_le {q : ℝ → ℝ} {C : ℝ}
    (hq : Continuous q) (hC : ∀ y, |q y| ≤ C) (x : ℝ) (ξ : Velocity n) :
    |p.weightedReconstruct q x ξ| ≤ p.envelope ξ * C := by
  apply abs_transportAverage_le _ _ ((p.continuous_source_spatial ξ).mul hq)
  intro y
  simp only [Pi.mul_apply]
  rw [abs_mul]
  exact mul_le_mul (p.abs_source_le_envelope y ξ) (hC y) (abs_nonneg _) (p.envelope_pos ξ).le

theorem continuous_weightedReconstruct {q : ℝ → ℝ} {C : ℝ}
    (hq : Continuous q) (hC : ∀ y, |q y| ≤ C) :
    Continuous (fun z : ℝ × Velocity n => p.weightedReconstruct q z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_exponentialAverage (C := p.envelopeCoefficient * C)
  · intro w
    exact ((p.continuous_source_spatial w.2).mul hq).comp
      (continuous_const.sub (continuous_const.mul continuous_id))
  · intro w s
    rw [abs_mul]
    exact mul_le_mul ((p.abs_source_le_envelope _ _).trans (p.envelope_le_coefficient _))
      (hC _) (abs_nonneg _) p.envelopeCoefficient_pos.le
  · intro s
    have ht : Continuous (fun w : ℝ × Velocity n => w.1 - w.2 0 * s) := by fun_prop
    exact ((p.continuous_source.comp (ht.prodMk continuous_snd)).mul (hq.comp ht)).continuousAt

theorem weightedReconstruct_integrable {q : ℝ → ℝ} {C : ℝ}
    (hq : Continuous q) (hC : ∀ y, |q y| ≤ C) (x : ℝ) :
    Integrable (p.weightedReconstruct q x) (velocityMeasure n) := by
  apply (p.envelope_integrable.mul_const C).mono'
    (((p.continuous_weightedReconstruct hq hC).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  exact Eventually.of_forall fun ξ => p.abs_weightedReconstruct_le hq hC x ξ

theorem weightedReconstruct_nonneg {q : ℝ → ℝ} (hq : ∀ y, 0 ≤ q y) (x : ℝ) (ξ : Velocity n) :
    0 ≤ p.weightedReconstruct q x ξ :=
  transportAverage_nonneg _ _ (fun y => mul_nonneg (p.source_pos y ξ).le (hq y))

/-- A nonnegative continuous function whose average vanishes at even one
spatial point is identically zero. Strictness follows from the actual
positive Maxwellian kernel and positive Lebesgue measure of open sets. -/
theorem characteristicAverage_eq_zero {q : ℝ → ℝ} {C : ℝ}
    (hq : Continuous q) (hC : ∀ y, |q y| ≤ C) (hpos : ∀ y, 0 ≤ q y)
    {x : ℝ} (hz : p.characteristicAverage q x = 0) : q = 0 := by
  let : Measure.IsOpenPosMeasure (velocityMeasure n) := by unfold velocityMeasure; infer_instance
  have hae : p.weightedReconstruct q x =ᵐ[velocityMeasure n] 0 :=
    (integral_eq_zero_iff_of_nonneg (p.weightedReconstruct_nonneg hpos x)
      (p.weightedReconstruct_integrable hq hC x)).mp hz
  have hout : p.weightedReconstruct q x = 0 := Measure.eq_of_ae_eq hae
    ((p.continuous_weightedReconstruct hq hC).comp (continuous_const.prodMk continuous_id)) continuous_const
  funext y
  let ξ : Velocity n := normalMean n (x - y)
  let F := fun s : ℝ => Real.exp (-s) * (p.source (x - ξ 0 * s) ξ * q (x - ξ 0 * s))
  have hF : Continuous F :=
    (Real.continuous_exp.comp continuous_neg).mul
      (((p.continuous_source_spatial ξ).mul hq).comp
        (continuous_const.sub (continuous_const.mul continuous_id)))
  have hi : IntegrableOn F (Ioi (0 : ℝ)) := by
    apply transportAverage_integrable _ _ (C := p.envelope ξ * C) ((p.continuous_source_spatial ξ).mul hq)
    intro z
    simp only [Pi.mul_apply]
    rw [abs_mul]
    exact mul_le_mul (p.abs_source_le_envelope z ξ) (hC z) (abs_nonneg _) (p.envelope_pos ξ).le
  have hFi : (∫ s in Ioi (0 : ℝ), F s) = 0 := congrFun hout ξ
  have hnonneg (s : ℝ) : 0 ≤ F s :=
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (p.source_pos _ _).le (hpos _))
  have hzero := (integral_eq_zero_iff_of_nonneg hnonneg hi).mp hFi
  have hon : EqOn F 0 (Ioi (0 : ℝ)) := Measure.eqOn_of_ae_eq hzero hF.continuousOn
    continuous_const.continuousOn (by simp only [interior_Ioi]; exact subset_closure)
  have h1 := hon (by norm_num : (1 : ℝ) ∈ Ioi (0 : ℝ))
  have hv : ξ 0 = x - y := by simp [ξ, normalMean]
  change Real.exp (-1) * (p.source (x - ξ 0 * 1) ξ * q (x - ξ 0 * 1)) = 0 at h1
  rw [hv, mul_one, sub_sub_cancel] at h1
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (Real.exp_pos _).ne')).resolve_left (p.source_pos _ _).ne'

theorem weightedReconstruct_const (c x : ℝ) (ξ : Velocity n) :
    p.weightedReconstruct (fun _ => c) x ξ = c * p.reconstruct x ξ := by
  unfold weightedReconstruct reconstruct transportAverage exponentialAverage
  simp_rw [mul_comm (p.source _ ξ) c, mul_left_comm (Real.exp _) c]
  exact integral_const_mul c _

theorem characteristicAverage_const (c x : ℝ) :
    p.characteristicAverage (fun _ => c) x = c * density (p.reconstruct x) := by
  unfold characteristicAverage density
  simp_rw [weightedReconstruct_const]
  exact integral_const_mul c _

theorem characteristicAverage_sub {q r : ℝ → ℝ} {C D : ℝ}
    (hq : Continuous q) (hC : ∀ y, |q y| ≤ C) (hr : Continuous r) (hD : ∀ y, |r y| ≤ D) (x : ℝ) :
    p.characteristicAverage (fun y => q y - r y) x = p.characteristicAverage q x - p.characteristicAverage r x := by
  have hinner (ξ : Velocity n) : p.weightedReconstruct (fun y => q y - r y) x ξ =
      p.weightedReconstruct q x ξ - p.weightedReconstruct r x ξ := by
    unfold weightedReconstruct transportAverage exponentialAverage
    simp_rw [mul_sub]
    exact integral_sub
      (transportAverage_integrable _ _ (C := p.envelope ξ * C) ((p.continuous_source_spatial ξ).mul hq)
        (fun y => by simp only [Pi.mul_apply]; rw [abs_mul]; exact mul_le_mul (p.abs_source_le_envelope y ξ) (hC y) (abs_nonneg _) (p.envelope_pos ξ).le))
      (transportAverage_integrable _ _ (C := p.envelope ξ * D) ((p.continuous_source_spatial ξ).mul hr)
        (fun y => by simp only [Pi.mul_apply]; rw [abs_mul]; exact mul_le_mul (p.abs_source_le_envelope y ξ) (hD y) (abs_nonneg _) (p.envelope_pos ξ).le))
  unfold characteristicAverage
  simp_rw [hinner]
  exact integral_sub (p.weightedReconstruct_integrable hq hC x) (p.weightedReconstruct_integrable hr hD x)

theorem characteristicAverage_neg (q : ℝ → ℝ) (x : ℝ) :
    p.characteristicAverage (fun y => -q y) x = -p.characteristicAverage q x := by
  unfold characteristicAverage weightedReconstruct transportAverage exponentialAverage
  simp only [mul_neg, integral_neg]

theorem characteristicAverage_maximum {q : ℝ → ℝ} {C x : ℝ}
    (hq : Continuous q) (hC : ∀ y, |q y| ≤ C) (hmax : ∀ y, q y ≤ q x)
    (hfix : p.characteristicAverage q x = density (p.reconstruct x) * q x) :
    ∀ y, q y = q x := by
  have hz : p.characteristicAverage (fun y => q x - q y) x = 0 := by
    rw [p.characteristicAverage_sub continuous_const (fun _ => le_rfl) hq hC,
      p.characteristicAverage_const, hfix]
    ring
  have he := p.characteristicAverage_eq_zero (continuous_const.sub hq)
    (fun y => (abs_sub _ _).trans (add_le_add le_rfl (hC y)))
    (fun y => sub_nonneg.mpr (hmax y)) hz
  intro y
  have hy := congrFun he y
  exact (sub_eq_zero.mp hy).symm

/-- A continuous fixed point of the normalized Maxwellian flight average
with zero limits at both ends must vanish identically. The boundedness
needed by all integrations is derived from those limits. -/
theorem characteristicAverage_fixed_point_zero {q : ℝ → ℝ}
    (hq : Continuous q) (hm : Tendsto q atBot (𝓝 0)) (hp : Tendsto q atTop (𝓝 0))
    (hfix : ∀ x, p.characteristicAverage q x = density (p.reconstruct x) * q x) : q = 0 := by
  have hnonpos : ∀ {g : ℝ → ℝ}, Continuous g → Tendsto g atBot (𝓝 0) → Tendsto g atTop (𝓝 0) →
      (∀ x, p.characteristicAverage g x = density (p.reconstruct x) * g x) → ∀ x, g x ≤ 0 := by
    intro g hg hgm hgp hgf x
    by_contra hneg
    have hx : 0 < g x := lt_of_not_ge hneg
    obtain ⟨a, ha⟩ := maximum_attained_above_two_limits hg hgm hgp hx hx
    obtain ⟨C, hC⟩ := bounded_above_of_two_limits hg.abs hgm.abs hgp.abs
    have hc := p.characteristicAverage_maximum hg hC ha (hgf a)
    have he : g = fun _ => g a := funext hc
    rw [he] at hgp
    have hzero : g a = 0 := tendsto_nhds_unique tendsto_const_nhds hgp
    linarith [ha x]
  funext x
  have h1 := hnonpos hq hm hp hfix x
  have h2 : -q x ≤ 0 := hnonpos (g := fun y => -q y) hq.neg (by simpa using hm.neg) (by simpa using hp.neg)
    (fun y => by rw [p.characteristicAverage_neg, hfix y]; ring) x
  change q x = 0
  linarith

end CompactMaxwellianPath

end BGK

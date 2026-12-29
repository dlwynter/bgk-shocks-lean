module

public import BGK.WeightedInverseScaling
public import BGK.WeightedInverseHigher
public import BGK.FourierWeightedIntegrability

/-! # Polynomial weights under angular inverse-kernel normalization -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter
open scoped Topology ENNReal

theorem angularInverseKernel_weighted_integrable {g : ℝ → ℂ}
    (hg0 : Integrable g) (q : ℕ)
    (hg : Integrable (fun x => (1 + |x|) ^ q • g x)) :
    Integrable (fun x => (1 + |x|) ^ q • angularInverseKernel g x) := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  have ha (x : ℝ) : |(1 + |x|) ^ q| = (1 + |x|) ^ q := abs_of_nonneg (by positivity)
  have hgNorm : Integrable (fun x => ‖g x‖ * (1 + |x|) ^ q) := by
    simpa only [norm_smul, Real.norm_eq_abs, ha, mul_comm]
      using hg.norm
  have hmajor := ((hgNorm.comp_div hc.ne').comp_neg).const_mul (c⁻¹ * (1 + c) ^ q)
  have hmeas : AEStronglyMeasurable (fun x => (1 + |x|) ^ q • angularInverseKernel g x) volume :=
    (by fun_prop : Continuous (fun x : ℝ => (1 + |x|) ^ q)).aestronglyMeasurable.smul
      (integrable_angularInverseKernel hg0).aestronglyMeasurable
  apply hmajor.mono' hmeas
  filter_upwards [] with x
  have hweight : 1 + |x| ≤ (1 + c) * (1 + |-x / c|) := by
    have he : c * |-x / c| = |x| := by
      rw [abs_div, abs_neg, abs_of_pos hc]
      field_simp
    nlinarith [abs_nonneg (-x / c)]
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |x|) hweight q
  rw [mul_pow] at hp
  change ‖(1 + |x|) ^ q • (c⁻¹ • g (-x / c))‖ ≤
    c⁻¹ * (1 + c) ^ q * (‖g (-x / c)‖ * (1 + |-x / c|) ^ q)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (by positivity) q), abs_of_pos (inv_pos.mpr hc)]
  calc
    _ ≤ ((1 + c) ^ q * (1 + |-x / c|) ^ q) * (c⁻¹ * ‖g (-x / c)‖) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by ring

/-- Every polynomial moment of the actual inverse correction's Fourier representative is
integrable. The full derivative family and every Gaussian estimate have been discharged. -/
theorem sonicInverseFourierEntry_weighted_integrable {n : ℕ} (η : NaturalState n)
    (hc : 0 < η.2.2) (a : CollisionCoefficients n) (i : CollisionIndex n) (q : ℕ) :
    Integrable (fun x => (1 + |x|) ^ q • sonicInverseFourierEntry η hc a i x) := by
  apply integrable_all_weighted_fourier_of_all_l2
    (fun q k => sonicInverseAllJet η hc q k a i)
    (fun q => sonicInverseAllJet_entry_memLp_two η hc q a i)
    (fun q k => hasDerivAt_sonicInverseAllJet_entry η hc q a i k)
    (sonicInverseFourierEntry η hc a i)
  simpa only [sonicInverseAllJet_zero] using sonicInverseFourierEntry_spec η hc a i

/-- The actual spatial inverse density belongs to every polynomially weighted `L1` space. -/
theorem sonicInverseKernelEntry_weighted_integrable {n : ℕ} (η : NaturalState n)
    (hc : 0 < η.2.2) (a : CollisionCoefficients n) (i : CollisionIndex n) (q : ℕ) :
    Integrable (fun x => (1 + |x|) ^ q • sonicInverseKernelEntry η hc a i x) :=
  angularInverseKernel_weighted_integrable (sonicInverseFourierEntry_integrable η hc a i) q
    (sonicInverseFourierEntry_weighted_integrable η hc a i q)

theorem sonicInverseKernelEntry_weighted_norm_integrable {n : ℕ} (η : NaturalState n)
    (hc : 0 < η.2.2) (a : CollisionCoefficients n) (i : CollisionIndex n) (q : ℕ) :
    Integrable (fun x => ‖sonicInverseKernelEntry η hc a i x‖ * (1 + |x|) ^ q) := by
  have ha (x : ℝ) : |(1 + |x|) ^ q| = (1 + |x|) ^ q := abs_of_nonneg (by positivity)
  simpa only [norm_smul, Real.norm_eq_abs, ha, mul_comm] using
    (sonicInverseKernelEntry_weighted_integrable η hc a i q).norm

end BGK

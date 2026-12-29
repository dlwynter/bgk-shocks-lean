module

public import BGK.WeakPeakDissipation
public import BGK.CaptureEquilibriumEntropy

/-! # A common density bound for all sufficiently weak admissible shocks -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

theorem integral_ge_constant_on_Icc {D : ℝ → ℝ} (hi : Integrable D)
    (hn : ∀ x, 0 ≤ D x) {l r C : ℝ} (hlr : l ≤ r)
    (h : ∀ x ∈ Icc l r, C ≤ D x) : (r - l) * C ≤ ∫ x, D x := by
  calc
    _ = ∫ _x in Icc l r, C := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le hlr, smul_eq_mul]
    _ ≤ ∫ x in Icc l r, D x := setIntegral_mono_on continuous_const.integrableOn_Icc
      hi.integrableOn measurableSet_Icc h
    _ ≤ _ := setIntegral_le_integral hi (Eventually.of_forall hn)

def weakPeakBudgetConstant (n : ℕ) : ℝ :=
  weakPeakDissipationConstant * densityPeakFraction / (8 * slowMarginalConstant n)

theorem weakPeakBudgetConstant_pos (n : ℕ) : 0 < weakPeakBudgetConstant n := by
  unfold weakPeakBudgetConstant
  positivity [weakPeakDissipationConstant_pos, densityPeakFraction_pos, slowMarginalConstant_pos n]

theorem densityPeakWidth_dissipation_product (n : ℕ) {H : ℝ} (hH : 0 < H) :
    densityPeakWidth n H * (weakPeakDissipationConstant * densityPeakFraction * H / weakPeakTailRadius H) =
      weakPeakBudgetConstant n * weakPeakTailRadius H := by
  have hs : Real.sqrt H ≠ 0 := (Real.sqrt_pos.mpr hH).ne'
  have hr : weakPeakTailRadius H ≠ 0 := (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hH)).ne'
  have he : H / (Real.sqrt H * weakPeakTailRadius H) = weakPeakTailRadius H := by
    apply (div_eq_iff (mul_ne_zero hs hr)).mpr
    calc
      H = Real.sqrt H ^ 2 := (Real.sq_sqrt hH.le).symm
      _ = weakPeakTailRadius H * (Real.sqrt H * weakPeakTailRadius H) := by
        rw [← weakPeakTailRadius_sq H]
        ring
  calc
    _ = weakPeakBudgetConstant n * (H / (Real.sqrt H * weakPeakTailRadius H)) := by
      unfold densityPeakWidth weakPeakBudgetConstant
      field_simp
    _ = _ := by rw [he]

/-- A large density peak forces a growing total entropy budget. This is a
statement about every admissible weak-Mach profile, not a trial-path estimate. -/
theorem AdmissibleProfile.weak_peak_budget_lower_bound {n : ℕ} {Ma : ℝ}
    {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f)
    (hMa : 1 < Ma) (hMa2 : Ma ≤ 2) (hcut : WeakPeakCutoff n (peakDensity f))
    (hlarge : gasDimension n + 1 < peakDensity f) :
    weakPeakBudgetConstant n * weakPeakTailRadius (peakDensity f) ≤ shockEntropyBudget n Ma := by
  let H := peakDensity f
  let ε := densityPeakWidth n H
  let C := weakPeakDissipationConstant * densityPeakFraction * H / weakPeakTailRadius H
  have hH := hf.peakDensity_pos hMa
  have hε := (densityPeakWidth_pos n hH).le
  have hR : 0 < weakPeakTailRadius H := lt_of_lt_of_le zero_lt_one hcut.radius_one
  have hcost (x : ℝ) (hx : densityPeakFraction * H ≤ density (f x)) :
      C ≤ kineticDissipation (f x) (maxwellianSource f x) := by
    apply le_trans _ (hf.weak_peak_dissipation hMa hMa2 hcut (hf.density_le_peak hMa) x hx)
    dsimp only [C]
    rw [mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx weakPeakDissipationConstant_pos.le) hR.le
  obtain ⟨a, _, hside⟩ := hf.exists_density_peak_interval hMa hlarge
  have hi := hf.dissipation_spatial_integrable hMa
  have hn := fun x => (hf.entropy_identity hMa x).2.1
  have hbudget : ε * C ≤ ∫ x, kineticDissipation (f x) (maxwellianSource f x) := by
    rcases hside with hright | hleft
    · have hh := integral_ge_constant_on_Icc hi hn (l := a) (r := a + ε) (by linarith)
        (C := C) (fun x hx => hcost x (by
          have ht : x - a ∈ Icc 0 ε := ⟨by linarith [hx.1], by linarith [hx.2]⟩
          simpa only [add_sub_cancel, densityPeakFraction, H] using hright (x - a) ht))
      simpa only [add_sub_cancel_left] using hh
    · have hh := integral_ge_constant_on_Icc hi hn (l := a - ε) (r := a) (by linarith)
        (C := C) (fun x hx => hcost x (by
          have ht : a - x ∈ Icc 0 ε := ⟨by linarith [hx.2], by linarith [hx.1]⟩
          simpa only [sub_sub_cancel, densityPeakFraction, H] using hleft (a - x) ht))
      simpa only [sub_sub_cancel] using hh
  rw [hf.explicit_entropy_budget hMa] at hbudget
  simpa only [ε, C, H, densityPeakWidth_dissipation_product n hH] using hbudget

theorem exists_density_bound_of_small_budget (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Ma : ℝ, 1 < Ma → Ma ≤ 2 →
      ∀ f : ℝ → Velocity n → ℝ, AdmissibleProfile n Ma f → shockEntropyBudget n Ma ≤ 1 →
        ∀ x, density (f x) ≤ C := by
  have hg := (weakPeakTailRadius_tendsto.const_mul_atTop (weakPeakBudgetConstant_pos n)).eventually
    (eventually_gt_atTop (1 : ℝ))
  have he : ∀ᶠ H : ℝ in atTop,
      WeakPeakCutoff n H ∧ gasDimension n + 1 < H ∧ 1 < weakPeakBudgetConstant n * weakPeakTailRadius H :=
    (eventually_weakPeakCutoff n).and ((eventually_gt_atTop (gasDimension n + 1)).and hg)
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.mp he
  refine ⟨max 1 H₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun Ma hMa hMa2 f hf hbudget x => ?_⟩
  by_contra hx
  have hpeak : max 1 H₀ < peakDensity f := (lt_of_not_ge hx).trans_le (hf.density_le_peak hMa x)
  obtain ⟨hcut, hlarge, hcost⟩ := hH₀ (peakDensity f) ((le_max_right _ _).trans hpeak.le)
  have hb := hf.weak_peak_budget_lower_bound hMa hMa2 hcut hlarge
  linarith

/-- A nontrivial Mach interval and a common density ceiling for the full
unchanged admissible class. The small entropy budget is proved by continuity
at Mach one, and is not an extra hypothesis. -/
theorem exists_uniform_weak_density_bound (n : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ Ma : ℝ, 1 < Ma → Ma < 1 + δ →
      ∀ f : ℝ → Velocity n → ℝ, AdmissibleProfile n Ma f → ∀ x, density (f x) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := exists_density_bound_of_small_budget n
  have he := (shockEntropyBudget_tendsto_sonic n).eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨min δ 1, C, lt_min hδ zero_lt_one, hC, fun Ma hMa hMaδ f hf x => ?_⟩
  have hd : dist Ma 1 < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hMa)]
    linarith [min_le_left δ 1]
  exact hbound Ma hMa (by linarith [min_le_right δ 1]) f hf (hnear hd).le x

end BGK

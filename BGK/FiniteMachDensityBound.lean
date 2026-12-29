module

public import BGK.FiniteMachPeakDissipation

/-! # Uniform density ceilings on every finite Mach interval -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

def finiteMachPeakBudgetConstant (n : ℕ) (M : ℝ) : ℝ :=
  (finiteMachPeakDissipationConstant M) * densityPeakFraction / (8 * slowMarginalConstant n)

theorem finiteMachPeakBudgetConstant_pos (n : ℕ) (M : ℝ) : 0 < finiteMachPeakBudgetConstant n M := by
  unfold finiteMachPeakBudgetConstant
  positivity [(finiteMachPeakDissipationConstant_pos M), densityPeakFraction_pos, slowMarginalConstant_pos n]

theorem finiteMach_densityPeakWidth_dissipation_product (n : ℕ) (M : ℝ) {H : ℝ} (hH : 0 < H) :
    densityPeakWidth n H * ((finiteMachPeakDissipationConstant M) * densityPeakFraction * H / weakPeakTailRadius H) =
      finiteMachPeakBudgetConstant n M * weakPeakTailRadius H := by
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
    _ = finiteMachPeakBudgetConstant n M * (H / (Real.sqrt H * weakPeakTailRadius H)) := by
      unfold densityPeakWidth finiteMachPeakBudgetConstant
      field_simp
    _ = _ := by rw [he]

/-- A large density peak forces a growing total entropy budget. This is a
statement about every admissible bounded-Mach profile, not a trial-path estimate. -/
theorem AdmissibleProfile.finiteMach_peak_budget_lower_bound {n : ℕ} {Ma M : ℝ}
    {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f)
    (hMa : 1 < Ma) (hM : Ma ≤ M) (hcut : FiniteMachPeakCutoff n M (peakDensity f))
    (hlarge : gasDimension n + 1 < peakDensity f) :
    finiteMachPeakBudgetConstant n M * weakPeakTailRadius (peakDensity f) ≤ shockEntropyBudget n Ma := by
  let H := peakDensity f
  let ε := densityPeakWidth n H
  let C := (finiteMachPeakDissipationConstant M) * densityPeakFraction * H / weakPeakTailRadius H
  have hH := hf.peakDensity_pos hMa
  have hε := (densityPeakWidth_pos n hH).le
  have hR : 0 < weakPeakTailRadius H := lt_of_lt_of_le zero_lt_one hcut.radius_one
  have hcost (x : ℝ) (hx : densityPeakFraction * H ≤ density (f x)) :
      C ≤ kineticDissipation (f x) (maxwellianSource f x) := by
    apply le_trans _ (hf.finiteMach_peak_dissipation hMa hM hcut (hf.density_le_peak hMa) x hx)
    dsimp only [C]
    rw [mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (finiteMachPeakDissipationConstant_pos M).le) hR.le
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
  simpa only [ε, C, H, finiteMach_densityPeakWidth_dissipation_product n M hH] using hbudget

theorem exists_density_bound_of_finite_budget (n : ℕ) {M : ℝ} (hM : 1 < M) (S : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Ma : ℝ, 1 < Ma → Ma ≤ M →
      ∀ f : ℝ → Velocity n → ℝ, AdmissibleProfile n Ma f → shockEntropyBudget n Ma ≤ S →
        ∀ x, density (f x) ≤ C := by
  have hg := (weakPeakTailRadius_tendsto.const_mul_atTop (finiteMachPeakBudgetConstant_pos n M)).eventually
    (eventually_gt_atTop S)
  have he : ∀ᶠ H : ℝ in atTop,
      FiniteMachPeakCutoff n M H ∧ gasDimension n + 1 < H ∧ S < finiteMachPeakBudgetConstant n M * weakPeakTailRadius H :=
    (eventually_finiteMachPeakCutoff n hM).and ((eventually_gt_atTop (gasDimension n + 1)).and hg)
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.mp he
  refine ⟨max 1 H₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun Ma hMa hMbound f hf hbudget x => ?_⟩
  by_contra hx
  have hpeak : max 1 H₀ < peakDensity f := (lt_of_not_ge hx).trans_le (hf.density_le_peak hMa x)
  obtain ⟨hcut, hlarge, hcost⟩ := hH₀ (peakDensity f) ((le_max_right _ _).trans hpeak.le)
  have hb := hf.finiteMach_peak_budget_lower_bound hMa hMbound hcut hlarge
  linarith

/-- A common density ceiling for every admissible profile on an arbitrary
closed finite Mach interval above one. No small entropy budget is assumed. -/
theorem exists_uniform_finiteMach_density_bound (n : ℕ) {Ma₀ Ma₁ : ℝ}
    (hMa₀ : 1 < Ma₀) (horder : Ma₀ ≤ Ma₁) :
    ∃ H : ℝ, 0 < H ∧ ∀ Ma ∈ Icc Ma₀ Ma₁,
      ∀ f : ℝ → Velocity n → ℝ, AdmissibleProfile n Ma f → ∀ x, density (f x) ≤ H := by
  obtain ⟨S, hS⟩ := exists_finiteMach_entropy_budget_bound n hMa₀ (Ma₁ := Ma₁)
  obtain ⟨H, hH, hbound⟩ := exists_density_bound_of_finite_budget n (hMa₀.trans_le horder) S
  exact ⟨H, hH, fun Ma hMa f hf => hbound Ma (hMa₀.trans_le hMa.1) hMa.2 f hf (hS Ma hMa)⟩

end BGK

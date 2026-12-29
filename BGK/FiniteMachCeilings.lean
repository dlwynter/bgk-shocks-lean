module

public import BGK.WeakPhysicalBounds

/-! # Coarse state ceilings on every bounded Mach interval

These estimates apply to the original admissible class, without a density
ceiling or a temperature floor as input. Constants need not be sharp.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

theorem upstreamSpeed_le_two_mul (n : ℕ) {Ma M : ℝ}
    (hMa : 0 ≤ Ma) (hM : Ma ≤ M) : upstreamSpeed n Ma ≤ 2 * M := by
  have hd := gasDimension_ge_one n
  have hd0 : 0 < gasDimension n := by linarith
  have hs : Real.sqrt ((gasDimension n + 2) / gasDimension n) ≤ 2 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by norm_num, (div_le_iff₀ hd0).mpr ?_⟩
    nlinarith
  exact (mul_le_mul_of_nonneg_right hs hMa).trans
    (mul_le_mul_of_nonneg_left hM (by norm_num))

def finiteMachPressureBound (M : ℝ) : ℝ := 4 * M ^ 2 + 1
def finiteMachStateCeiling (M : ℝ) : ℝ := (2 * M + 1) ^ 2

theorem finiteMachPressureBound_pos (M : ℝ) : 0 < finiteMachPressureBound M := by
  unfold finiteMachPressureBound
  positivity

theorem finiteMachStateCeiling_pos {M : ℝ} (hM : 1 < M) : 0 < finiteMachStateCeiling M := by
  unfold finiteMachStateCeiling
  positivity

theorem momentumFlux_le_finiteMachPressureBound (n : ℕ) {Ma M : ℝ}
    (hMa : 1 < Ma) (hM : Ma ≤ M) :
    momentumFlux (upstreamSpeed n Ma) ≤ finiteMachPressureBound M := by
  have hm := upstreamSpeed_ge_one n hMa
  have hm' := upstreamSpeed_le_two_mul n (by linarith) hM
  unfold momentumFlux finiteMachPressureBound
  nlinarith

theorem flux_ratio_le_finiteMach (n : ℕ) {Ma M : ℝ}
    (hMa : 1 < Ma) (hM : Ma ≤ M) :
    momentumFlux (upstreamSpeed n Ma) / upstreamSpeed n Ma ≤ 2 * M + 1 := by
  have hm := upstreamSpeed_ge_one n hMa
  have hm' := upstreamSpeed_le_two_mul n (by linarith) hM
  have hm0 := (upstream_supersonic n hMa).1
  have hi : 1 / upstreamSpeed n Ma ≤ 1 := by
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hm
  have he : momentumFlux (upstreamSpeed n Ma) / upstreamSpeed n Ma =
      upstreamSpeed n Ma + 1 / upstreamSpeed n Ma := by
    unfold momentumFlux
    field_simp
  rw [he]
  linarith

theorem AdmissibleProfile.finiteMach_state_ceilings {n : ℕ} {Ma M : ℝ}
    {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f)
    (hMa : 1 < Ma) (hM : Ma ≤ M) :
    (∀ x, (1 : ℝ) / 2 ≤ density (f x)) ∧
    (∀ x, squaredSpeed (meanVelocity (f x)) ≤ finiteMachStateCeiling M) ∧
    (∀ x, temperature (f x) ≤ finiteMachStateCeiling M) := by
  have hm := upstreamSpeed_ge_one n hMa
  have hm0 := (upstream_supersonic n hMa).1
  have hratio := flux_ratio_le_finiteMach n hMa hM
  have hP : 0 < momentumFlux (upstreamSpeed n Ma) := by unfold momentumFlux; positivity
  have hratio0 : 0 ≤ momentumFlux (upstreamSpeed n Ma) / upstreamSpeed n Ma := (div_pos hP hm0).le
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · apply le_trans _ (hf.flux_density_lower_bound hMa x).le
    apply (le_div_iff₀ hP).mpr
    unfold momentumFlux
    nlinarith
  · have hu := (hf.normal_mean_upper_bound hMa x).le.trans hratio
    have hu0 := hf.normal_mean_pos hMa x
    have he : squaredSpeed (meanVelocity (f x)) = (meanVelocity (f x) 0) ^ 2 := by
      rw [hf.mean_eq_normalMean hMa x]
      simp [squaredSpeed, normalMean]
    rw [he]
    unfold finiteMachStateCeiling
    nlinarith
  · apply (hf.temperature_upper_bound hMa x).trans
    have he : momentumFlux (upstreamSpeed n Ma) ^ 2 / (4 * upstreamSpeed n Ma ^ 2) =
        (momentumFlux (upstreamSpeed n Ma) / upstreamSpeed n Ma) ^ 2 / 4 := by ring
    rw [he]
    unfold finiteMachStateCeiling
    nlinarith

theorem continuousAt_shockEntropyBudget {n : ℕ} {Ma : ℝ} (hMa : 1 < Ma) :
    ContinuousAt (shockEntropyBudget n) Ma := by
  have hm : Continuous (upstreamSpeed n) := by unfold upstreamSpeed; fun_prop
  have hms := upstream_supersonic n hMa
  have hden : (gasDimension n + 1) * upstreamSpeed n Ma ^ 2 ≠ 0 := by
    have := gasDimension_ge_one n
    have := hms.1
    positivity
  have hy : ContinuousAt (fun q => downstreamVolume (gasDimension n) (upstreamSpeed n q)) Ma := by
    unfold downstreamVolume
    fun_prop (disch := exact hden)
  have hT : ContinuousAt (fun q => fluxTemperature (upstreamSpeed n q)
      (downstreamVolume (gasDimension n) (upstreamSpeed n q))) Ma := by
    unfold fluxTemperature momentumFlux
    fun_prop
  unfold shockEntropyBudget
  exact hm.continuousAt.mul ((continuousAt_const.mul
    (hT.log (ne_of_gt (lt_trans zero_lt_one
      (downstream_temperature_gt_one (gasDimension_ge_one n) hms.1 hms.2))))).add
    (hy.log (downstream_volume_pos (gasDimension_ge_one n) hms.1).ne'))

theorem exists_finiteMach_entropy_budget_bound (n : ℕ) {Ma₀ Ma₁ : ℝ}
    (hMa₀ : 1 < Ma₀) :
    ∃ S : ℝ, ∀ Ma ∈ Icc Ma₀ Ma₁, shockEntropyBudget n Ma ≤ S := by
  have hc : ContinuousOn (shockEntropyBudget n) (Icc Ma₀ Ma₁) := by
    intro Ma hMa
    exact (continuousAt_shockEntropyBudget (hMa₀.trans_le hMa.1)).continuousWithinAt
  obtain ⟨S, hS⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  exact ⟨S, fun Ma hMa => hS (mem_image_of_mem _ hMa)⟩

end BGK

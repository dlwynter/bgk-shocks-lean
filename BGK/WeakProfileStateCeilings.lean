module

public import BGK.DensityPeakPersistence

/-! # Uniform state ceilings on a fixed weak-Mach range -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

theorem upstreamSpeed_le_four (n : ℕ) {Ma : ℝ} (hMa : 0 ≤ Ma) (hMa2 : Ma ≤ 2) :
    upstreamSpeed n Ma ≤ 4 := by
  have hd := gasDimension_ge_one n
  have hd0 : 0 < gasDimension n := by linarith
  have hs : Real.sqrt ((gasDimension n + 2) / gasDimension n) ≤ 2 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by norm_num, (div_le_iff₀ hd0).mpr ?_⟩
    nlinarith
  exact (mul_le_mul hs hMa2 hMa (by norm_num)).trans_eq (by norm_num)

theorem weak_momentumFlux_le_seventeen (n : ℕ) {Ma : ℝ} (hMa : 1 < Ma) (hMa2 : Ma ≤ 2) :
    momentumFlux (upstreamSpeed n Ma) ≤ 17 := by
  have hm := upstreamSpeed_ge_one n hMa
  have hm' := upstreamSpeed_le_four n (by linarith) hMa2
  unfold momentumFlux
  nlinarith

theorem weak_flux_ratio_le_five (n : ℕ) {Ma : ℝ} (hMa : 1 < Ma) (hMa2 : Ma ≤ 2) :
    momentumFlux (upstreamSpeed n Ma) / upstreamSpeed n Ma ≤ 5 := by
  have hm := upstreamSpeed_ge_one n hMa
  have hm' := upstreamSpeed_le_four n (by linarith) hMa2
  have hm0 := (upstream_supersonic n hMa).1
  have hi : 1 / upstreamSpeed n Ma ≤ 1 := by
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hm
  have he : momentumFlux (upstreamSpeed n Ma) / upstreamSpeed n Ma =
      upstreamSpeed n Ma + 1 / upstreamSpeed n Ma := by
    unfold momentumFlux
    field_simp
  rw [he]
  linarith

theorem AdmissibleProfile.weak_state_ceilings {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ}
    (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma) (hMa2 : Ma ≤ 2) :
    (∀ x, (1 : ℝ) / 2 ≤ density (f x)) ∧
    (∀ x, squaredSpeed (meanVelocity (f x)) ≤ 25) ∧
    (∀ x, temperature (f x) ≤ 25) := by
  have hm := upstreamSpeed_ge_one n hMa
  have hm0 := (upstream_supersonic n hMa).1
  have hratio := weak_flux_ratio_le_five n hMa hMa2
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
    nlinarith
  · apply (hf.temperature_upper_bound hMa x).trans
    have he : momentumFlux (upstreamSpeed n Ma) ^ 2 / (4 * upstreamSpeed n Ma ^ 2) =
        (momentumFlux (upstreamSpeed n Ma) / upstreamSpeed n Ma) ^ 2 / 4 := by ring
    rw [he]
    nlinarith

theorem AdmissibleProfile.weak_cold_heat_lower_bound {n : ℕ} {Ma : ℝ}
    {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma)
    (x : ℝ) (hcold : temperature (f x) ≤ 1 / 4) :
    (1 : ℝ) / 4 ≤ ∫ ξ, centeredSpeed (meanVelocity (f x)) ξ ^ 3 * f x ξ ∂velocityMeasure n := by
  have hm := upstreamSpeed_ge_one n hMa
  have hm0 := (upstream_supersonic n hMa).1
  have hd := gasDimension_ge_one n
  have hd0 : 0 ≤ gasDimension n := by linarith
  have hgap : 1 / upstreamSpeed n Ma ^ 2 ≤ gasDimension n / 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hm0)).mpr
    nlinarith [(upstream_supersonic n hMa).2]
  have htemp := mul_le_mul_of_nonneg_left hcold hd0
  have hgap' : 1 / 4 ≤ gasDimension n - 1 / upstreamSpeed n Ma ^ 2 - gasDimension n * temperature (f x) := by
    linarith
  have hmul := mul_le_mul hm hgap' (by norm_num : (0 : ℝ) ≤ 1 / 4) hm0.le
  exact (show (1 : ℝ) / 4 ≤ upstreamSpeed n Ma *
      (gasDimension n - 1 / upstreamSpeed n Ma ^ 2 - gasDimension n * temperature (f x)) by simpa using hmul).trans
    ((hf.centered_heat_flux_lower_bound hMa x).trans (hf.centered_heat_flux_le_third_moment hMa x))

end BGK

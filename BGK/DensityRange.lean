module

public import BGK.WeightedMass

/-!
# Finite density range and attainment of a large density maximum

These are per-profile bounds obtained from admissibility and the endpoint
limits. They justify using the finite number `H = sup ρ` in the nonlinear
estimate; they are not the desired quantitative uniform bound on `H`.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology

theorem bounded_above_of_two_limits {g : ℝ → ℝ} {lm lp : ℝ}
    (hg : Continuous g) (hm : Tendsto g atBot (𝓝 lm)) (hp : Tendsto g atTop (𝓝 lp)) :
    ∃ C : ℝ, ∀ x, g x ≤ C := by
  obtain ⟨lo, hlo⟩ := eventually_atBot.mp (hm.eventually (gt_mem_nhds (show lm < lm + 1 by linarith)))
  obtain ⟨hi, hhi⟩ := eventually_atTop.mp (hp.eventually (gt_mem_nhds (show lp < lp + 1 by linarith)))
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := lo) (b := hi)).image hg).bddAbove
  refine ⟨max C (max (lm + 1) (lp + 1)), fun x => ?_⟩
  by_cases hleft : x ≤ lo
  · exact (hlo x hleft).le.trans ((le_max_left _ _).trans (le_max_right _ _))
  by_cases hright : hi ≤ x
  · exact (hhi x hright).le.trans ((le_max_right _ _).trans (le_max_right _ _))
  exact (hC ⟨x, ⟨(lt_of_not_ge hleft).le, (lt_of_not_ge hright).le⟩, rfl⟩).trans (le_max_left _ _)

theorem positive_lower_bound_of_two_limits {g : ℝ → ℝ} {lm lp : ℝ}
    (hg : Continuous g) (hg0 : ∀ x, 0 < g x) (hlm : 0 < lm) (hlp : 0 < lp)
    (hm : Tendsto g atBot (𝓝 lm)) (hp : Tendsto g atTop (𝓝 lp)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ g x := by
  have hcont : Continuous (fun x => (g x)⁻¹) := by
    simpa only [Pi.inv_def] using hg.inv₀ (fun x => (hg0 x).ne')
  obtain ⟨C, hC⟩ := bounded_above_of_two_limits hcont (hm.inv₀ hlm.ne') (hp.inv₀ hlp.ne')
  have hC0 : 0 < C := lt_of_lt_of_le (inv_pos.mpr (hg0 0)) (hC 0)
  refine ⟨1 / C, by positivity, fun x => ?_⟩
  apply (div_le_iff₀ hC0).mpr
  have hx := (div_le_iff₀ (hg0 x)).mp (show 1 / g x ≤ C by simpa only [one_div] using hC x)
  nlinarith

theorem maximum_attained_above_two_limits {g : ℝ → ℝ} {lm lp x₀ : ℝ}
    (hg : Continuous g) (hm : Tendsto g atBot (𝓝 lm)) (hp : Tendsto g atTop (𝓝 lp))
    (hleft : lm < g x₀) (hright : lp < g x₀) :
    ∃ a : ℝ, ∀ x, g x ≤ g a := by
  obtain ⟨lo, hlo⟩ := eventually_atBot.mp (hm.eventually (gt_mem_nhds hleft))
  obtain ⟨hi, hhi⟩ := eventually_atTop.mp (hp.eventually (gt_mem_nhds hright))
  have hx₀ : x₀ ∈ Icc (min lo x₀) (max hi x₀) := ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨a, _, hmax⟩ := (isCompact_Icc (a := min lo x₀) (b := max hi x₀)).exists_isMaxOn
    ⟨x₀, hx₀⟩ hg.continuousOn
  refine ⟨a, fun x => ?_⟩
  by_cases hlow : x ≤ min lo x₀
  · exact (hlo x (hlow.trans (min_le_left _ _))).le.trans (hmax hx₀)
  by_cases hhigh : max hi x₀ ≤ x
  · exact (hhi x ((le_max_left _ _).trans hhigh)).le.trans (hmax hx₀)
  exact hmax ⟨(lt_of_not_ge hlow).le, (lt_of_not_ge hhigh).le⟩

theorem prescribed_endstates_finiteWeightedMass (n : ℕ) {Ma : ℝ} (hMa : 1 < Ma) :
    finiteWeightedMass (upstreamMaxwellian n Ma) ∧ finiteWeightedMass (downstreamMaxwellian n Ma) := by
  obtain ⟨hm, hshock⟩ := upstream_supersonic n hMa
  have hy := downstream_volume_pos (gasDimension_ge_one n) hm
  have hT : 0 < fluxTemperature (upstreamSpeed n Ma)
      (downstreamVolume (gasDimension n) (upstreamSpeed n Ma)) := by
    linarith [downstream_temperature_gt_one (gasDimension_ge_one n) hm hshock]
  exact ⟨maxwellian_finiteWeightedMass (by norm_num) (by norm_num) _,
    maxwellian_finiteWeightedMass (one_div_pos.mpr hy) hT _⟩

theorem prescribed_endstate_densities (n : ℕ) {Ma : ℝ} (hMa : 1 < Ma) :
    density (upstreamMaxwellian n Ma) = 1 ∧
      density (downstreamMaxwellian n Ma) = 1 / downstreamVolume (gasDimension n) (upstreamSpeed n Ma) := by
  obtain ⟨hm, hshock⟩ := upstream_supersonic n hMa
  have hT : 0 < fluxTemperature (upstreamSpeed n Ma)
      (downstreamVolume (gasDimension n) (upstreamSpeed n Ma)) := by
    linarith [downstream_temperature_gt_one (gasDimension_ge_one n) hm hshock]
  exact ⟨maxwellian_mass _ _ (by norm_num), maxwellian_mass _ _ hT⟩

theorem AdmissibleProfile.density_limits
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma) :
    Tendsto (fun x => density (f x)) atBot (𝓝 1) ∧
      Tendsto (fun x => density (f x)) atTop
        (𝓝 (1 / downstreamVolume (gasDimension n) (upstreamSpeed n Ma))) := by
  have hfinite := prescribed_endstates_finiteWeightedMass n hMa
  have hdens := prescribed_endstate_densities n hMa
  have hm := tendsto_density_of_weightedL1Distance hf.finite_mass hfinite.1 hf.upstream_limit
  have hp := tendsto_density_of_weightedL1Distance hf.finite_mass hfinite.2 hf.downstream_limit
  rw [hdens.1] at hm
  rw [hdens.2] at hp
  exact ⟨hm, hp⟩

theorem AdmissibleProfile.density_bounded
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma) :
    ∃ H : ℝ, 0 < H ∧ ∀ x, density (f x) ≤ H := by
  have hlimits := hf.density_limits hMa
  obtain ⟨H, hH⟩ := bounded_above_of_two_limits hf.continuous_density hlimits.1 hlimits.2
  exact ⟨H, (hf.positive_density 0).trans_le (hH 0), hH⟩

theorem AdmissibleProfile.density_positive_lower_bound
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma) :
    ∃ r : ℝ, 0 < r ∧ ∀ x, r ≤ density (f x) := by
  have hlimits := hf.density_limits hMa
  have hm := (upstream_supersonic n hMa).1
  have hy := downstream_volume_pos (gasDimension_ge_one n) hm
  exact positive_lower_bound_of_two_limits hf.continuous_density hf.positive_density
    (by norm_num) (one_div_pos.mpr hy) hlimits.1 hlimits.2

def peakDensity {n : ℕ} (f : ℝ → Velocity n → ℝ) : ℝ :=
  sSup (Set.range (fun x => density (f x)))

theorem AdmissibleProfile.density_le_peak
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma)
    (a : ℝ) : density (f a) ≤ peakDensity f := by
  obtain ⟨H, _, hH⟩ := hf.density_bounded hMa
  apply le_csSup (show BddAbove (range (fun x => density (f x))) from ?_) ⟨a, rfl⟩
  refine ⟨H, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hH x

theorem AdmissibleProfile.peakDensity_pos
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma) :
    0 < peakDensity f := (hf.positive_density 0).trans_le (hf.density_le_peak hMa 0)

theorem AdmissibleProfile.peakDensity_attained
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma)
    (hup : 1 < peakDensity f)
    (hdown : 1 / downstreamVolume (gasDimension n) (upstreamSpeed n Ma) < peakDensity f) :
    ∃ a : ℝ, density (f a) = peakDensity f := by
  have hne : (range (fun x => density (f x))).Nonempty := ⟨_, ⟨0, rfl⟩⟩
  obtain ⟨y, ⟨x₀, rfl⟩, hx₀⟩ := exists_lt_of_lt_csSup hne (max_lt hup hdown)
  have hlimits := hf.density_limits hMa
  obtain ⟨a, ha⟩ := maximum_attained_above_two_limits hf.continuous_density hlimits.1 hlimits.2
    ((le_max_left _ _).trans_lt hx₀) ((le_max_right _ _).trans_lt hx₀)
  refine ⟨a, le_antisymm (hf.density_le_peak hMa a) ?_⟩
  apply csSup_le hne
  rintro _ ⟨x, rfl⟩
  exact ha x

theorem AdmissibleProfile.large_peakDensity_attained
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma)
    (hlarge : gasDimension n + 1 < peakDensity f) :
    ∃ a : ℝ, density (f a) = peakDensity f := by
  apply hf.peakDensity_attained hMa
  · linarith [gasDimension_ge_one n]
  · exact (downstream_density_lt_dimension_plus_one (gasDimension_ge_one n)
      (upstream_supersonic n hMa).1).trans hlarge

end BGK

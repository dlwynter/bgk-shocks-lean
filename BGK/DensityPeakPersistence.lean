module

public import BGK.SlowMarginalBounds

/-! # The actual slow-strip bound and quantitative density-peak persistence -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

namespace CompactMaxwellianPath
variable {n : ℕ} (p : CompactMaxwellianPath n)

theorem continuous_normalSource (v : ℝ) : Continuous (fun x => p.normalSource x v) := by
  have hc : Continuous (fun x => Real.sqrt (2 * Real.pi * p.temp x)) :=
    (p.continuous_temp.const_mul (2 * Real.pi)).sqrt
  have hn : ∀ x, Real.sqrt (2 * Real.pi * p.temp x) ≠ 0 := by
    intro x
    positivity [p.temp_pos x]
  have he : Continuous (fun x => -(v - p.mean x 0) ^ 2 / (2 * p.temp x)) :=
    (((continuous_const.sub ((continuous_apply 0).comp p.continuous_mean)).pow 2).neg).div
      (p.continuous_temp.const_mul 2) (fun x => by positivity [p.temp_pos x])
  exact (p.continuous_rho.div hc hn).mul (Real.continuous_exp.comp he)

theorem normalSource_pos (x v : ℝ) : 0 < p.normalSource x v := by
  unfold normalSource
  positivity [p.positive_rho x, p.temp_pos x]

theorem IsShockMomentPath.normal_marginal_slow_bound {p : CompactMaxwellianPath n} {Ma : ℝ}
    (hp : p.IsShockMomentPath Ma) (hMa : 1 < Ma) {H : ℝ}
    (hH : 1 ≤ H) (hρ : ∀ x, p.rho x ≤ H) (x v : ℝ) (hv : |v| ≤ 1 / 4) :
    normalVelocityMarginal (p.reconstruct x) v ≤ slowMarginalConstant n * H * Real.sqrt H := by
  have hm := hp.momentsMatch
  have hρ' : ∀ y, density (p.reconstruct y) ≤ H := by simpa only [hm.density_eq] using hρ
  have hq (y : ℝ) : |p.normalSource y v| ≤ slowMarginalConstant n * H * Real.sqrt H := by
    rw [abs_of_pos (p.normalSource_pos y v)]
    simpa only [normalSource, hm.density_eq, hm.mean_eq, hm.temperature_eq] using
      (hp.admissible hMa).normal_source_slow_bound hMa hH hρ' y v hv
  rw [p.normal_marginal_reconstruct]
  exact (le_abs_self _).trans (abs_transportAverage_le v x (p.continuous_normalSource v) hq)

theorem IsShockMomentPath.slow_strip_mass_bound {p : CompactMaxwellianPath n} {Ma : ℝ}
    (hp : p.IsShockMomentPath Ma) (hMa : 1 < Ma) {H ε : ℝ}
    (hH : 1 ≤ H) (hρ : ∀ x, p.rho x ≤ H) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 4) (x : ℝ) :
    (∫ ξ in slowVelocities ε, p.reconstruct x ξ ∂velocityMeasure n) ≤
      2 * ε * (slowMarginalConstant n * H * Real.sqrt H) := by
  have hi := (p.reconstruct_finiteWeightedMass x).integrable
  rw [integral_slowVelocities_eq_marginal hi]
  calc
    _ ≤ ∫ _v in Ioo (-ε) ε, slowMarginalConstant n * H * Real.sqrt H := by
      apply setIntegral_mono_on (normalVelocityMarginal_integrable hi).integrableOn
        (continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo
      intro v hv
      exact hp.normal_marginal_slow_bound hMa hH hρ x v ((abs_lt.mpr hv).le.trans hε')
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith : -ε ≤ ε), smul_eq_mul]
      ring

end CompactMaxwellianPath

theorem AdmissibleProfile.slow_strip_mass_bound {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ}
    (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma) {H ε : ℝ}
    (hH : 1 ≤ H) (hρ : ∀ x, density (f x) ≤ H) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 4) (x : ℝ) :
    (∫ ξ in slowVelocities ε, f x ξ ∂velocityMeasure n) ≤
      2 * ε * (slowMarginalConstant n * H * Real.sqrt H) := by
  obtain ⟨p, hp, he⟩ := hf.exists_shockMomentPath hMa
  have hρ' (y : ℝ) : p.rho y ≤ H := by
    rw [← hp.momentsMatch.density_eq, ← density_congr_ae (he y)]
    exact hρ y
  have heI : (∫ ξ in slowVelocities ε, f x ξ ∂velocityMeasure n) =
      ∫ ξ in slowVelocities ε, p.reconstruct x ξ ∂velocityMeasure n :=
    integral_congr_ae (ae_restrict_of_ae (he x))
  rw [heI]
  exact hp.slow_strip_mass_bound hMa hH hρ' hε hε' x

def densityPeakWidth (n : ℕ) (H : ℝ) : ℝ :=
  1 / (8 * slowMarginalConstant n * Real.sqrt H)

theorem densityPeakWidth_pos (n : ℕ) {H : ℝ} (hH : 0 < H) : 0 < densityPeakWidth n H := by
  unfold densityPeakWidth
  positivity [slowMarginalConstant_pos n]

theorem densityPeakWidth_le_quarter (n : ℕ) {H : ℝ} (hH : 1 ≤ H) :
    densityPeakWidth n H ≤ 1 / 4 := by
  have hs : 1 ≤ Real.sqrt H := by simpa using Real.sqrt_le_sqrt hH
  have hC : 8 ≤ slowMarginalConstant n := by unfold slowMarginalConstant; linarith [Real.sqrt_nonneg (2 * gasDimension n)]
  apply one_div_le_one_div_of_le (by norm_num)
  nlinarith

/-- A large maximum persists over a one-sided interval of length
1/(8 C_n sqrt(H)), derived entirely from admissibility and the Gaussian
normal marginal. The slow-strip estimate is no longer an assumption. -/
theorem AdmissibleProfile.exists_density_peak_interval {n : ℕ} {Ma : ℝ}
    {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma)
    (hlarge : gasDimension n + 1 < peakDensity f) :
    ∃ a : ℝ, density (f a) = peakDensity f ∧
      ((∀ t ∈ Icc 0 (densityPeakWidth n (peakDensity f)),
        3 * Real.exp (-1) / 8 * peakDensity f ≤ density (f (a + t))) ∨
       (∀ t ∈ Icc 0 (densityPeakWidth n (peakDensity f)),
        3 * Real.exp (-1) / 8 * peakDensity f ≤ density (f (a - t)))) := by
  obtain ⟨a, ha⟩ := hf.large_peakDensity_attained hMa hlarge
  have hH := hf.peakDensity_pos hMa
  have hH1 := hf.one_le_peakDensity hMa
  have hε := densityPeakWidth_pos n hH
  have hs := hf.slow_strip_mass_bound hMa hH1 (hf.density_le_peak hMa)
    hε.le (densityPeakWidth_le_quarter n hH1) a
  have he : 2 * densityPeakWidth n (peakDensity f) *
      (slowMarginalConstant n * peakDensity f * Real.sqrt (peakDensity f)) = peakDensity f / 4 := by
    unfold densityPeakWidth
    have hC := (slowMarginalConstant_pos n).ne'
    have hS := (Real.sqrt_pos.mpr hH).ne'
    field_simp
    ring
  rw [he] at hs
  have hs' : (∫ ξ in slowVelocities (densityPeakWidth n (peakDensity f)), f a ξ ∂velocityMeasure n) ≤ density (f a) / 4 := by
    simpa only [ha] using hs
  refine ⟨a, ha, ?_⟩
  simpa only [ha] using hf.density_peak_persists a hε hs'

end BGK

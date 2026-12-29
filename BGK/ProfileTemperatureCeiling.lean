module

public import BGK.TransverseTemperatureAverage
public import BGK.ProfileFluxBounds

/-! # A uniform isotropic temperature ceiling for every admissible shock

The transverse averaging identity and a supremum argument turn the conserved
normal-flux variance bound into a bound for the full gas temperature. No
maximum attainment, monotonicity, or common compact state range is assumed.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

namespace CompactMaxwellianPath
variable {n : ℕ} (p : CompactMaxwellianPath n)

theorem characteristicAverage_le_const {q : ℝ → ℝ} {C H : ℝ}
    (hq : Continuous q) (hC : ∀ y, |q y| ≤ C) (hH : ∀ y, q y ≤ H) (x : ℝ) :
    p.characteristicAverage q x ≤ H * density (p.reconstruct x) := by
  have hn : 0 ≤ p.characteristicAverage (fun y => H - q y) x :=
    integral_nonneg (p.weightedReconstruct_nonneg (fun y => sub_nonneg.mpr (hH y)) x)
  rw [p.characteristicAverage_sub continuous_const (fun _ => le_rfl) hq hC,
    p.characteristicAverage_const] at hn
  linarith

theorem IsShockMomentPath.thermal_energy_decomposition {p : CompactMaxwellianPath n} {Ma : ℝ}
    (hp : p.IsShockMomentPath Ma) (x : ℝ) :
    gasDimension n * p.rho x * p.temp x =
      (∫ ξ, (ξ 0 - p.mean x 0) ^ 2 * p.reconstruct x ξ ∂velocityMeasure n) +
        (n : ℝ) * p.characteristicAverage p.temp x := by
  have hm := hp.momentsMatch
  have hρ : 0 < density (p.reconstruct x) := by rw [hm.density_eq]; exact p.positive_rho x
  have he := centered_energy_eq_temperature hρ
  simp only [centeredSpeed_sq, squaredSpeed, Pi.sub_apply, Finset.sum_mul,
    hm.mean_eq, hm.density_eq, hm.temperature_eq] at he
  rw [integral_finsetSum Finset.univ
    (fun i _ => (p.reconstruct_finiteWeightedMass x).coordinate_second_integrable i (p.mean x i)),
    Fin.sum_univ_succ] at he
  have ht (j : Fin n) :
      (∫ ξ, (ξ j.succ - p.mean x j.succ) ^ 2 * p.reconstruct x ξ ∂velocityMeasure n) =
        p.characteristicAverage p.temp x := by
    rw [show p.mean x j.succ = 0 from congrFun (hp.transverse_mean_zero j.succ (Fin.succ_ne_zero j)) x]
    simp only [sub_zero]
    exact hp.transverse_second_moment j.succ (Fin.succ_ne_zero j) x
  simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  exact he.symm

theorem IsShockMomentPath.temperature_ceiling {p : CompactMaxwellianPath n} {Ma : ℝ}
    (hp : p.IsShockMomentPath Ma) (hMa : 1 < Ma) (x : ℝ) :
    p.temp x ≤ momentumFlux (upstreamSpeed n Ma) ^ 2 / (4 * (upstreamSpeed n Ma) ^ 2) := by
  let H := sSup (range p.temp)
  let B := momentumFlux (upstreamSpeed n Ma) ^ 2 / (4 * (upstreamSpeed n Ma) ^ 2)
  have hbd : BddAbove (range p.temp) := ⟨p.temperatureCeiling, by rintro _ ⟨y, rfl⟩; exact p.temp_le y⟩
  have hH (y : ℝ) : p.temp y ≤ H := le_csSup hbd (mem_range_self y)
  have hd : 0 < gasDimension n := lt_of_lt_of_le (by norm_num) (gasDimension_ge_one n)
  have hdval : gasDimension n = (n : ℝ) + 1 := by simp [gasDimension]
  have hf := hp.admissible hMa
  have hm := hp.momentsMatch
  have hpoint (y : ℝ) : p.temp y ≤ (B + (n : ℝ) * H) / gasDimension n := by
    have hv := hf.longitudinal_temperature_upper_bound hMa y
    simp only [hm.mean_eq, hm.density_eq] at hv
    have hv' := (div_le_iff₀ (p.positive_rho y)).mp hv
    have havg := p.characteristicAverage_le_const p.continuous_temp
      (fun z => (abs_of_pos (p.temp_pos z)).trans_le (p.temp_le z)) hH y
    rw [hm.density_eq] at havg
    have htotal := hp.thermal_energy_decomposition y
    apply (le_div_iff₀ hd).mpr
    apply (mul_le_mul_iff_right₀ (p.positive_rho y)).mp
    have hmul := mul_le_mul_of_nonneg_left havg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    change p.rho y * (p.temp y * gasDimension n) ≤ p.rho y * (B + (n : ℝ) * H)
    dsimp only [B] at *
    nlinarith
  have hsup : H ≤ (B + (n : ℝ) * H) / gasDimension n :=
    csSup_le (range_nonempty p.temp) (by rintro _ ⟨y, rfl⟩; exact hpoint y)
  have hmul := (le_div_iff₀ hd).mp hsup
  rw [hdval] at hmul
  have hHB : H ≤ B := by nlinarith
  exact (hH x).trans hHB

end CompactMaxwellianPath

/-- The full isotropic temperature, not merely the normal variance, is
bounded in every velocity dimension for the unchanged admissible class. -/
theorem AdmissibleProfile.temperature_upper_bound {n : ℕ} {Ma : ℝ}
    {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma) (x : ℝ) :
    temperature (f x) ≤ momentumFlux (upstreamSpeed n Ma) ^ 2 / (4 * (upstreamSpeed n Ma) ^ 2) := by
  obtain ⟨p, hp, he⟩ := hf.exists_shockMomentPath hMa
  rw [temperature_congr_ae (he x), hp.momentsMatch.temperature_eq]
  exact hp.temperature_ceiling hMa x

end BGK

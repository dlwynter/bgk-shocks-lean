module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# The fixed-flux equilibrium fibre

The dimension is temporarily a real parameter `d ≥ 1`. The kinetic model
specializes it to the positive integer `n + 1`. These are polynomial/rational
identities, not an assertion that a kinetic profile exists.
-/

@[expose] public noncomputable section

namespace BGK

def momentumFlux (m : ℝ) : ℝ := m ^ 2 + 1

def energyFlux (d m : ℝ) : ℝ := m / 2 * (m ^ 2 + d + 2)

def downstreamVolume (d m : ℝ) : ℝ :=
  (m ^ 2 + d + 2) / ((d + 1) * m ^ 2)

def fluxTemperature (m y : ℝ) : ℝ := momentumFlux m * y - m ^ 2 * y ^ 2

def eulerEnergyFlux (d m y : ℝ) : ℝ :=
  m / 2 * ((d + 2) * momentumFlux m * y - (d + 1) * m ^ 2 * y ^ 2)

def sonicVolume (d m : ℝ) : ℝ := (1 + downstreamVolume d m) / 2

def amplitude (d m : ℝ) : ℝ := (1 - downstreamVolume d m) / 2

/-- The Rankine--Hugoniot quadratic factors into the two specified end states. -/
theorem energy_flux_factor (d m y : ℝ) (hd : d + 1 ≠ 0) (hm : m ≠ 0) :
    eulerEnergyFlux d m y - energyFlux d m =
      -((d + 1) * m ^ 3 / 2) * (y - 1) * (y - downstreamVolume d m) := by
  unfold eulerEnergyFlux energyFlux momentumFlux downstreamVolume
  field_simp
  ring

/-- There are no other Maxwellian specific volumes on this flux fibre.
The identification of Maxwellian integrals with the Euler flux is a separate
analytic obligation in the kinetic model. -/
theorem equilibrium_volume_iff (d m y : ℝ) (hd : d + 1 ≠ 0) (hm : m ≠ 0) :
    eulerEnergyFlux d m y = energyFlux d m ↔
      y = 1 ∨ y = downstreamVolume d m := by
  rw [← sub_eq_zero, energy_flux_factor d m y hd hm]
  have hc : -((d + 1) * m ^ 3 / 2) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hd (pow_ne_zero _ hm)) (by norm_num))
  simp only [mul_eq_zero, hc, false_or, sub_eq_zero]

theorem upstream_energy_flux (d m : ℝ) :
    eulerEnergyFlux d m 1 = energyFlux d m := by
  unfold eulerEnergyFlux energyFlux momentumFlux
  ring

theorem downstream_energy_flux (d m : ℝ) (hd : d + 1 ≠ 0) (hm : m ≠ 0) :
    eulerEnergyFlux d m (downstreamVolume d m) = energyFlux d m :=
  (equilibrium_volume_iff d m _ hd hm).mpr (Or.inr rfl)

theorem downstream_volume_pos {d m : ℝ} (hd : 1 ≤ d) (hm : 0 < m) :
    0 < downstreamVolume d m := by
  unfold downstreamVolume
  have hd0 : 0 < d := by linarith
  positivity

/-- The supersonic condition is written without division: `d + 2 < d * m²`. -/
theorem downstream_volume_lt_one {d m : ℝ} (hd : 1 ≤ d) (hm : 0 < m)
    (hshock : d + 2 < d * m ^ 2) : downstreamVolume d m < 1 := by
  have hden : 0 < (d + 1) * m ^ 2 := mul_pos (by linarith) (sq_pos_of_pos hm)
  rw [downstreamVolume, div_lt_one hden]
  nlinarith

theorem downstream_density_lt_dimension_plus_one {d m : ℝ} (hd : 1 ≤ d) (hm : 0 < m) :
    1 / downstreamVolume d m < d + 1 := by
  have hy := downstream_volume_pos hd hm
  have hd1 : d + 1 ≠ 0 := by linarith
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
  have heq : (d + 1) * downstreamVolume d m = (m ^ 2 + d + 2) / m ^ 2 := by
    unfold downstreamVolume
    field_simp
  apply (div_lt_iff₀ hy).mpr
  rw [heq]
  apply (lt_div_iff₀ hm2).mpr
  nlinarith

theorem temperature_minus_one (m y : ℝ) :
    fluxTemperature m y - 1 = (1 - y) * (m ^ 2 * y - 1) := by
  unfold fluxTemperature momentumFlux
  ring

theorem downstream_thermal_factor (d m : ℝ) (hd : d + 1 ≠ 0) (hm : m ≠ 0) :
    m ^ 2 * downstreamVolume d m - 1 = (m ^ 2 + 1) / (d + 1) := by
  unfold downstreamVolume
  field_simp
  ring

theorem downstream_temperature_gt_one {d m : ℝ} (hd : 1 ≤ d) (hm : 0 < m)
    (hshock : d + 2 < d * m ^ 2) :
    1 < fluxTemperature m (downstreamVolume d m) := by
  have hd1 : 0 < d + 1 := by linarith
  have hy := downstream_volume_lt_one hd hm hshock
  have hfac : 0 < m ^ 2 * downstreamVolume d m - 1 := by
    rw [downstream_thermal_factor d m (ne_of_gt hd1) (ne_of_gt hm)]
    positivity
  have hp := mul_pos (sub_pos.mpr hy) hfac
  rw [← temperature_minus_one] at hp
  linarith

/-- The Burgers quadratic is exact on the Euler flux centre line. -/
theorem centered_energy_flux (d m α : ℝ) (hd : d + 1 ≠ 0) (hm : m ≠ 0) :
    eulerEnergyFlux d m (sonicVolume d m + α) - energyFlux d m =
      (d + 1) * m ^ 3 / 2 * ((amplitude d m) ^ 2 - α ^ 2) := by
  rw [energy_flux_factor d m _ hd hm]
  unfold sonicVolume amplitude
  ring

end BGK

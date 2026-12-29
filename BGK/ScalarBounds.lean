module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Algebraic parts of the entropy state bounds

The hypotheses record the exact local inequalities needed from the kinetic
equation. In particular, the heat flux and the tail bounds are not axioms.
-/

@[expose] public noncomputable section

namespace BGK

/-- A variance constrained by the first two conserved fluxes has this ceiling. -/
theorem longitudinal_temperature_ceiling (m P y : ℝ) (hm : 0 < m) :
    P * y - m ^ 2 * y ^ 2 ≤ P ^ 2 / (4 * m ^ 2) := by
  have hden : 0 < 4 * m ^ 2 := by positivity
  apply (le_div_iff₀ hden).mpr
  nlinarith [sq_nonneg (2 * m ^ 2 * y - P)]

/-- Completing the square in the exact centred heat-flux identity. -/
theorem heat_flux_square (d τ b θ : ℝ) :
    (1 + (d + 2) * τ) + b ^ 2 - d * θ - 2 * (1 + τ) * b =
      τ * (d - τ) + (b - (1 + τ)) ^ 2 - d * θ := by
  ring

/-- The heat flux forces energy outside the small core when both discarded
third moments are small. `middle ≤ R * highEnergy` is supplied by the cutoff
lemma in `BGK.MomentBounds`. -/
theorem energy_outside_core {q core middle tail R highEnergy : ℝ}
    (hR : 0 < R) (hflux : q ≤ core + middle + tail)
    (hcore : core ≤ q / 4) (htail : tail ≤ q / 4)
    (hmiddle : middle ≤ R * highEnergy) :
    q / (2 * R) ≤ highEnergy := by
  apply (div_le_iff₀ (by positivity : 0 < 2 * R)).mpr
  nlinarith

/-- Absorbing the exponentially small Maxwellian correction gives the
pointwise high-density dissipation estimate, with explicit constants. -/
theorem dissipation_from_heat {D energy θ r R q B correction : ℝ}
    (hθ : 0 < θ) (hR : 0 < R) (hB : 0 < B) (hr : 0 ≤ r)
    (hq : 0 ≤ q) (henergy : q / (2 * R) ≤ energy)
    (htemperature : r * θ ≤ B)
    (hduality : energy / (4 * θ) - correction ≤ D)
    (hcorrection : correction ≤ q * r / (16 * B * R)) :
    q * r / (16 * B * R) ≤ D := by
  have he : q ≤ energy * (2 * R) := (div_le_iff₀ (by positivity)).mp henergy
  have hmain : q * r / (8 * B * R) ≤ energy / (4 * θ) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hmul := mul_le_mul_of_nonneg_left he (mul_nonneg hr hθ.le)
    have he0 : 0 ≤ energy := le_trans (by positivity) henergy
    have hmul2 := mul_le_mul_of_nonneg_left htemperature
      (mul_nonneg he0 (by positivity : 0 ≤ 2 * R))
    nlinarith
  have hhalf : q * r / (8 * B * R) = 2 * (q * r / (16 * B * R)) := by
    field_simp
    ring
  rw [hhalf] at hmain
  linarith

/-- Pressure-floor algebra after the high-velocity third-moment cutoff. -/
theorem pressure_from_heat {g q θ d r R : ℝ}
    (hd : 0 < d) (hR : 0 < R)
    (hheat : g - d * θ ≤ q) (hcold : d * θ ≤ g / 2)
    (hcutoff : q ≤ R * (d * r * θ) + g / 4) :
    g / (4 * d * R) ≤ r * θ := by
  apply (div_le_iff₀ (by positivity : 0 < 4 * d * R)).mpr
  nlinarith

/-- Once pressure is bounded below, the low-density region is immediate. -/
theorem temperature_floor_at_low_density {ρ T p : ℝ}
    (_hρ : 0 ≤ ρ) (hT : 0 ≤ T) (hρ2 : ρ ≤ 2) (hp : p ≤ ρ * T) :
    p / 2 ≤ T := by
  nlinarith

/-- At high density, longitudinal variance gives the stronger temperature floor. -/
theorem temperature_floor_at_high_density {ρ T m d : ℝ}
    (hρ : 2 ≤ ρ) (hd : 0 < d)
    (hvariance : m ^ 2 + 1 - m ^ 2 / ρ ≤ d * ρ * T) :
    m ^ 2 / (2 * d * ρ) ≤ T := by
  have hρ0 : 0 < ρ := by linarith
  have hhalf : m ^ 2 / ρ ≤ m ^ 2 / 2 :=
    div_le_div_of_nonneg_left (sq_nonneg m) (by norm_num) hρ
  apply (div_le_iff₀ (by positivity : 0 < 2 * d * ρ)).mpr
  nlinarith

end BGK

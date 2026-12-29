module

public import BGK.Endstates
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The full energy-conserving gas BGK equation and its existence target

There are `n + 1` velocity coordinates, with coordinate zero normal to the
shock. The ambient function space has a sup norm, so physical kinetic energy
is deliberately defined by a sum of squares, not by that norm.

`LargeShockExistence` is a proposition to be proved, not an axiom or theorem.
The definition includes neither uniqueness nor a quantitative decay rate.
-/

@[expose] public noncomputable section

namespace BGK

open MeasureTheory Filter Set
open scoped Topology

abbrev Velocity (n : ℕ) := Fin (n + 1) → ℝ

def gasDimension (n : ℕ) : ℝ := (n + 1 : ℕ)

def velocityMeasure (n : ℕ) : Measure (Velocity n) :=
  Measure.pi (fun _ : Fin (n + 1) => (volume : Measure ℝ))

def squaredSpeed {n : ℕ} (ξ : Velocity n) : ℝ := ∑ i, (ξ i) ^ 2

def normalMean (n : ℕ) (u : ℝ) : Velocity n := fun i => if i = 0 then u else 0

def maxwellian {n : ℕ} (ρ : ℝ) (u : Velocity n) (T : ℝ) (ξ : Velocity n) : ℝ :=
  ρ / (Real.sqrt (2 * Real.pi * T)) ^ (n + 1) *
    Real.exp (-squaredSpeed (ξ - u) / (2 * T))

def density {n : ℕ} (f : Velocity n → ℝ) : ℝ := ∫ ξ, f ξ ∂velocityMeasure n

def meanVelocity {n : ℕ} (f : Velocity n → ℝ) : Velocity n :=
  fun i => (∫ ξ, ξ i * f ξ ∂velocityMeasure n) / density f

def temperature {n : ℕ} (f : Velocity n → ℝ) : ℝ :=
  (∫ ξ, squaredSpeed (ξ - meanVelocity f) * f ξ ∂velocityMeasure n) /
    (gasDimension n * density f)

def maxwellianSource {n : ℕ} (f : ℝ → Velocity n → ℝ)
    (x : ℝ) (ξ : Velocity n) : ℝ :=
  maxwellian (density (f x)) (meanVelocity (f x)) (temperature (f x)) ξ

def velocityWeight {n : ℕ} (ξ : Velocity n) : ℝ := (1 + Real.sqrt (squaredSpeed ξ)) ^ 2

def weightedL1Distance {n : ℕ} (f g : Velocity n → ℝ) : ℝ :=
  ∫ ξ, velocityWeight ξ * |f ξ - g ξ| ∂velocityMeasure n

def finiteWeightedMass {n : ℕ} (f : Velocity n → ℝ) : Prop :=
  Measurable f ∧ Integrable (fun ξ => velocityWeight ξ * |f ξ|) (velocityMeasure n)

def upstreamSpeed (n : ℕ) (Ma : ℝ) : ℝ :=
  Real.sqrt ((gasDimension n + 2) / gasDimension n) * Ma

def upstreamMaxwellian (n : ℕ) (Ma : ℝ) : Velocity n → ℝ :=
  maxwellian 1 (normalMean n (upstreamSpeed n Ma)) 1

def downstreamMaxwellian (n : ℕ) (Ma : ℝ) : Velocity n → ℝ :=
  let m := upstreamSpeed n Ma
  let y := downstreamVolume (gasDimension n) m
  maxwellian (1 / y) (normalMean n (m * y)) (fluxTemperature m y)

def characteristicSource {n : ℕ} (f : ℝ → Velocity n → ℝ)
    (b : ℝ) (ξ : Velocity n) (t : ℝ) : ℝ :=
  Real.exp (-(b - t) / ξ 0) / ξ 0 * maxwellianSource f t ξ

/-- A direct mild formulation of Definition 1.1 of the manuscript.

Functions are represented by measurable representatives; all transport and
positivity assertions are almost everywhere in velocity. Integrability of the
time integrand is recorded explicitly, as required for a genuine Duhamel
identity. There is no imposed transverse symmetry, monotonicity, or smallness.
-/
structure AdmissibleProfile (n : ℕ) (Ma : ℝ) (f : ℝ → Velocity n → ℝ) : Prop where
  nonnegative : ∀ x, ∀ᵐ ξ ∂velocityMeasure n, 0 ≤ f x ξ
  finite_mass : ∀ x, finiteWeightedMass (f x)
  continuous_weighted : ∀ x, Tendsto (fun t => weightedL1Distance (f t) (f x)) (𝓝 x) (𝓝 0)
  positive_density : ∀ x, 0 < density (f x)
  positive_temperature : ∀ x, 0 < temperature (f x)
  continuous_density : Continuous (fun x => density (f x))
  continuous_temperature : Continuous (fun x => temperature (f x))
  upstream_limit : Tendsto
    (fun x => weightedL1Distance (f x) (upstreamMaxwellian n Ma)) atBot (𝓝 0)
  downstream_limit : Tendsto
    (fun x => weightedL1Distance (f x) (downstreamMaxwellian n Ma)) atTop (𝓝 0)
  characteristic_integrable : ∀ a b, ∀ᵐ ξ ∂velocityMeasure n,
    ξ 0 ≠ 0 → IntervalIntegrable (characteristicSource f b ξ) volume a b
  characteristic_identity : ∀ a b, ∀ᵐ ξ ∂velocityMeasure n, ξ 0 ≠ 0 →
    f b ξ = Real.exp (-(b - a) / ξ 0) * f a ξ +
      ∫ t in a..b, characteristicSource f b ξ t

/-- The eventual goal, intentionally left as a definition of a proposition.
No assertion of kinetic-shock existence is exported as a proved theorem. -/
def LargeShockExistence : Prop :=
  ∀ (n : ℕ) (Ma : ℝ), 1 < Ma → ∃ f : ℝ → Velocity n → ℝ, AdmissibleProfile n Ma f

/-- The local kinetic existence target for step 1. The verified scalar Burgers
construction does not yet discharge this proposition. The stronger target with
exhaustive uniqueness is `WeakShockExistenceUniqueness` in `MomentProblem`. -/
def WeakShockExistence : Prop :=
  ∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ Ma : ℝ, 1 < Ma → Ma < 1 + δ →
    ∃ f : ℝ → Velocity n → ℝ, AdmissibleProfile n Ma f

/-- The zero distribution cannot satisfy the profile specification. -/
theorem not_admissible_zero (n : ℕ) (Ma : ℝ) :
    ¬ AdmissibleProfile n Ma (fun _ _ => 0) := by
  intro h
  have hp := h.positive_density 0
  simp [density] at hp

theorem gasDimension_ge_one (n : ℕ) : 1 ≤ gasDimension n := by
  unfold gasDimension
  exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)

theorem upstream_supersonic (n : ℕ) {Ma : ℝ} (hMa : 1 < Ma) :
    0 < upstreamSpeed n Ma ∧
      gasDimension n + 2 < gasDimension n * (upstreamSpeed n Ma) ^ 2 := by
  have hd := gasDimension_ge_one n
  have hd0 : 0 < gasDimension n := by linarith
  have hγ : 0 < (gasDimension n + 2) / gasDimension n := by positivity
  have hMa0 : 0 < Ma := by linarith
  constructor
  · exact mul_pos (Real.sqrt_pos.2 hγ) hMa0
  · unfold upstreamSpeed
    rw [mul_pow, Real.sq_sqrt hγ.le]
    have hid : gasDimension n * ((gasDimension n + 2) / gasDimension n) =
        gasDimension n + 2 := by field_simp
    rw [← mul_assoc, hid]
    have hsq : 1 < Ma ^ 2 := by nlinarith
    nlinarith

theorem maxwellian_pos {n : ℕ} {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T)
    (u ξ : Velocity n) : 0 < maxwellian ρ u T ξ := by
  unfold maxwellian
  have hs : 0 < Real.sqrt (2 * Real.pi * T) :=
    Real.sqrt_pos.2 (by positivity)
  exact mul_pos (div_pos hρ (pow_pos hs _)) (Real.exp_pos _)

theorem prescribed_endstates_positive (n : ℕ) {Ma : ℝ} (hMa : 1 < Ma)
    (ξ : Velocity n) :
    0 < upstreamMaxwellian n Ma ξ ∧ 0 < downstreamMaxwellian n Ma ξ := by
  obtain ⟨hm, hshock⟩ := upstream_supersonic n hMa
  have hd := gasDimension_ge_one n
  constructor
  · exact maxwellian_pos (by norm_num) (by norm_num) _ _
  · apply maxwellian_pos
    · exact one_div_pos.mpr (downstream_volume_pos hd hm)
    · linarith [downstream_temperature_gt_one hd hm hshock]

end BGK

module

public import BGK.GaussianFourth
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The zero-frequency sonic matrix and its positive diffusion coefficient

The kinetic second-flux entries are evaluated using Gaussian integration.
Their derivatives give the center column of the candidate sonic factor at zero
frequency. Matrix inversion at zero frequency is proved here. This is not the
matrix Wiener theorem, nor a proof that the convolution factor is invertible.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter
open scoped Topology Matrix

def secondMassFlux (n : ℕ) (m P y : ℝ) : ℝ :=
  ∫ ξ : Velocity n, ξ 0 ^ 2 * fluxChartMaxwellian n y m P ξ ∂velocityMeasure n

def secondMomentumFlux (n : ℕ) (m P y : ℝ) : ℝ :=
  ∫ ξ : Velocity n, ξ 0 ^ 3 * fluxChartMaxwellian n y m P ξ ∂velocityMeasure n

def secondEnergyFlux (n : ℕ) (m P y : ℝ) : ℝ :=
  ∫ ξ : Velocity n, ξ 0 ^ 2 * squaredSpeed ξ / 2 * fluxChartMaxwellian n y m P ξ ∂velocityMeasure n

theorem hasDerivAt_secondMassFlux {n : ℕ} {m P y : ℝ} (hy : 0 < y) (hP : m ^ 2 * y < P) :
    HasDerivAt (secondMassFlux n m P) 0 y := by
  apply (hasDerivAt_const y P).congr_of_eventuallyEq
  have h1 : ∀ᶠ z in 𝓝 y, 0 < z := lt_mem_nhds hy
  have h2 : ∀ᶠ z in 𝓝 y, m ^ 2 * z < P :=
    ((continuous_const.mul continuous_id).continuousAt).eventually_lt continuous_const.continuousAt hP
  filter_upwards [h1, h2] with z hz hPz
  exact fluxChartMaxwellian_momentum_flux hz hPz

theorem secondMomentumFlux_eq {n : ℕ} {m P y : ℝ} (hy : 0 < y) (hP : m ^ 2 * y < P) :
    secondMomentumFlux n m P y = 3 * m * P * y - 2 * m ^ 3 * y ^ 2 := by
  have h := maxwellian_mixed_third_moment (1 / y) (normalMean n (m * y))
    (fluxChartTemperature_pos hy hP) 0 0
  have he : (fun ξ : Velocity n => ξ 0 ^ 3 * fluxChartMaxwellian n y m P ξ) =
      (fun ξ => ξ 0 * ξ 0 ^ 2 * fluxChartMaxwellian n y m P ξ) := by funext ξ; ring
  unfold secondMomentumFlux
  rw [he]
  change (∫ ξ, ξ 0 * ξ 0 ^ 2 * maxwellian (1 / y) (normalMean n (m * y))
    (fluxChartTemperature y m P) ξ ∂velocityMeasure n) = _
  rw [h]
  simp only [normalMean, ite_true, fluxChartTemperature]
  field_simp
  ring

theorem hasDerivAt_secondMomentumFlux {n : ℕ} {m P y : ℝ} (hy : 0 < y) (hP : m ^ 2 * y < P) :
    HasDerivAt (secondMomentumFlux n m P) (3 * m * P - 4 * m ^ 3 * y) y := by
  have hD : HasDerivAt (fun z : ℝ => 3 * m * P * z - 2 * m ^ 3 * z ^ 2)
      (3 * m * P - 4 * m ^ 3 * y) y := by
    convert ((hasDerivAt_id y).const_mul (3 * m * P)).sub
      (((hasDerivAt_id y).pow 2).const_mul (2 * m ^ 3)) using 1
    · rfl
    · simp only [id_eq, Nat.cast_ofNat, mul_one]
      ring
  apply hD.congr_of_eventuallyEq
  have h1 : ∀ᶠ z in 𝓝 y, 0 < z := lt_mem_nhds hy
  have h2 : ∀ᶠ z in 𝓝 y, m ^ 2 * z < P :=
    ((continuous_const.mul continuous_id).continuousAt).eventually_lt continuous_const.continuousAt hP
  filter_upwards [h1, h2] with z hz hPz
  exact secondMomentumFlux_eq hz hPz

theorem hasDerivAt_secondEnergyFlux {n : ℕ} {m P y : ℝ} (hy : 0 < y) (hP : m ^ 2 * y < P) :
    HasDerivAt (secondEnergyFlux n m P)
      ((gasDimension n + 2) * P ^ 2 / 2 - (gasDimension n - 1) * P * m ^ 2 * y - 3 * m ^ 4 * y ^ 2) y := by
  have hD : HasDerivAt (fun z : ℝ => (gasDimension n + 2) * P ^ 2 * z / 2 -
      (gasDimension n - 1) * P * m ^ 2 * z ^ 2 / 2 - m ^ 4 * z ^ 3)
      ((gasDimension n + 2) * P ^ 2 / 2 - (gasDimension n - 1) * P * m ^ 2 * y - 3 * m ^ 4 * y ^ 2) y := by
    convert ((((hasDerivAt_id y).const_mul ((gasDimension n + 2) * P ^ 2)).div_const 2).sub
      ((((hasDerivAt_id y).pow 2).const_mul ((gasDimension n - 1) * P * m ^ 2)).div_const 2)).sub
        (((hasDerivAt_id y).pow 3).const_mul (m ^ 4)) using 1
    · rfl
    · simp only [id_eq, Nat.cast_ofNat, mul_one]
      ring
  apply hD.congr_of_eventuallyEq
  have h1 : ∀ᶠ z in 𝓝 y, 0 < z := lt_mem_nhds hy
  have h2 : ∀ᶠ z in 𝓝 y, m ^ 2 * z < P :=
    ((continuous_const.mul continuous_id).continuousAt).eventually_lt continuous_const.continuousAt hP
  filter_upwards [h1, h2] with z hz hPz
  exact fluxChartMaxwellian_second_energy_flux hz hPz

theorem sonicVolume_formula {d m : ℝ} (hd : d + 1 ≠ 0) (hm : m ≠ 0) :
    sonicVolume d m = (d + 2) * momentumFlux m / (2 * (d + 1) * m ^ 2) := by
  unfold sonicVolume downstreamVolume momentumFlux
  field_simp
  ring

theorem sonicVolume_physical {d m : ℝ} (hd : 1 ≤ d) (hm : 0 < m) :
    0 < sonicVolume d m ∧ m ^ 2 * sonicVolume d m < momentumFlux m := by
  have hd1 : 0 < d + 1 := by linarith
  rw [sonicVolume_formula hd1.ne' hm.ne']
  have hP : 0 < momentumFlux m := by unfold momentumFlux; positivity
  constructor
  · positivity
  · have he : momentumFlux m - m ^ 2 *
        ((d + 2) * momentumFlux m / (2 * (d + 1) * m ^ 2)) =
        d * momentumFlux m / (2 * (d + 1)) := by field_simp; ring
    have hp : 0 < d * momentumFlux m / (2 * (d + 1)) := by positivity
    linarith

def sonicMomentumDiffusion (d m : ℝ) : ℝ := m * momentumFlux m * (d - 1) / (d + 1)

def sonicEnergyDiffusion (d m : ℝ) : ℝ :=
  momentumFlux m ^ 2 * (d + 2) * (d - 2) / (4 * (d + 1) ^ 2)

def sonicEulerJ (d m : ℝ) : ℝ :=
  ((d + 2) * momentumFlux m * sonicVolume d m -
    3 * (d + 1) * m ^ 2 * sonicVolume d m ^ 2) / 2

def sonicEulerP (d m : ℝ) : ℝ := (d + 2) ^ 2 * momentumFlux m / (4 * (d + 1) * m)

theorem sonic_secondMomentum_derivative {n : ℕ} {m : ℝ} (hm : 0 < m) :
    deriv (secondMomentumFlux n m (momentumFlux m)) (sonicVolume (gasDimension n) m) =
      sonicMomentumDiffusion (gasDimension n) m := by
  have hp := sonicVolume_physical (gasDimension_ge_one n) hm
  rw [(hasDerivAt_secondMomentumFlux hp.1 hp.2).deriv]
  have hd : gasDimension n + 1 ≠ 0 := by have := gasDimension_ge_one n; linarith
  rw [sonicVolume_formula hd hm.ne']
  unfold sonicMomentumDiffusion
  field_simp
  ring

theorem sonic_secondEnergy_derivative {n : ℕ} {m : ℝ} (hm : 0 < m) :
    deriv (secondEnergyFlux n m (momentumFlux m)) (sonicVolume (gasDimension n) m) =
      sonicEnergyDiffusion (gasDimension n) m := by
  have hp := sonicVolume_physical (gasDimension_ge_one n) hm
  rw [(hasDerivAt_secondEnergyFlux hp.1 hp.2).deriv]
  have hd : gasDimension n + 1 ≠ 0 := by have := gasDimension_ge_one n; linarith
  rw [sonicVolume_formula hd hm.ne']
  unfold sonicEnergyDiffusion
  field_simp
  ring

theorem sonicEulerP_derivative {d m : ℝ} (hd : d + 1 ≠ 0) (hm : m ≠ 0) :
    HasDerivAt (fun P => fluxChartEnergyFlux d (sonicVolume d m) m P)
      (sonicEulerP d m) (momentumFlux m) := by
  have h := ((((hasDerivAt_id (momentumFlux m)).const_mul (d + 2)).mul_const (sonicVolume d m)).sub_const
    ((d + 1) * m ^ 2 * sonicVolume d m ^ 2)).const_mul (m / 2)
  convert h using 1
  · rfl
  · simp only [mul_one]
    rw [sonicVolume_formula hd hm]
    unfold sonicEulerP
    field_simp
    ring

theorem sonicEulerJ_derivative (d m : ℝ) :
    HasDerivAt (fun j => fluxChartEnergyFlux d (sonicVolume d m) j (momentumFlux m))
      (sonicEulerJ d m) m := by
  have h := ((hasDerivAt_id m).div_const 2).mul
    ((hasDerivAt_const m ((d + 2) * momentumFlux m * sonicVolume d m)).sub
      ((((hasDerivAt_id m).pow 2).const_mul (d + 1)).mul_const (sonicVolume d m ^ 2)))
  convert h using 1
  · rfl
  · norm_num only [sonicEulerJ, Pi.sub_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat, mul_one]
    ring

theorem sonic_center_Euler_derivative {d m : ℝ} (hd : d + 1 ≠ 0) (hm : m ≠ 0) :
    HasDerivAt (fun y => fluxChartEnergyFlux d y m (momentumFlux m)) 0 (sonicVolume d m) := by
  have h := ((((hasDerivAt_id (sonicVolume d m)).const_mul ((d + 2) * momentumFlux m)).sub
    (((hasDerivAt_id (sonicVolume d m)).pow 2).const_mul ((d + 1) * m ^ 2)))).const_mul (m / 2)
  convert h using 1
  · rfl
  · norm_num only [Pi.sub_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat, mul_one]
    rw [sonicVolume_formula hd hm]
    field_simp
    ring

theorem sonic_projected_diffusion {d m : ℝ} (hd : d + 1 ≠ 0) (hm : m ≠ 0) :
    sonicEulerP d m * sonicMomentumDiffusion d m - sonicEnergyDiffusion d m = weakDiffusion d m := by
  unfold sonicEulerP sonicMomentumDiffusion sonicEnergyDiffusion weakDiffusion
  field_simp
  ring

def sonicZeroMatrix (d m : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; -sonicMomentumDiffusion d m, 0, 1; -sonicEnergyDiffusion d m, sonicEulerJ d m, sonicEulerP d m]

theorem sonicZeroMatrix_det {d m : ℝ} (hd : d + 1 ≠ 0) (hm : m ≠ 0) :
    (sonicZeroMatrix d m).det = weakDiffusion d m := by
  rw [Matrix.det_fin_three]
  norm_num [sonicZeroMatrix]
  nlinarith [sonic_projected_diffusion hd hm]

theorem sonicZeroMatrix_invertible {d m : ℝ} (hd : 1 ≤ d) (hm : 0 < m) :
    sonicZeroMatrix d m * (sonicZeroMatrix d m)⁻¹ = 1 ∧
      (sonicZeroMatrix d m)⁻¹ * sonicZeroMatrix d m = 1 := by
  have hd1 : d + 1 ≠ 0 := by linarith
  have hdet : IsUnit (sonicZeroMatrix d m).det := by
    rw [sonicZeroMatrix_det hd1 hm.ne']
    exact isUnit_iff_ne_zero.mpr (weakDiffusion_pos hd m).ne'
  exact ⟨Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet⟩

theorem sonicZeroMatrix_inverse_center_entry {d m : ℝ} (hd : 1 ≤ d) (hm : 0 < m) :
    (sonicZeroMatrix d m)⁻¹ 0 2 = 1 / weakDiffusion d m := by
  have hd1 : d + 1 ≠ 0 := by linarith
  rw [Matrix.inv_def, sonicZeroMatrix_det hd1 hm.ne', Matrix.adjugate_fin_three]
  simp [sonicZeroMatrix, Ring.inverse_eq_inv, one_div]

/-- The matrix specified by actual kinetic second-flux and Euler derivatives.
Identifying this with the zero-frequency symbol of the convolution factor is
the separate Fourier/factorization step. -/
def kineticSonicZeroMatrix (n : ℕ) (m : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let d := gasDimension n
  let y := sonicVolume d m
  let P := momentumFlux m
  !![-deriv (secondMassFlux n m P) y, 1, 0;
    -deriv (secondMomentumFlux n m P) y, 0, 1;
    -deriv (secondEnergyFlux n m P) y,
      deriv (fun j => fluxChartEnergyFlux d y j P) m,
      deriv (fun p => fluxChartEnergyFlux d y m p) P]

theorem kineticSonicZeroMatrix_eq {n : ℕ} {m : ℝ} (hm : 0 < m) :
    kineticSonicZeroMatrix n m = sonicZeroMatrix (gasDimension n) m := by
  have hp := sonicVolume_physical (gasDimension_ge_one n) hm
  have hd : gasDimension n + 1 ≠ 0 := by have := gasDimension_ge_one n; linarith
  dsimp only [kineticSonicZeroMatrix]
  rw [(hasDerivAt_secondMassFlux hp.1 hp.2).deriv, sonic_secondMomentum_derivative hm,
    sonic_secondEnergy_derivative hm, (sonicEulerJ_derivative _ _).deriv,
    (sonicEulerP_derivative hd hm.ne').deriv, neg_zero]
  rfl

theorem kineticSonicZeroMatrix_inverse_center_entry {n : ℕ} {m : ℝ} (hm : 0 < m) :
    (kineticSonicZeroMatrix n m)⁻¹ 0 2 = 1 / weakDiffusion (gasDimension n) m := by
  rw [kineticSonicZeroMatrix_eq hm]
  exact sonicZeroMatrix_inverse_center_entry (gasDimension_ge_one n) hm

end BGK

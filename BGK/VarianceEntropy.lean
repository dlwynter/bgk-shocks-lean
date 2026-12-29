module

public import BGK.Maxwellian
public import BGK.Entropy
public import BGK.VelocityMoments

/-!
# Dissipation from a small longitudinal variance

A single quadratic entropy test proves the complementary anisotropy estimate
needed at a density peak. Its exponential tilts just the normal Gaussian to
half its temperature. This avoids needing a separate theorem about minimizing
relative entropy under marginal moment constraints.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory

def varianceEntropyTest {n : ℕ} (u : Velocity n) (T : ℝ) (ξ : Velocity n) : ℝ :=
  Real.log (Real.sqrt 2) - (ξ 0 - u 0) ^ 2 / (2 * T)

def varianceTestTemperature {n : ℕ} (T : ℝ) (i : Fin (n + 1)) : ℝ :=
  if i = 0 then T / 2 else T

theorem varianceTestTemperature_pos {n : ℕ} {T : ℝ} (hT : 0 < T) (i : Fin (n + 1)) :
    0 < varianceTestTemperature T i := by
  unfold varianceTestTemperature
  split_ifs <;> positivity

theorem variance_tilt_eq_product {n : ℕ} (ρ : ℝ) (u : Velocity n) (T : ℝ)
    (ξ : Velocity n) :
    Real.exp (varianceEntropyTest u T ξ) * maxwellian ρ u T ξ =
      ρ * Real.sqrt 2 / Real.sqrt (2 * Real.pi * T) ^ (n + 1) *
        ∏ i, Real.exp (-(ξ i - u i) ^ 2 / (2 * varianceTestTemperature T i)) := by
  have hpair : Real.exp (-(ξ 0 - u 0) ^ 2 / (2 * T)) /
      Real.exp ((ξ 0 - u 0) ^ 2 / (2 * T)) =
      Real.exp (-(ξ 0 - u 0) ^ 2 / (2 * (T / 2))) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  simp only [varianceEntropyTest, maxwellian_eq_product, Real.exp_sub,
    Real.exp_log (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)), Fin.prod_univ_succ,
    varianceTestTemperature, ite_true, Fin.succ_ne_zero, ite_false]
  rw [← hpair]
  ring

theorem variance_tilt_integrable {n : ℕ} (ρ : ℝ) (u : Velocity n) {T : ℝ} (hT : 0 < T) :
    Integrable (fun ξ => Real.exp (varianceEntropyTest u T ξ) * maxwellian ρ u T ξ)
      (velocityMeasure n) := by
  have h := Integrable.fintype_prod (fun i : Fin (n + 1) =>
    shifted_gaussian_integrable (varianceTestTemperature_pos hT i) (u i))
  have heq : (fun ξ => Real.exp (varianceEntropyTest u T ξ) * maxwellian ρ u T ξ) =
      (fun ξ => ρ * Real.sqrt 2 / Real.sqrt (2 * Real.pi * T) ^ (n + 1) *
        ∏ i, Real.exp (-(ξ i - u i) ^ 2 / (2 * varianceTestTemperature T i))) :=
    funext (variance_tilt_eq_product ρ u T)
  rw [heq]
  exact h.const_mul _

theorem variance_tilt_mass {n : ℕ} (ρ : ℝ) (u : Velocity n) {T : ℝ} (hT : 0 < T) :
    (∫ ξ, Real.exp (varianceEntropyTest u T ξ) * maxwellian ρ u T ξ ∂velocityMeasure n) = ρ := by
  have hs : Real.sqrt (2 * Real.pi * T) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hprod := integral_fintype_prod_eq_prod
    (μ := fun _ : Fin (n + 1) => (volume : Measure ℝ))
    (fun (i : Fin (n + 1)) (x : ℝ) =>
      Real.exp (-(x - u i) ^ 2 / (2 * varianceTestTemperature T i)))
  simp only [shifted_gaussian_integral, Fin.prod_univ_succ, varianceTestTemperature,
    ite_true, Fin.succ_ne_zero, ite_false, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  simp only [variance_tilt_eq_product, integral_const_mul, velocityMeasure,
    Fin.prod_univ_succ, varianceTestTemperature, ite_true, Fin.succ_ne_zero, ite_false]
  rw [hprod]
  have hroot : Real.sqrt 2 * Real.sqrt (2 * Real.pi * (T / 2)) = Real.sqrt (2 * Real.pi * T) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  calc
    _ = ρ / Real.sqrt (2 * Real.pi * T) ^ (n + 1) *
        ((Real.sqrt 2 * Real.sqrt (2 * Real.pi * (T / 2))) * Real.sqrt (2 * Real.pi * T) ^ n) := by ring
    _ = ρ := by rw [hroot, ← pow_succ']; exact div_mul_cancel₀ ρ (pow_ne_zero _ hs)

def varianceDissipationConstant : ℝ := Real.log (Real.sqrt 2) - 1 / 4

theorem varianceDissipationConstant_pos : 0 < varianceDissipationConstant := by
  have hs : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hroot : 4 / 3 < Real.sqrt (2 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hinv : (Real.sqrt (2 : ℝ))⁻¹ < 3 / 4 := by
    rw [inv_eq_one_div]
    apply (div_lt_iff₀ hs).mpr
    linarith
  unfold varianceDissipationConstant
  linarith [Real.one_sub_inv_le_log_of_pos hs]

/-- If the longitudinal centered second moment is at most half the isotropic
one, dissipation is at least a fixed positive constant times density. The
Maxwellian correction integrates to zero by the proved Gaussian tilt formula.
-/
theorem dissipation_from_small_longitudinal_variance
    {n : ℕ} (f : Velocity n → ℝ) (u : Velocity n) {ρ T : ℝ}
    (hρ : 0 < ρ) (hT : 0 < T)
    (hf : ∀ᵐ ξ ∂velocityMeasure n, 0 < f ξ)
    (hfInt : Integrable f (velocityMeasure n))
    (hsecondInt : Integrable (fun ξ => (ξ 0 - u 0) ^ 2 * f ξ) (velocityMeasure n))
    (hDInt : Integrable (fun ξ => entropyDissipationDensity (f ξ) (maxwellian ρ u T ξ))
      (velocityMeasure n))
    (hmass : density f = ρ)
    (hvariance : (∫ ξ, (ξ 0 - u 0) ^ 2 * f ξ ∂velocityMeasure n) ≤ ρ * T / 2) :
    varianceDissipationConstant * ρ ≤
      ∫ ξ, entropyDissipationDensity (f ξ) (maxwellian ρ u T ξ) ∂velocityMeasure n := by
  have hφ : (fun ξ => varianceEntropyTest u T ξ * f ξ) =
      (fun ξ => Real.log (Real.sqrt 2) * f ξ - ((ξ 0 - u 0) ^ 2 * f ξ) / (2 * T)) := by
    funext ξ
    unfold varianceEntropyTest
    ring
  have hφInt : Integrable (fun ξ => varianceEntropyTest u T ξ * f ξ) (velocityMeasure n) := by
    rw [hφ]
    exact (hfInt.const_mul _).sub (hsecondInt.div_const _)
  have hc : (fun ξ => (Real.exp (varianceEntropyTest u T ξ) - 1) * maxwellian ρ u T ξ) =
      (fun ξ => Real.exp (varianceEntropyTest u T ξ) * maxwellian ρ u T ξ - maxwellian ρ u T ξ) := by
    funext ξ
    ring
  have hcInt : Integrable
      (fun ξ => (Real.exp (varianceEntropyTest u T ξ) - 1) * maxwellian ρ u T ξ)
      (velocityMeasure n) := by
    rw [hc]
    exact (variance_tilt_integrable ρ u hT).sub (maxwellian_integrable ρ u hT)
  have hcZero : (∫ ξ, (Real.exp (varianceEntropyTest u T ξ) - 1) * maxwellian ρ u T ξ
      ∂velocityMeasure n) = 0 := by
    rw [hc, integral_sub (variance_tilt_integrable ρ u hT) (maxwellian_integrable ρ u hT),
      variance_tilt_mass ρ u hT, show (∫ ξ, maxwellian ρ u T ξ ∂velocityMeasure n) = ρ from
        maxwellian_mass ρ u hT]
    ring
  have hdual := integral_entropy_test (velocityMeasure n) f (maxwellian ρ u T)
    (varianceEntropyTest u T) hf (Filter.Eventually.of_forall (maxwellian_pos hρ hT u))
    (hφInt.sub hcInt) hDInt
  rw [integral_sub hφInt hcInt, hcZero, sub_zero, hφ,
    integral_sub (hfInt.const_mul _) (hsecondInt.div_const _), integral_const_mul, integral_div] at hdual
  change Real.log (Real.sqrt 2) * density f -
    (∫ ξ, (ξ 0 - u 0) ^ 2 * f ξ ∂velocityMeasure n) / (2 * T) ≤ _ at hdual
  rw [hmass] at hdual
  have hnormalized : (∫ ξ, (ξ 0 - u 0) ^ 2 * f ξ ∂velocityMeasure n) / (2 * T) ≤ ρ / 4 := by
    apply (div_le_iff₀ (show 0 < 2 * T by positivity)).mpr
    linarith
  unfold varianceDissipationConstant
  nlinarith

/-- The variance estimate instantiated at a genuine admissible profile.
Strict positivity and all first/second-moment integrability are derived from
admissibility. Conservation of the normal momentum flux, represented here by
the upper bound `p`, and integrability of dissipation remain explicit inputs. -/
theorem AdmissibleProfile.dissipation_of_large_pressure
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f)
    (a : ℝ) {p : ℝ}
    (hflux : (∫ ξ, (ξ 0) ^ 2 * f a ξ ∂velocityMeasure n) ≤ p)
    (hpressure : 2 * p ≤ density (f a) * temperature (f a))
    (hDInt : Integrable (fun ξ => entropyDissipationDensity (f a ξ) (maxwellianSource f a ξ))
      (velocityMeasure n)) :
    varianceDissipationConstant * density (f a) ≤
      ∫ ξ, entropyDissipationDensity (f a ξ) (maxwellianSource f a ξ) ∂velocityMeasure n := by
  apply dissipation_from_small_longitudinal_variance (f a) (meanVelocity (f a))
    (hf.positive_density a) (hf.positive_temperature a) (hf.positive a) (hf.integrable a)
    ((hf.finite_mass a).coordinate_second_integrable 0 (meanVelocity (f a) 0)) hDInt rfl
  have h := centered_coordinate_second_moment_le (hf.finite_mass a) (hf.positive_density a) 0
  linarith

end BGK

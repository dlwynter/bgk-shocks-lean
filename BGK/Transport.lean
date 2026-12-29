module

public import BGK.Model

/-!
# Positive transport and persistence of a density peak

The free-flight lower bounds follow from the actual mild profile definition.
The peak theorem assumes only a bound on the mass in a slow-velocity strip;
it proves the one-sided persistence interval instead of assuming it.
Deriving the strip bound uniformly from BGK remains a separate task.
-/

@[expose] public noncomputable section

namespace BGK

open MeasureTheory Set

theorem velocityWeight_ge_one {n : ℕ} (ξ : Velocity n) : 1 ≤ velocityWeight ξ := by
  unfold velocityWeight
  nlinarith [Real.sqrt_nonneg (squaredSpeed ξ), sq_nonneg (Real.sqrt (squaredSpeed ξ))]

theorem finiteWeightedMass.integrable {n : ℕ} {g : Velocity n → ℝ}
    (hg : finiteWeightedMass g) : Integrable g (velocityMeasure n) := by
  apply hg.2.mono' hg.1.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun ξ => by
    rw [Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_right (velocityWeight_ge_one ξ) (abs_nonneg (g ξ)))

theorem AdmissibleProfile.integrable {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ}
    (hf : AdmissibleProfile n Ma f) (x : ℝ) : Integrable (f x) (velocityMeasure n) :=
  (hf.finite_mass x).integrable

theorem AdmissibleProfile.free_flight_forward
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f)
    {a b : ℝ} (hab : a ≤ b) :
    ∀ᵐ ξ ∂velocityMeasure n, 0 < ξ 0 →
      Real.exp (-(b - a) / ξ 0) * f a ξ ≤ f b ξ := by
  filter_upwards [hf.characteristic_identity a b] with ξ hξ
  intro hv
  rw [hξ (ne_of_gt hv)]
  have hsource : ∀ t, 0 ≤ characteristicSource f b ξ t := by
    intro t
    exact mul_nonneg (div_nonneg (Real.exp_pos _).le hv.le)
      (maxwellian_pos (hf.positive_density t) (hf.positive_temperature t) _ _).le
  linarith [intervalIntegral.integral_nonneg_of_forall (μ := volume) hab hsource]

theorem AdmissibleProfile.free_flight_backward
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f)
    {a b : ℝ} (hab : a ≤ b) :
    ∀ᵐ ξ ∂velocityMeasure n, ξ 0 < 0 →
      Real.exp (-(b - a) / (-ξ 0)) * f b ξ ≤ f a ξ := by
  filter_upwards [hf.characteristic_identity b a] with ξ hξ
  intro hv
  have he : -(a - b) / ξ 0 = -(b - a) / (-ξ 0) := by ring
  rw [hξ (ne_of_lt hv), he]
  have hsource : ∀ t, 0 ≤ -characteristicSource f a ξ t := by
    intro t
    have hm := (maxwellian_pos (hf.positive_density t) (hf.positive_temperature t)
      (meanVelocity (f t)) ξ).le
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hv.le) hm)
  have hi := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab hsource
  rw [intervalIntegral.integral_neg] at hi
  rw [intervalIntegral.integral_symm]
  linarith

/-- Strict positivity follows from positive Maxwellian production along a
nontrivial characteristic. The stationary-velocity hyperplane is null. -/
theorem AdmissibleProfile.positive
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f)
    (a : ℝ) : ∀ᵐ ξ ∂velocityMeasure n, 0 < f a ξ := by
  have hzero : ∀ᵐ ξ ∂velocityMeasure n, ξ 0 ≠ 0 :=
    Measure.ae_eval_ne (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0 0
  filter_upwards [hzero, hf.nonnegative (a - 1), hf.nonnegative (a + 1),
    hf.characteristic_identity (a - 1) a, hf.characteristic_identity (a + 1) a,
    hf.characteristic_integrable (a - 1) a, hf.characteristic_integrable (a + 1) a]
    with ξ hv hm hp hforward hbackward hIntForward hIntBackward
  rcases lt_or_gt_of_ne hv with hvneg | hvpos
  · have hsource : ∀ t, 0 < -characteristicSource f a ξ t := by
      intro t
      apply neg_pos.mpr
      exact mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg (Real.exp_pos _) hvneg)
        (maxwellian_pos (hf.positive_density t) (hf.positive_temperature t) _ _)
    have hi := intervalIntegral.intervalIntegral_pos_of_pos (hIntBackward hv).symm.neg
      hsource (show a < a + 1 by linarith)
    rw [hbackward hv, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (Real.exp_pos _).le hp) hi
  · have hsource : ∀ t, 0 < characteristicSource f a ξ t := by
      intro t
      exact mul_pos (div_pos (Real.exp_pos _) hvpos)
        (maxwellian_pos (hf.positive_density t) (hf.positive_temperature t) _ _)
    have hi := intervalIntegral.intervalIntegral_pos_of_pos (hIntForward hv)
      hsource (show a - 1 < a by linarith)
    rw [hforward hv]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (Real.exp_pos _).le hm) hi

def rightVelocities {n : ℕ} (ε : ℝ) : Set (Velocity n) := {ξ | ε ≤ ξ 0}
def leftVelocities {n : ℕ} (ε : ℝ) : Set (Velocity n) := {ξ | ξ 0 ≤ -ε}
def slowVelocities {n : ℕ} (ε : ℝ) : Set (Velocity n) := {ξ | |ξ 0| < ε}

theorem measurableSet_rightVelocities {n : ℕ} (ε : ℝ) :
    MeasurableSet (@rightVelocities n ε) :=
  measurableSet_le measurable_const (measurable_pi_apply 0)

theorem measurableSet_leftVelocities {n : ℕ} (ε : ℝ) :
    MeasurableSet (@leftVelocities n ε) :=
  measurableSet_le (measurable_pi_apply 0) measurable_const

theorem measurableSet_slowVelocities {n : ℕ} (ε : ℝ) :
    MeasurableSet (@slowVelocities n ε) :=
  measurableSet_lt ((continuous_apply 0).abs.measurable) measurable_const

theorem AdmissibleProfile.density_ge_right_mass
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f)
    (a : ℝ) {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) (htε : t ≤ ε) :
    Real.exp (-1) * (∫ ξ in rightVelocities ε, f a ξ ∂velocityMeasure n) ≤
      density (f (a + t)) := by
  rw [← integral_const_mul]
  apply le_trans (integral_mono_ae ((hf.integrable a).const_mul _).integrableOn
    (hf.integrable (a + t)).integrableOn ?_)
    (setIntegral_le_integral (hf.integrable (a + t)) (hf.nonnegative (a + t)))
  filter_upwards [ae_restrict_of_ae (hf.free_flight_forward (show a ≤ a + t by linarith)),
    ae_restrict_of_ae (hf.nonnegative a), ae_restrict_mem (measurableSet_rightVelocities ε)]
    with ξ hflight hnonneg hξ
  have hv : 0 < ξ 0 := lt_of_lt_of_le hε hξ
  have hexp : Real.exp (-1) ≤ Real.exp (-((a + t) - a) / ξ 0) := by
    apply Real.exp_le_exp.mpr
    apply (le_div_iff₀ hv).mpr
    change ε ≤ ξ 0 at hξ
    linarith
  exact (mul_le_mul_of_nonneg_right hexp hnonneg).trans (hflight hv)

theorem AdmissibleProfile.density_ge_left_mass
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f)
    (a : ℝ) {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) (htε : t ≤ ε) :
    Real.exp (-1) * (∫ ξ in leftVelocities ε, f a ξ ∂velocityMeasure n) ≤
      density (f (a - t)) := by
  rw [← integral_const_mul]
  apply le_trans (integral_mono_ae ((hf.integrable a).const_mul _).integrableOn
    (hf.integrable (a - t)).integrableOn ?_)
    (setIntegral_le_integral (hf.integrable (a - t)) (hf.nonnegative (a - t)))
  filter_upwards [ae_restrict_of_ae (hf.free_flight_backward (show a - t ≤ a by linarith)),
    ae_restrict_of_ae (hf.nonnegative a), ae_restrict_mem (measurableSet_leftVelocities ε)]
    with ξ hflight hnonneg hξ
  have hv : ξ 0 < 0 := by change ξ 0 ≤ -ε at hξ; linarith
  have hexp : Real.exp (-1) ≤ Real.exp (-(a - (a - t)) / (-ξ 0)) := by
    apply Real.exp_le_exp.mpr
    apply (le_div_iff₀ (neg_pos.mpr hv)).mpr
    change ξ 0 ≤ -ε at hξ
    linarith
  exact (mul_le_mul_of_nonneg_right hexp hnonneg).trans (hflight hv)

theorem mass_split_by_velocity {n : ℕ} {g : Velocity n → ℝ}
    (hg : Integrable g (velocityMeasure n)) {ε : ℝ} (hε : 0 < ε) :
    (∫ ξ in slowVelocities ε, g ξ ∂velocityMeasure n) +
      ((∫ ξ in leftVelocities ε, g ξ ∂velocityMeasure n) +
       (∫ ξ in rightVelocities ε, g ξ ∂velocityMeasure n)) = density g := by
  have hcompl : (@slowVelocities n ε)ᶜ = leftVelocities ε ∪ rightVelocities ε := by
    ext ξ
    simp only [slowVelocities, leftVelocities, rightVelocities, mem_compl_iff,
      mem_ofPred_eq, mem_union, abs_lt, not_and_or, not_lt]
  have hdisj : Disjoint (@leftVelocities n ε) (rightVelocities ε) := by
    apply Set.disjoint_left.mpr
    intro ξ hl hr
    change ξ 0 ≤ -ε at hl
    change ε ≤ ξ 0 at hr
    linarith
  rw [← setIntegral_union hdisj (measurableSet_rightVelocities ε) hg.integrableOn hg.integrableOn,
    ← hcompl]
  exact integral_add_compl (measurableSet_slowVelocities ε) hg

/-- If at most a quarter of the density lies at speeds below `ε`, a fixed
fraction of the density persists for distance `ε` in at least one direction.
No peak-persistence hypothesis is used. In the a priori argument the remaining
strip estimate will permit `ε = κ / sqrt H` at a density maximum `H`. -/
theorem AdmissibleProfile.density_peak_persists
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f)
    (a : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hslow : (∫ ξ in slowVelocities ε, f a ξ ∂velocityMeasure n) ≤ density (f a) / 4) :
    (∀ t ∈ Icc 0 ε, 3 * Real.exp (-1) / 8 * density (f a) ≤ density (f (a + t))) ∨
    (∀ t ∈ Icc 0 ε, 3 * Real.exp (-1) / 8 * density (f a) ≤ density (f (a - t))) := by
  have hsplit := mass_split_by_velocity (hf.integrable a) hε
  have hside : 3 * density (f a) / 8 ≤ ∫ ξ in rightVelocities ε, f a ξ ∂velocityMeasure n ∨
      3 * density (f a) / 8 ≤ ∫ ξ in leftVelocities ε, f a ξ ∂velocityMeasure n := by
    by_contra h
    push Not at h
    linarith
  rcases hside with hr | hl
  · left
    intro t ht
    have h := mul_le_mul_of_nonneg_left hr (Real.exp_pos (-1)).le
    nlinarith [hf.density_ge_right_mass a hε ht.1 ht.2]
  · right
    intro t ht
    have h := mul_le_mul_of_nonneg_left hl (Real.exp_pos (-1)).le
    nlinarith [hf.density_ge_left_mass a hε ht.1 ht.2]

end BGK

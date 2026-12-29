module

public import BGK.Transport
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Transfer of source bounds through the actual mild transport equation

The finite characteristic identity gives an upper bound with a decaying
incoming term. Bounded total mass removes that term on bounded velocity
strips. No pointwise bound on the incoming distribution is assumed.
-/

@[expose] public noncomputable section

namespace BGK

open MeasureTheory Filter Set
open scoped Topology

def flightKernel (c v t : ℝ) : ℝ := Real.exp (-(c - t) / v) / v

theorem continuous_flightKernel (c v : ℝ) : Continuous (flightKernel c v) := by
  unfold flightKernel
  fun_prop

theorem integral_flightKernel (a b c v : ℝ) :
    (∫ t in a..b, flightKernel c v t) =
      Real.exp (-(c - b) / v) - Real.exp (-(c - a) / v) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
    ((continuous_flightKernel c v).intervalIntegrable a b)
  intro t _
  have h := (((hasDerivAt_id t).const_sub c).neg.div_const v).exp
  convert h using 1 <;> simp [flightKernel]
  ring

theorem AdmissibleProfile.upper_flight_forward
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f)
    (a : ℝ) {L : ℝ} (hL : 0 ≤ L) (S : Set (Velocity n)) (E : Velocity n → ℝ)
    (hE : ∀ ξ ∈ S, 0 ≤ E ξ)
    (hsource : ∀ t ξ, ξ ∈ S → maxwellianSource f t ξ ≤ E ξ) :
    ∀ᵐ ξ ∂velocityMeasure n, ξ ∈ S → 0 < ξ 0 →
      f a ξ ≤ Real.exp (-L / ξ 0) * f (a - L) ξ + E ξ := by
  filter_upwards [hf.characteristic_identity (a - L) a,
    hf.characteristic_integrable (a - L) a] with ξ hchar hInt
  intro hξ hv
  have hkInt := ((continuous_flightKernel a (ξ 0)).mul_const (E ξ)).intervalIntegrable
    (μ := volume) (a - L) a
  have hbound := intervalIntegral.integral_mono_on (show a - L ≤ a by linarith)
    (hInt hv.ne') hkInt (fun t _ =>
      mul_le_mul_of_nonneg_left (hsource t ξ hξ) (div_nonneg (Real.exp_pos _).le hv.le))
  rw [intervalIntegral.integral_mul_const, integral_flightKernel] at hbound
  simp only [sub_self, neg_zero, zero_div, Real.exp_zero] at hbound
  have hexp : 0 ≤ Real.exp (-(a - (a - L)) / ξ 0) * E ξ :=
    mul_nonneg (Real.exp_pos _).le (hE ξ hξ)
  rw [hchar hv.ne', show a - (a - L) = L by ring] at *
  linarith

theorem AdmissibleProfile.upper_flight_backward
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f)
    (a : ℝ) {L : ℝ} (hL : 0 ≤ L) (S : Set (Velocity n)) (E : Velocity n → ℝ)
    (hE : ∀ ξ ∈ S, 0 ≤ E ξ)
    (hsource : ∀ t ξ, ξ ∈ S → maxwellianSource f t ξ ≤ E ξ) :
    ∀ᵐ ξ ∂velocityMeasure n, ξ ∈ S → ξ 0 < 0 →
      f a ξ ≤ Real.exp (-L / (-ξ 0)) * f (a + L) ξ + E ξ := by
  filter_upwards [hf.characteristic_identity (a + L) a,
    hf.characteristic_integrable (a + L) a] with ξ hchar hInt
  intro hξ hv
  have hkInt := ((continuous_flightKernel a (ξ 0)).neg.mul_const (E ξ)).intervalIntegrable
    (μ := volume) a (a + L)
  have hbound := intervalIntegral.integral_mono_on (show a ≤ a + L by linarith)
    (hInt hv.ne).symm.neg hkInt (fun t _ => by
      change -(flightKernel a (ξ 0) t * maxwellianSource f t ξ) ≤
        -flightKernel a (ξ 0) t * E ξ
      have hk : 0 ≤ -flightKernel a (ξ 0) t :=
        neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hv.le)
      nlinarith [mul_le_mul_of_nonneg_left (hsource t ξ hξ) hk])
  simp only [Pi.neg_apply] at hbound
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_neg, integral_flightKernel] at hbound
  simp only [sub_self, neg_zero, zero_div, Real.exp_zero] at hbound
  have hexp : 0 ≤ Real.exp (-(a - (a + L)) / ξ 0) * E ξ :=
    mul_nonneg (Real.exp_pos _).le (hE ξ hξ)
  have he : -(a - (a + L)) / ξ 0 = -L / (-ξ 0) := by ring
  rw [hchar hv.ne, intervalIntegral.integral_symm, he]
  rw [he] at hbound hexp
  linarith

theorem nonpositive_of_exponential_bounds {J H B : ℝ} (hB : 0 < B)
    (hbound : ∀ L : ℝ, 0 ≤ L → J ≤ Real.exp (-L / B) * H) : J ≤ 0 := by
  have hlim : Tendsto (fun L : ℝ => Real.exp (-L / B) * H) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const hB)).mul_const H
    simpa only [id_eq, Function.comp_def, neg_div, zero_mul] using h
  exact ge_of_tendsto hlim (eventually_atTop.2 ⟨0, fun L hL => hbound L hL⟩)

theorem positive_excess_integrable {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {g E : α → ℝ} (hg : Integrable g μ) (hgm : Measurable g) (hEm : Measurable E)
    (hg0 : ∀ᵐ ξ ∂μ, 0 ≤ g ξ) (hE0 : ∀ᵐ ξ ∂μ, 0 ≤ E ξ) :
    Integrable (fun ξ => max (g ξ - E ξ) 0) μ := by
  have hm : Measurable (fun ξ => max (g ξ - E ξ) 0) := (hgm.sub hEm).sup measurable_const
  apply hg.mono_nonneg hm.aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun ξ => le_max_right _ _)
  · filter_upwards [hg0, hE0] with ξ hgξ hEξ
    exact max_le (sub_le_self _ hEξ) hgξ

/-- A decaying incoming term with uniformly bounded integral cannot leave a
positive excess above an envelope. No pointwise incoming bound is needed. -/
theorem ae_le_of_damped_incoming {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (g E : α → ℝ) (incoming : ℝ → α → ℝ) {B H : ℝ} (hB : 0 < B)
    (hg : Integrable g μ) (hgm : Measurable g) (hEm : Measurable E)
    (hg0 : ∀ᵐ ξ ∂μ, 0 ≤ g ξ) (hE0 : ∀ᵐ ξ ∂μ, 0 ≤ E ξ)
    (hinInt : ∀ L, Integrable (incoming L) μ)
    (hin0 : ∀ L, ∀ᵐ ξ ∂μ, 0 ≤ incoming L ξ)
    (hinMass : ∀ L, (∫ ξ, incoming L ξ ∂μ) ≤ H)
    (hflight : ∀ L, 0 ≤ L → ∀ᵐ ξ ∂μ,
      g ξ ≤ Real.exp (-L / B) * incoming L ξ + E ξ) :
    ∀ᵐ ξ ∂μ, g ξ ≤ E ξ := by
  have heInt := positive_excess_integrable μ hg hgm hEm hg0 hE0
  have hnonneg : ∀ᵐ ξ ∂μ, 0 ≤ max (g ξ - E ξ) 0 :=
    Filter.Eventually.of_forall (fun ξ => le_max_right _ _)
  have hbound : ∀ L : ℝ, 0 ≤ L → (∫ ξ, max (g ξ - E ξ) 0 ∂μ) ≤ Real.exp (-L / B) * H := by
    intro L hL
    have hmono := integral_mono_ae heInt ((hinInt L).const_mul (Real.exp (-L / B))) (by
      filter_upwards [hflight L hL, hin0 L] with ξ hξ hinξ
      exact max_le (by linarith) (mul_nonneg (Real.exp_pos _).le hinξ))
    rw [integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left (hinMass L) (Real.exp_pos _).le)
  have hz : (∫ ξ, max (g ξ - E ξ) 0 ∂μ) = 0 :=
    le_antisymm (nonpositive_of_exponential_bounds hB hbound) (integral_nonneg_of_ae hnonneg)
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg heInt).mp hz
  filter_upwards [hae] with ξ hξ
  have h := le_max_left (g ξ - E ξ) 0
  change max (g ξ - E ξ) 0 = 0 at hξ
  linarith

theorem AdmissibleProfile.source_bound_on_velocity_strip
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f)
    (a : ℝ) {H B : ℝ} (hB : 0 < B) (hmass : ∀ x, density (f x) ≤ H)
    (S : Set (Velocity n)) (hS : MeasurableSet S) (E : Velocity n → ℝ)
    (hEm : Measurable E) (hE : ∀ ξ, 0 ≤ E ξ)
    (hsource : ∀ t ξ, ξ ∈ S → maxwellianSource f t ξ ≤ E ξ) :
    ∀ᵐ ξ ∂velocityMeasure n, ξ ∈ S → |ξ 0| ≤ B → f a ξ ≤ E ξ := by
  let A : Set (Velocity n) := S ∩ {ξ | |ξ 0| ≤ B}
  have hA : MeasurableSet A := hS.inter
    (measurableSet_le (continuous_abs.comp (continuous_apply 0)).measurable measurable_const)
  let incoming : ℝ → Velocity n → ℝ := fun L ξ => f (a - L) ξ + f (a + L) ξ
  have hinInt : ∀ L, Integrable (incoming L) (velocityMeasure n) := by
    intro L
    simpa only [incoming, Pi.add_def] using (hf.integrable (a - L)).add (hf.integrable (a + L))
  have hin0 : ∀ L, ∀ᵐ ξ ∂velocityMeasure n, 0 ≤ incoming L ξ := by
    intro L
    filter_upwards [hf.nonnegative (a - L), hf.nonnegative (a + L)] with ξ hm hp
    exact add_nonneg hm hp
  have hinMass : ∀ L, (∫ ξ in A, incoming L ξ ∂velocityMeasure n) ≤ 2 * H := by
    intro L
    calc
      _ ≤ ∫ ξ, incoming L ξ ∂velocityMeasure n := setIntegral_le_integral (hinInt L) (hin0 L)
      _ = density (f (a - L)) + density (f (a + L)) :=
        integral_add (hf.integrable (a - L)) (hf.integrable (a + L))
      _ ≤ 2 * H := by linarith [hmass (a - L), hmass (a + L)]
  have hzero : ∀ᵐ ξ ∂velocityMeasure n, ξ 0 ≠ 0 :=
    Measure.ae_eval_ne (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0 0
  have hflight : ∀ L, 0 ≤ L → ∀ᵐ ξ ∂(velocityMeasure n).restrict A,
      f a ξ ≤ Real.exp (-L / B) * incoming L ξ + E ξ := by
    intro L hL
    filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae hzero,
      ae_restrict_of_ae (hf.upper_flight_forward a hL S E (fun ξ _ => hE ξ) hsource),
      ae_restrict_of_ae (hf.upper_flight_backward a hL S E (fun ξ _ => hE ξ) hsource),
      ae_restrict_of_ae (hf.nonnegative (a - L)), ae_restrict_of_ae (hf.nonnegative (a + L))]
      with ξ hξ hv hforward hbackward hm hp
    have habs : 0 < |ξ 0| := abs_pos.mpr hv
    have hexp : Real.exp (-L / |ξ 0|) ≤ Real.exp (-L / B) := by
      apply Real.exp_le_exp.mpr
      apply (div_le_div_iff₀ habs hB).mpr
      have hvB : |ξ 0| ≤ B := hξ.2
      nlinarith
    have hsum0 : 0 ≤ incoming L ξ := add_nonneg hm hp
    have hscaled := mul_le_mul_of_nonneg_right hexp hsum0
    rcases lt_or_gt_of_ne hv with hvneg | hvpos
    · have h := hbackward hξ.1 hvneg
      rw [abs_of_neg hvneg] at hscaled
      have hmore := mul_nonneg (Real.exp_pos (-L / (-ξ 0))).le hm
      dsimp [incoming] at *
      nlinarith
    · have h := hforward hξ.1 hvpos
      rw [abs_of_pos hvpos] at hscaled
      have hmore := mul_nonneg (Real.exp_pos (-L / ξ 0)).le hp
      dsimp [incoming] at *
      nlinarith
  have hle := ae_le_of_damped_incoming ((velocityMeasure n).restrict A) (f a) E incoming hB
    (hf.integrable a).integrableOn (hf.finite_mass a).1 hEm (ae_restrict_of_ae (hf.nonnegative a))
    (Filter.Eventually.of_forall hE) (fun L => (hinInt L).integrableOn)
    (fun L => ae_restrict_of_ae (hin0 L)) hinMass hflight
  rw [ae_restrict_iff' hA] at hle
  filter_upwards [hle] with ξ hξ
  intro hξS hξB
  exact hξ ⟨hξS, hξB⟩

/-- Every measurable nonnegative source envelope passes to the profile, on
any measurable velocity region, provided total mass is uniformly bounded. -/
theorem AdmissibleProfile.source_bound
    {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f)
    (a : ℝ) {H : ℝ} (hmass : ∀ x, density (f x) ≤ H)
    (S : Set (Velocity n)) (hS : MeasurableSet S) (E : Velocity n → ℝ)
    (hEm : Measurable E) (hE : ∀ ξ, 0 ≤ E ξ)
    (hsource : ∀ t ξ, ξ ∈ S → maxwellianSource f t ξ ≤ E ξ) :
    ∀ᵐ ξ ∂velocityMeasure n, ξ ∈ S → f a ξ ≤ E ξ := by
  have hall : ∀ᵐ ξ ∂velocityMeasure n, ∀ k : ℕ, ξ ∈ S → |ξ 0| ≤ (k : ℝ) + 1 → f a ξ ≤ E ξ := by
    apply ae_all_iff.mpr
    intro k
    exact hf.source_bound_on_velocity_strip a (by positivity) hmass S hS E hEm hE hsource
  filter_upwards [hall] with ξ hξ
  intro hξS
  obtain ⟨k, hk⟩ := exists_nat_gt |ξ 0|
  exact hξ k hξS (by linarith)

end BGK

module

public import BGK.Entropy
public import BGK.MomentBounds
public import BGK.ScalarBounds

/-!
# The heat-tail/entropy mechanism of the density bound

This is the generic analytic mechanism. `MaxwellianEntropy` proves the
correction bound for the actual Maxwellian, and `ProfileDissipation` supplies
the profile's positivity, second-moment integrability and small-core estimate.
`ProfileTails` derives third-moment tails from explicit state ceilings. The
spatial entropy budget and uniform control of those ceilings remain unproved.
-/

@[expose] public noncomputable section

namespace BGK

open MeasureTheory

theorem outside_energy_from_third_moment
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (s f : α → ℝ)
    {r₀ R q : ℝ} (hR : 0 < R) (horder : r₀ ≤ R)
    (hs : ∀ᵐ x ∂μ, 0 ≤ s x) (hf : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hcoreInt : Integrable (fun x => thirdMomentCore r₀ (s x) (f x)) μ)
    (hmiddleInt : Integrable (fun x => thirdMomentMiddle r₀ R (s x) (f x)) μ)
    (htailInt : Integrable (fun x => thirdMomentTail R (s x) (f x)) μ)
    (houtsideInt : Integrable (fun x => secondMomentOutside r₀ (s x) (f x)) μ)
    (hheat : q ≤ ∫ x, s x ^ 3 * f x ∂μ)
    (hcore : (∫ x, thirdMomentCore r₀ (s x) (f x) ∂μ) ≤ q / 4)
    (htail : (∫ x, thirdMomentTail R (s x) (f x) ∂μ) ≤ q / 4) :
    q / (2 * R) ≤ ∫ x, secondMomentOutside r₀ (s x) (f x) ∂μ := by
  have hsplit : (∫ x, s x ^ 3 * f x ∂μ) =
      (∫ x, thirdMomentCore r₀ (s x) (f x) ∂μ) +
      (∫ x, thirdMomentMiddle r₀ R (s x) (f x) ∂μ) +
      ∫ x, thirdMomentTail R (s x) (f x) ∂μ := by
    calc
      _ = ∫ x, thirdMomentCore r₀ (s x) (f x) +
          thirdMomentMiddle r₀ R (s x) (f x) + thirdMomentTail R (s x) (f x) ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x => third_moment_decomposition horder)
      _ = _ := by
        have hcm : Integrable (fun x => thirdMomentCore r₀ (s x) (f x) +
            thirdMomentMiddle r₀ R (s x) (f x)) μ := by
          simpa only [Pi.add_def] using hcoreInt.add hmiddleInt
        rw [integral_add hcm htailInt, integral_add hcoreInt hmiddleInt]
  rw [hsplit] at hheat
  exact energy_outside_core hR hheat hcore htail
    (integral_middle_moment_bound μ s f hR.le hs hf hmiddleInt houtsideInt)

def heatEntropyTest (r₀ θ s : ℝ) : ℝ := if r₀ ≤ s then s ^ 2 / (4 * θ) else 0

theorem heatEntropyTest_mul (r₀ θ s f : ℝ) :
    heatEntropyTest r₀ θ s * f = secondMomentOutside r₀ s f / (4 * θ) := by
  unfold heatEntropyTest secondMomentOutside
  split_ifs <;> ring

/-- The nonlinear heat-tail estimate: substantial third moment, a small core
and tail, and a Maxwellian correction bound force dissipation of order `r/R`.
Here `B` bounds `r θ`; in the manuscript `R` is of order `√log(e+H)`.
-/
theorem dissipation_from_heat_tail
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (s f M : α → ℝ)
    {r₀ R q r θ B : ℝ} (hR : 0 < R) (horder : r₀ ≤ R)
    (hθ : 0 < θ) (hB : 0 < B) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hs : ∀ᵐ x ∂μ, 0 ≤ s x) (hf : ∀ᵐ x ∂μ, 0 < f x) (hM : ∀ᵐ x ∂μ, 0 < M x)
    (hcoreInt : Integrable (fun x => thirdMomentCore r₀ (s x) (f x)) μ)
    (hmiddleInt : Integrable (fun x => thirdMomentMiddle r₀ R (s x) (f x)) μ)
    (htailInt : Integrable (fun x => thirdMomentTail R (s x) (f x)) μ)
    (houtsideInt : Integrable (fun x => secondMomentOutside r₀ (s x) (f x)) μ)
    (hDInt : Integrable (fun x => entropyDissipationDensity (f x) (M x)) μ)
    (hcorrectionInt : Integrable
      (fun x => (Real.exp (heatEntropyTest r₀ θ (s x)) - 1) * M x) μ)
    (hheat : q ≤ ∫ x, s x ^ 3 * f x ∂μ)
    (hcore : (∫ x, thirdMomentCore r₀ (s x) (f x) ∂μ) ≤ q / 4)
    (htail : (∫ x, thirdMomentTail R (s x) (f x) ∂μ) ≤ q / 4)
    (htemperature : r * θ ≤ B)
    (hcorrection : (∫ x, (Real.exp (heatEntropyTest r₀ θ (s x)) - 1) * M x ∂μ) ≤
      q * r / (16 * B * R)) :
    q * r / (16 * B * R) ≤ ∫ x, entropyDissipationDensity (f x) (M x) ∂μ := by
  have hf₀ : ∀ᵐ x ∂μ, 0 ≤ f x := hf.mono (fun _ h => h.le)
  have henergy := outside_energy_from_third_moment μ s f hR horder hs hf₀
    hcoreInt hmiddleInt htailInt houtsideInt hheat hcore htail
  have hid : (fun x => heatEntropyTest r₀ θ (s x) * f x) =
      (fun x => secondMomentOutside r₀ (s x) (f x) / (4 * θ)) := by
    funext x
    exact heatEntropyTest_mul r₀ θ (s x) (f x)
  have htestInt : Integrable (fun x => heatEntropyTest r₀ θ (s x) * f x) μ := by
    rw [hid]
    exact houtsideInt.div_const (4 * θ)
  have hdual := integral_entropy_test μ f M (fun x => heatEntropyTest r₀ θ (s x))
    hf hM (htestInt.sub hcorrectionInt) hDInt
  rw [integral_sub htestInt hcorrectionInt, hid, integral_div] at hdual
  exact dissipation_from_heat hθ hR hB hr hq henergy htemperature hdual hcorrection

end BGK

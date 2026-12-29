module

public import BGK.WeightedInverseActual
public import BGK.WeightedInverseDistribution
public import BGK.FourierSobolevInverse

/-! # An integrable inverse-kernel representative for the actual sonic symbol

The Fourier convention is Mathlib's `exp (-2π i x k)`. The actual sonic inverse correction
has an integrable Fourier transform. This is a constructed representative, with the
classical derivatives and square-integrability hypotheses discharged for BGK.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory FourierTransform
open scoped Topology ENNReal

theorem fourier_l2FrequencyDistribution_memL1 {f f' f'' : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hf' : MemLp f' 2 volume) (hf'' : MemLp f'' 2 volume)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hd' : ∀ x, HasDerivAt f' (f'' x) x) :
    ∃ w : Lp ℂ 1 (volume : Measure ℝ),
      𝓕 (l2FrequencyDistribution f hf) = (w : TemperedDistribution ℝ ℂ) :=
  fourier_memL1_of_laplacian_L2 (by simp) (l2FrequencyDistribution f hf)
    (hf.toLp f) (hf''.toLp f'') rfl (l2FrequencyDistribution_laplacian hf hf' hf'' hd hd')

/-- The actual inverse-symbol correction has an `L¹` Fourier representative for every matrix
entry. No analytic inverse-kernel hypothesis occurs in the statement. -/
theorem sonicInverseRemainder_fourier_memL1 {n : ℕ} (η : NaturalState n)
    (hc : 0 < η.2.2) (a : CollisionCoefficients n) (i : CollisionIndex n) :
    ∃ w : Lp ℂ 1 (volume : Measure ℝ),
      𝓕 (l2FrequencyDistribution (fun k => sonicInverseRemainder η hc k a i)
        (sonicInverseRemainder_entry_memLp_two η hc a i)) =
          (w : TemperedDistribution ℝ ℂ) :=
  fourier_l2FrequencyDistribution_memL1
    (sonicInverseRemainder_entry_memLp_two η hc a i)
    (sonicInverseCorrectionFirst_entry_memLp_two η hc a i)
    (sonicInverseCorrectionSecond_entry_memLp_two η hc a i)
    (hasDerivAt_sonicInverseRemainder_entry η hc a i)
    (hasDerivAt_sonicInverseCorrectionFirst_entry η hc a i)

/-- A definite integrable representative of the actual inverse correction's Fourier transform. -/
def sonicInverseFourierEntry {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) (i : CollisionIndex n) : Lp ℂ 1 (volume : Measure ℝ) :=
  (sonicInverseRemainder_fourier_memL1 η hc a i).choose

theorem sonicInverseFourierEntry_spec {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) (i : CollisionIndex n) :
    𝓕 (l2FrequencyDistribution (fun k => sonicInverseRemainder η hc k a i)
      (sonicInverseRemainder_entry_memLp_two η hc a i)) =
        (sonicInverseFourierEntry η hc a i : TemperedDistribution ℝ ℂ) :=
  (sonicInverseRemainder_fourier_memL1 η hc a i).choose_spec

theorem sonicInverseFourierEntry_integrable {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) (i : CollisionIndex n) :
    Integrable (sonicInverseFourierEntry η hc a i) volume :=
  memLp_one_iff_integrable.mp (Lp.memLp _)

end BGK

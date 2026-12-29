module

public import BGK.WeightedInverseDerivatives
public import BGK.SonicSymbolIntegrability

/-! # Actual sonic inverse correction and its first two square-integrable derivatives

All estimates and derivative hypotheses here are discharged for the actual Gaussian BGK symbol.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter
open scoped Topology ENNReal

def sonicInverseCorrectionFirst {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :=
  sonicInverseFirstJet η hc (sonicCorrectionCLM η hc 1)

def sonicInverseCorrectionSecond {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :=
  sonicInverseSecondJet η hc (sonicCorrectionCLM η hc 1) (sonicCorrectionCLM η hc 2)

theorem hasDerivAt_sonicInverseRemainder {n : ℕ} (η : NaturalState n)
    (hc : 0 < η.2.2) (k : ℝ) :
    HasDerivAt (sonicInverseRemainder η hc) (sonicInverseCorrectionFirst η hc k) k :=
  (hasDerivAt_sonicInverse_of_forward η hc (hasDerivAt_sonicSymbolCLM η hc k)).sub_const _

theorem hasDerivAt_sonicInverseCorrectionFirst {n : ℕ} (η : NaturalState n)
    (hc : 0 < η.2.2) (k : ℝ) :
    HasDerivAt (sonicInverseCorrectionFirst η hc) (sonicInverseCorrectionSecond η hc k) k :=
  hasDerivAt_sonicInverseFirstJet η hc (hasDerivAt_sonicSymbolCLM η hc k)
    (hasDerivAt_sonicCorrectionCLM η hc 1 k)

theorem sonicInverseCorrectionFirst_memLp_two {n : ℕ} (η : NaturalState n)
    (hc : 0 < η.2.2) : MemLp (sonicInverseCorrectionFirst η hc) 2 volume :=
  sonicInverseFirstJet_memLp η hc (sonicCorrectionCLM_memLp_two η hc 1)

theorem sonicInverseCorrectionSecond_memLp_two {n : ℕ} (η : NaturalState n)
    (hc : 0 < η.2.2) : MemLp (sonicInverseCorrectionSecond η hc) 2 volume := by
  apply sonicInverseSecondJet_memLp η hc (sonicCorrectionCLM_memLp_two η hc 1)
    (sonicCorrectionCLM_memLp_two η hc 2)
  obtain ⟨C, _, hC⟩ := sonicCorrectionCLM_uniform_bound η hc 1
  exact memLp_top_of_bound
    (continuous_iff_continuousAt.mpr fun k =>
      (hasDerivAt_sonicCorrectionCLM η hc 1 k).continuousAt).aestronglyMeasurable C
    (Eventually.of_forall hC)

/-- Evaluation of an actual collision operator at a coefficient vector and coordinate. -/
def collisionOperatorEntry {n : ℕ} (a : CollisionCoefficients n) (i : CollisionIndex n) :
    CollisionOperator n →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℂ (CollisionCoefficients n) a)

@[simp] theorem collisionOperatorEntry_apply {n : ℕ} (a : CollisionCoefficients n)
    (i : CollisionIndex n) (A : CollisionOperator n) : collisionOperatorEntry a i A = A a i := rfl

theorem sonicInverseRemainder_entry_memLp_two {n : ℕ} (η : NaturalState n)
    (hc : 0 < η.2.2) (a : CollisionCoefficients n) (i : CollisionIndex n) :
    MemLp (fun k => sonicInverseRemainder η hc k a i) 2 volume :=
  (collisionOperatorEntry a i).comp_memLp' (sonicInverseRemainder_memLp_two η hc)

theorem sonicInverseCorrectionFirst_entry_memLp_two {n : ℕ} (η : NaturalState n)
    (hc : 0 < η.2.2) (a : CollisionCoefficients n) (i : CollisionIndex n) :
    MemLp (fun k => sonicInverseCorrectionFirst η hc k a i) 2 volume :=
  (collisionOperatorEntry a i).comp_memLp' (sonicInverseCorrectionFirst_memLp_two η hc)

theorem sonicInverseCorrectionSecond_entry_memLp_two {n : ℕ} (η : NaturalState n)
    (hc : 0 < η.2.2) (a : CollisionCoefficients n) (i : CollisionIndex n) :
    MemLp (fun k => sonicInverseCorrectionSecond η hc k a i) 2 volume :=
  (collisionOperatorEntry a i).comp_memLp' (sonicInverseCorrectionSecond_memLp_two η hc)

theorem hasDerivAt_sonicInverseRemainder_entry {n : ℕ} (η : NaturalState n)
    (hc : 0 < η.2.2) (a : CollisionCoefficients n) (i : CollisionIndex n) (k : ℝ) :
    HasDerivAt (fun t => sonicInverseRemainder η hc t a i)
      (sonicInverseCorrectionFirst η hc k a i) k :=
  ((collisionOperatorEntry a i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt k
    (hasDerivAt_sonicInverseRemainder η hc k)

theorem hasDerivAt_sonicInverseCorrectionFirst_entry {n : ℕ} (η : NaturalState n)
    (hc : 0 < η.2.2) (a : CollisionCoefficients n) (i : CollisionIndex n) (k : ℝ) :
    HasDerivAt (fun t => sonicInverseCorrectionFirst η hc t a i)
      (sonicInverseCorrectionSecond η hc k a i) k :=
  ((collisionOperatorEntry a i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt k
    (hasDerivAt_sonicInverseCorrectionFirst η hc k)

end BGK

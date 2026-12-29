module

public import BGK.WeightedInverseEstimates
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Frequency differentiation of the actual sonic inverse

The forward derivatives in this interface are actual `HasDerivAt`
hypotheses, to be supplied by the Gaussian integral differentiation lemmas.
No inverse existence or inverse bounds are assumed.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology ENNReal

theorem hasDerivAt_sonicInverse_of_forward {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    {k : ℝ} {H' : CollisionOperator n} (hH : HasDerivAt (sonicSymbolCLM η hc) H' k) :
    HasDerivAt (sonicSymbolInverseCLM η hc)
      (-(sonicSymbolInverseCLM η hc k * H' * sonicSymbolInverseCLM η hc k)) k := by
  have hi := (hasFDerivAt_ringInverse (𝕜 := ℂ) (sonicSymbolEquiv η hc k).toUnit).restrictScalars ℝ
  have hh := hi.comp_hasDerivAt k hH
  convert hh using 1
  · rfl
  · change -(sonicSymbolInverseCLM η hc k * H' * sonicSymbolInverseCLM η hc k) =
      -((sonicSymbolEquiv η hc k).symm.toContinuousLinearMap * H' *
        (sonicSymbolEquiv η hc k).symm.toContinuousLinearMap)
    rw [sonicSymbolInverseCLM_eq]

def sonicInverseFirstJet {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (H₁ : ℝ → CollisionOperator n) (k : ℝ) : CollisionOperator n :=
  -(sonicSymbolInverseCLM η hc k * H₁ k * sonicSymbolInverseCLM η hc k)

def sonicInverseSecondJet {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (H₁ H₂ : ℝ → CollisionOperator n) (k : ℝ) : CollisionOperator n :=
  sonicSymbolInverseCLM η hc k * H₁ k * sonicSymbolInverseCLM η hc k *
    H₁ k * sonicSymbolInverseCLM η hc k +
  sonicSymbolInverseCLM η hc k * H₁ k * sonicSymbolInverseCLM η hc k *
    H₁ k * sonicSymbolInverseCLM η hc k -
  sonicSymbolInverseCLM η hc k * H₂ k * sonicSymbolInverseCLM η hc k

theorem hasDerivAt_sonicInverseFirstJet {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    {H₁ H₂ : ℝ → CollisionOperator n} {k : ℝ}
    (hH : HasDerivAt (sonicSymbolCLM η hc) (H₁ k) k) (hH₁ : HasDerivAt H₁ (H₂ k) k) :
    HasDerivAt (sonicInverseFirstJet η hc H₁) (sonicInverseSecondJet η hc H₁ H₂ k) k := by
  have hB := hasDerivAt_sonicInverse_of_forward η hc hH
  convert ((hB.mul hH₁).mul hB).neg using 1
  · rfl
  · ext a : 1
    simp only [sonicInverseSecondJet, add_apply,
      sub_apply, neg_apply,
      mul_apply_eq_comp, Pi.mul_apply, map_neg, neg_add_rev, neg_neg]
    abel

theorem sonicInverseFirstJet_norm_le {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (H₁ : ℝ → CollisionOperator n) (k : ℝ) :
    ‖sonicInverseFirstJet η hc H₁ k‖ ≤ ‖sonicSymbolInverseCLM η hc k‖ ^ 2 * ‖H₁ k‖ := by
  rw [sonicInverseFirstJet, norm_neg]
  calc
    _ ≤ (‖sonicSymbolInverseCLM η hc k‖ * ‖H₁ k‖) * ‖sonicSymbolInverseCLM η hc k‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = _ := by ring

theorem sonicInverseFirstJet_memLp {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    {p : ℝ≥0∞} {H₁ : ℝ → CollisionOperator n} (hH₁ : MemLp H₁ p volume) :
    MemLp (sonicInverseFirstJet η hc H₁) p volume := by
  obtain ⟨C, hC, hb⟩ := sonicSymbolInverse_uniform_bound η hc
  have hmeas : AEStronglyMeasurable (sonicInverseFirstJet η hc H₁) volume :=
    (((continuous_sonicSymbolInverseCLM η hc).aestronglyMeasurable.mul hH₁.aestronglyMeasurable).mul
      (continuous_sonicSymbolInverseCLM η hc).aestronglyMeasurable).neg
  apply (hH₁.norm.const_mul (C ^ 2)).mono' hmeas
  exact Eventually.of_forall fun k => (sonicInverseFirstJet_norm_le η hc H₁ k).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb k) 2) (norm_nonneg _))

theorem sonicSymbolInverse_memLp_top {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :
    MemLp (sonicSymbolInverseCLM η hc) ∞ volume := by
  obtain ⟨C, _, hC⟩ := sonicSymbolInverse_uniform_bound η hc
  exact memLp_top_of_bound (continuous_sonicSymbolInverseCLM η hc).aestronglyMeasurable C
    (Eventually.of_forall hC)

theorem sonicInverseSecondJet_memLp {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    {p : ℝ≥0∞} {H₁ H₂ : ℝ → CollisionOperator n}
    (hH₁ : MemLp H₁ p volume) (hH₂ : MemLp H₂ p volume) (hH₁top : MemLp H₁ ∞ volume) :
    MemLp (sonicInverseSecondJet η hc H₁ H₂) p volume := by
  have hB := sonicSymbolInverse_memLp_top η hc
  have hBH₁ : MemLp (fun k => sonicSymbolInverseCLM η hc k * H₁ k) p volume := hB.mul hH₁
  have hBH₂ : MemLp (fun k => sonicSymbolInverseCLM η hc k * H₂ k) p volume := hB.mul hH₂
  have hBH₁B : MemLp (fun k => sonicSymbolInverseCLM η hc k * H₁ k * sonicSymbolInverseCLM η hc k) p volume := hBH₁.mul hB
  have hBH₁BH₁ : MemLp (fun k => sonicSymbolInverseCLM η hc k * H₁ k * sonicSymbolInverseCLM η hc k * H₁ k) p volume := hBH₁B.mul hH₁top
  have hfirst : MemLp (fun k => sonicSymbolInverseCLM η hc k * H₁ k * sonicSymbolInverseCLM η hc k *
      H₁ k * sonicSymbolInverseCLM η hc k) p volume := hBH₁BH₁.mul hB
  have hsecond : MemLp (fun k => sonicSymbolInverseCLM η hc k * H₂ k * sonicSymbolInverseCLM η hc k) p volume :=
    hBH₂.mul hB
  exact (hfirst.add hfirst).sub hsecond

end BGK

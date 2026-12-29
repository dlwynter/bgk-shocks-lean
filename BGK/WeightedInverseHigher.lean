module

public import BGK.WeightedInverseActual

/-! # All-order square-integrable derivatives of the actual sonic inverse

A finite expression calculus implements repeated differentiation of the inverse
identity. Each differentiated expression contains a positive-order forward
symbol derivative. That factor is square-integrable; every other factor is
bounded. Thus every derivative of the actual inverse correction is in `L²`.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK
open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

/-- Expressions in the actual inverse and the positive-order forward derivatives. -/
inductive InverseFrequencyExpr where
  | inverse
  | forward (q : ℕ)
  | add (e f : InverseFrequencyExpr)
  | mul (e f : InverseFrequencyExpr)
  | neg (e : InverseFrequencyExpr)

namespace InverseFrequencyExpr

def eval {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :
    InverseFrequencyExpr → ℝ → CollisionOperator n
  | inverse, k => sonicSymbolInverseCLM η hc k
  | forward q, k => sonicCorrectionCLM η hc (q + 1) k
  | add e f, k => eval η hc e k + eval η hc f k
  | mul e f, k => eval η hc e k * eval η hc f k
  | neg e, k => -eval η hc e k

def diff : InverseFrequencyExpr → InverseFrequencyExpr
  | inverse => neg (mul (mul inverse (forward 0)) inverse)
  | forward q => forward (q + 1)
  | add e f => add e.diff f.diff
  | mul e f => add (mul e.diff f) (mul e f.diff)
  | neg e => neg e.diff

theorem eval_hasDerivAt {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (e : InverseFrequencyExpr) (k : ℝ) :
    HasDerivAt (e.eval η hc) (e.diff.eval η hc k) k := by
  induction e with
  | inverse => exact hasDerivAt_sonicInverse_of_forward η hc (hasDerivAt_sonicSymbolCLM η hc k)
  | forward q => exact hasDerivAt_sonicCorrectionCLM η hc (q + 1) k
  | add e f he hf => exact he.add hf
  | mul e f he hf => exact he.mul hf
  | neg e he => exact he.neg

theorem eval_continuous {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (e : InverseFrequencyExpr) : Continuous (e.eval η hc) :=
  continuous_iff_continuousAt.mpr fun k => (e.eval_hasDerivAt η hc k).continuousAt

theorem eval_uniform_bound {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (e : InverseFrequencyExpr) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖e.eval η hc k‖ ≤ C := by
  induction e with
  | inverse =>
    obtain ⟨C, hC, hb⟩ := sonicSymbolInverse_uniform_bound η hc
    exact ⟨C, hC.le, hb⟩
  | forward q =>
    obtain ⟨C, hC, hb⟩ := sonicCorrectionCLM_uniform_bound η hc (q + 1)
    exact ⟨C, hC.le, hb⟩
  | add e f he hf =>
    obtain ⟨C, hC, he⟩ := he
    obtain ⟨D, hD, hf⟩ := hf
    exact ⟨C + D, add_nonneg hC hD, fun k => (norm_add_le _ _).trans (add_le_add (he k) (hf k))⟩
  | mul e f he hf =>
    obtain ⟨C, hC, he⟩ := he
    obtain ⟨D, hD, hf⟩ := hf
    exact ⟨C * D, mul_nonneg hC hD, fun k =>
      (norm_mul_le _ _).trans (mul_le_mul (he k) (hf k) (norm_nonneg _) hC)⟩
  | neg e he =>
    obtain ⟨C, hC, he⟩ := he
    exact ⟨C, hC, fun k => by simpa only [eval, norm_neg] using he k⟩

theorem eval_memLp_top {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (e : InverseFrequencyExpr) : MemLp (e.eval η hc) ∞ volume := by
  obtain ⟨C, _, hb⟩ := e.eval_uniform_bound η hc
  exact memLp_top_of_bound (e.eval_continuous η hc).aestronglyMeasurable C
    (Eventually.of_forall hb)

/-- Every summand has at least one positive-order forward derivative factor. -/
def Decays : InverseFrequencyExpr → Prop
  | inverse => False
  | forward _ => True
  | add e f => e.Decays ∧ f.Decays
  | mul e f => e.Decays ∨ f.Decays
  | neg e => e.Decays

theorem diff_decays (e : InverseFrequencyExpr) : e.diff.Decays := by
  induction e with
  | inverse => simp [diff, Decays]
  | forward q => trivial
  | add e f he hf => exact ⟨he, hf⟩
  | mul e f he hf => exact ⟨Or.inl he, Or.inr hf⟩
  | neg e he => exact he

theorem eval_memLp_two_of_decays {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (e : InverseFrequencyExpr) (h : e.Decays) : MemLp (e.eval η hc) 2 volume := by
  induction e with
  | inverse => exact h.elim
  | forward q => exact sonicCorrectionCLM_memLp_two η hc (q + 1)
  | add e f he hf => exact (he h.1).add (hf h.2)
  | mul e f he hf =>
    rcases h with h | h
    · exact (he h).mul (f.eval_memLp_top η hc)
    · exact (e.eval_memLp_top η hc).mul (hf h)
  | neg e he => exact (he h).neg

end InverseFrequencyExpr

def inverseFrequencyExprJet : ℕ → InverseFrequencyExpr
  | 0 => .inverse
  | q + 1 => (inverseFrequencyExprJet q).diff

/-- The actual inverse remainder followed by all its frequency derivatives. -/
def sonicInverseAllJet {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :
    ℕ → ℝ → CollisionOperator n
  | 0 => sonicInverseRemainder η hc
  | q + 1 => (inverseFrequencyExprJet (q + 1)).eval η hc

@[simp] theorem sonicInverseAllJet_zero {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :
    sonicInverseAllJet η hc 0 = sonicInverseRemainder η hc := rfl

theorem hasDerivAt_sonicInverseAllJet {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (q : ℕ) (k : ℝ) :
    HasDerivAt (sonicInverseAllJet η hc q) (sonicInverseAllJet η hc (q + 1) k) k := by
  cases q with
  | zero => exact hasDerivAt_sonicInverseRemainder η hc k
  | succ q => exact (inverseFrequencyExprJet (q + 1)).eval_hasDerivAt η hc k

theorem sonicInverseAllJet_memLp_two {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (q : ℕ) : MemLp (sonicInverseAllJet η hc q) 2 volume := by
  cases q with
  | zero => exact sonicInverseRemainder_memLp_two η hc
  | succ q =>
    exact (inverseFrequencyExprJet q).diff.eval_memLp_two_of_decays η hc
      (inverseFrequencyExprJet q).diff_decays

theorem sonicInverseAllJet_uniform_bound {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (q : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖sonicInverseAllJet η hc q k‖ ≤ C := by
  cases q with
  | zero =>
    obtain ⟨C, hC, hb⟩ := sonicSymbolInverse_uniform_bound η hc
    refine ⟨C + ‖((sonicInfinityEquiv η hc).symm : CollisionOperator n)‖,
      add_nonneg hC.le (norm_nonneg _), ?_⟩
    intro k
    exact (norm_sub_le _ _).trans (add_le_add (hb k) le_rfl)
  | succ q => exact (inverseFrequencyExprJet (q + 1)).eval_uniform_bound η hc

theorem iteratedDeriv_sonicInverseRemainder {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (q : ℕ) : iteratedDeriv q (sonicInverseRemainder η hc) = sonicInverseAllJet η hc q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [iteratedDeriv_succ, ih]
    funext k
    exact (hasDerivAt_sonicInverseAllJet η hc q k).deriv

theorem iteratedDeriv_sonicInverseRemainder_memLp_two {n : ℕ} (η : NaturalState n)
    (hc : 0 < η.2.2) (q : ℕ) :
    MemLp (iteratedDeriv q (sonicInverseRemainder η hc)) 2 volume := by
  rw [iteratedDeriv_sonicInverseRemainder]
  exact sonicInverseAllJet_memLp_two η hc q

theorem sonicInverseAllJet_entry_memLp_two {n : ℕ} (η : NaturalState n)
    (hc : 0 < η.2.2) (q : ℕ) (a : CollisionCoefficients n) (i : CollisionIndex n) :
    MemLp (fun k => sonicInverseAllJet η hc q k a i) 2 volume :=
  (collisionOperatorEntry a i).comp_memLp' (sonicInverseAllJet_memLp_two η hc q)

theorem hasDerivAt_sonicInverseAllJet_entry {n : ℕ} (η : NaturalState n)
    (hc : 0 < η.2.2) (q : ℕ) (a : CollisionCoefficients n) (i : CollisionIndex n) (k : ℝ) :
    HasDerivAt (fun t => sonicInverseAllJet η hc q t a i)
      (sonicInverseAllJet η hc (q + 1) k a i) k :=
  ((collisionOperatorEntry a i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt k
    (hasDerivAt_sonicInverseAllJet η hc q k)

end BGK

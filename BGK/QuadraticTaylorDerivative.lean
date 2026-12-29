module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # The actual derivative of a second-order Taylor polynomial -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Symmetry of the actual Hessian gives the derivative of its quadratic Taylor
term, including the factor one half. -/
theorem hasFDerivAt_quadraticTaylorTerm {f : E → F} {a : E}
    (hf : ContDiffAt ℝ ∞ f a) (W : E) :
    HasFDerivAt (fun V => (1 / 2 : ℝ) • (fderiv ℝ (fderiv ℝ f) a V V))
      (fderiv ℝ (fderiv ℝ f) a W) W := by
  have hsym := hf.isSymmSndFDerivAt (by simp)
  have hd := ((fderiv ℝ (fderiv ℝ f) a).hasFDerivAt.clm_apply
    (hasFDerivAt_id W)).const_smul (1 / 2 : ℝ)
  convert hd using 1
  · rfl
  · ext V
    change (fderiv ℝ (fderiv ℝ f) a W V) =
      (1 / 2 : ℝ) • (fderiv ℝ (fderiv ℝ f) a W V + fderiv ℝ (fderiv ℝ f) a V W)
    rw [hsym V W, ← two_smul ℝ (fderiv ℝ (fderiv ℝ f) a W V), smul_smul]
    norm_num

end BGK

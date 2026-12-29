module

public import BGK.SlaveDerivativeBounds
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # Second derivative of the nonlinear slave, including its total dependence -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter
open scoped Topology ContDiff

variable {E Z F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiate the slave equation twice. Both occurrences of the slave
in the nonlinear source are differentiated. -/
theorem fderiv_fderiv_slave_solution_apply (S : F →L[ℝ] Z) (N : E × Z → F)
    (b : F) (a : ℝ) {σ : E → Z} {w : E}
    (hσ : ContDiffAt ℝ 2 σ w) (hN : ContDiffAt ℝ 2 N (a • w, σ w))
    (heq : σ =ᶠ[𝓝 w] fun y => -S (b + N (a • y, σ y))) (u v : E) :
    fderiv ℝ (fderiv ℝ σ) w u v = -S
      (fderiv ℝ N (a • w, σ w) (0, fderiv ℝ (fderiv ℝ σ) w u v) +
        fderiv ℝ (fderiv ℝ N) (a • w, σ w)
          (a • u, fderiv ℝ σ w u) (a • v, fderiv ℝ σ w v)) := by
  have hσ₁ : ContDiffAt ℝ 1 σ w := hσ.of_le (by norm_num)
  have hN₁ : ContDiffAt ℝ 1 N (a • w, σ w) := hN.of_le (by norm_num)
  have hσD : DifferentiableAt ℝ (fderiv ℝ σ) w :=
    (hσ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hND : DifferentiableAt ℝ (fderiv ℝ N) (a • w, σ w) :=
    (hN.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hW := (a • ContinuousLinearMap.id ℝ E).hasFDerivAt.prodMk
    (hσ.differentiableAt (by norm_num)).hasFDerivAt
  have hne := hW.continuousAt.eventually (hN₁.eventually (by norm_num))
  have hd : (fun y => fderiv ℝ σ y v) =ᶠ[𝓝 w]
      fun y => -S (fderiv ℝ N (a • y, σ y) (a • v, fderiv ℝ σ y v)) := by
    filter_upwards [hσ₁.eventually (by norm_num), hne, heq.eventually_nhds] with y hy hny hey
    have hh := fderiv_slave_solution S N b a
      (hy.differentiableAt (by norm_num)) (hny.differentiableAt (by norm_num)) hey
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      smul_apply, ContinuousLinearMap.id_apply, neg_apply] using
      congrArg (fun L : E →L[ℝ] Z => L v) hh
  have hσv := hσD.hasFDerivAt.clm_apply (hasFDerivAt_const (c := v) w)
  have hpair := (hasFDerivAt_const (c := a • v) w).prodMk hσv
  have hn := (hND.hasFDerivAt.comp w hW).clm_apply hpair
  have hh := hσv.unique (((S.hasFDerivAt.comp w hn).neg).congr_of_eventuallyEq hd)
  have he := congrArg (fun L : E →L[ℝ] Z => L u) hh
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.flip_apply, zero_apply, Function.comp_apply,
    add_apply, ContinuousLinearMap.map_zero, zero_add,
    smul_apply, ContinuousLinearMap.id_apply, neg_apply] using he

/-- Absorption of the noncenter second derivative gives a quadratic bound
in the derivative of the full center/slave path. -/
theorem norm_fderiv_fderiv_slave_solution_le (S : F →L[ℝ] Z) (N : E × Z → F)
    (b : F) (a : ℝ) {σ : E → Z} {w : E}
    (hσ : ContDiffAt ℝ 2 σ w) (hN : ContDiffAt ℝ 2 N (a • w, σ w))
    (heq : σ =ᶠ[𝓝 w] fun y => -S (b + N (a • y, σ y)))
    (hsmall : ‖S‖ * ‖fderiv ℝ N (a • w, σ w)‖ ≤ 1 / 2) :
    ‖fderiv ℝ (fderiv ℝ σ) w‖ ≤
      2 * ‖S‖ * ‖fderiv ℝ (fderiv ℝ N) (a • w, σ w)‖ *
        (|a| + ‖fderiv ℝ σ w‖) ^ 2 := by
  let D := fderiv ℝ σ w
  let DD := fderiv ℝ (fderiv ℝ σ) w
  let DN := fderiv ℝ N (a • w, σ w)
  let DDN := fderiv ℝ (fderiv ℝ N) (a • w, σ w)
  let P := |a| + ‖D‖
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hp (u : E) : ‖(a • u, D u)‖ ≤ P * ‖u‖ := by
    rw [Prod.norm_def, norm_smul, Real.norm_eq_abs]
    apply max_le
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg D)) (norm_nonneg u)
    · exact (D.le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg a)) (norm_nonneg u))
  apply DD.opNorm_le_bound (by positivity)
  intro u
  apply (DD u).opNorm_le_bound (by positivity)
  intro v
  have he := fderiv_fderiv_slave_solution_apply S N b a hσ hN heq u v
  have hquad : ‖DDN (a • u, D u) (a • v, D v)‖ ≤
      ‖DDN‖ * P ^ 2 * ‖u‖ * ‖v‖ := by
    calc
      _ ≤ ‖DDN‖ * ‖(a • u, D u)‖ * ‖(a • v, D v)‖ :=
        ((DDN _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
          (DDN.le_opNorm _) (norm_nonneg _))
      _ ≤ ‖DDN‖ * (P * ‖u‖) * (P * ‖v‖) := by gcongr; exact hp u; exact hp v
      _ = _ := by ring
  have hlin : ‖DN (0, DD u v)‖ ≤ ‖DN‖ * ‖DD u v‖ := by
    simpa only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] using DN.le_opNorm (0, DD u v)
  have hb : ‖DD u v‖ ≤ ‖S‖ * (‖DN‖ * ‖DD u v‖ + ‖DDN‖ * P ^ 2 * ‖u‖ * ‖v‖) := by
    calc
      _ = ‖S (DN (0, DD u v) + DDN (a • u, D u) (a • v, D v))‖ := by
        simpa only [norm_neg] using congrArg norm he
      _ ≤ ‖S‖ * ‖DN (0, DD u v) + DDN (a • u, D u) (a • v, D v)‖ := S.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add hlin hquad)) (norm_nonneg S)
  have hs := mul_le_mul_of_nonneg_right hsmall (norm_nonneg (DD u v))
  change ‖S‖ * ‖DN‖ * ‖DD u v‖ ≤ (1 / 2 : ℝ) * ‖DD u v‖ at hs
  change ‖DD u v‖ ≤ (2 * ‖S‖ * ‖DDN‖ * P ^ 2 * ‖u‖) * ‖v‖
  nlinarith

end BGK

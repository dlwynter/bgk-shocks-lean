module

public import BGK.SmoothSlaveBranch

/-! # Differentiated slave equation and its quantitative first derivative -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter
open scoped Topology ContDiff

variable {E Z F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem fderiv_slave_solution (S : F →L[ℝ] Z) (N : E × Z → F) (b : F) (a : ℝ)
    {σ : E → Z} {w : E} (hσ : DifferentiableAt ℝ σ w)
    (hN : DifferentiableAt ℝ N (a • w, σ w))
    (heq : σ =ᶠ[𝓝 w] fun v => -S (b + N (a • v, σ v))) :
    fderiv ℝ σ w = -S.comp ((fderiv ℝ N (a • w, σ w)).comp
      ((a • ContinuousLinearMap.id ℝ E).prod (fderiv ℝ σ w))) := by
  have hs := (a • ContinuousLinearMap.id ℝ E).hasFDerivAt.prodMk hσ.hasFDerivAt
  have hn := (hN.hasFDerivAt.comp w hs).const_add b
  have hc := (S.hasFDerivAt.comp w hn).neg
  exact hσ.hasFDerivAt.unique (hc.congr_of_eventuallyEq heq)

/-- The first derivative retains the center amplitude factor. This is
stronger than an unscaled Lipschitz bound on the selected slave. -/
theorem norm_fderiv_slave_solution_le (S : F →L[ℝ] Z) (N : E × Z → F) (b : F) (a : ℝ)
    {σ : E → Z} {w : E} (hσ : DifferentiableAt ℝ σ w)
    (hN : DifferentiableAt ℝ N (a • w, σ w))
    (heq : σ =ᶠ[𝓝 w] fun v => -S (b + N (a • v, σ v)))
    (hsmall : ‖S‖ * ‖fderiv ℝ N (a • w, σ w)‖ ≤ 1 / 2) :
    ‖fderiv ℝ σ w‖ ≤ 2 * (‖S‖ * ‖fderiv ℝ N (a • w, σ w)‖) * |a| := by
  let D := fderiv ℝ σ w
  let DN := fderiv ℝ N (a • w, σ w)
  let c := ‖S‖ * ‖DN‖
  have hc : 0 ≤ c := mul_nonneg (norm_nonneg S) (norm_nonneg DN)
  have hD := fderiv_slave_solution S N b a hσ hN heq
  apply D.opNorm_le_bound (by change 0 ≤ 2 * c * |a|; positivity)
  intro v
  have hDv : D v = -S (DN (a • v, D v)) := by
    have hh := congrArg (fun L : E →L[ℝ] Z => L v) hD
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      smul_apply, ContinuousLinearMap.id_apply, neg_apply] using hh
  have hn : ‖D v‖ = ‖S (DN (a • v, D v))‖ := by
    simpa only [norm_neg] using congrArg norm hDv
  have hpair : ‖(a • v, D v)‖ ≤ |a| * ‖v‖ + ‖D v‖ := by
    rw [Prod.norm_def, norm_smul, Real.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (by positivity))
  have hb : ‖D v‖ ≤ c * (|a| * ‖v‖ + ‖D v‖) := by
    calc
      _ = ‖S (DN (a • v, D v))‖ := hn
      _ ≤ c * (|a| * ‖v‖ + ‖D v‖) := (S.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
        ((DN.le_opNorm _).trans (mul_le_mul_of_nonneg_left hpair (norm_nonneg DN)))
        (norm_nonneg S)).trans_eq (by dsimp only [c]; ring))
  have habs := mul_le_mul_of_nonneg_right hsmall (norm_nonneg (D v))
  change ‖D v‖ ≤ 2 * c * |a| * ‖v‖
  change c * ‖D v‖ ≤ (1 / 2 : ℝ) * ‖D v‖ at habs
  nlinarith

end BGK

module

public import BGK.SecondDerivativeComposition
public import BGK.SlaveSecondDerivative

/-! # Total derivative bounds retaining the slave inside the nonlinear map -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter
open scoped Topology ContDiff

variable {E Z F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem fderiv_with_slave {N : E × Z → F} {a : ℝ} {σ : E → Z} {w : E}
    (hσ : DifferentiableAt ℝ σ w) (hN : DifferentiableAt ℝ N (a • w, σ w)) :
    fderiv ℝ (fun y => N (a • y, σ y)) w =
      (fderiv ℝ N (a • w, σ w)).comp ((a • ContinuousLinearMap.id ℝ E).prod (fderiv ℝ σ w)) :=
  (hN.hasFDerivAt.comp w ((a • ContinuousLinearMap.id ℝ E).hasFDerivAt.prodMk hσ.hasFDerivAt)).fderiv

theorem norm_fderiv_with_slave_le {N : E × Z → F} {a : ℝ} {σ : E → Z} {w : E}
    (hσ : DifferentiableAt ℝ σ w) (hN : DifferentiableAt ℝ N (a • w, σ w)) :
    ‖fderiv ℝ (fun y => N (a • y, σ y)) w‖ ≤
      ‖fderiv ℝ N (a • w, σ w)‖ * (|a| + ‖fderiv ℝ σ w‖) := by
  rw [fderiv_with_slave hσ hN]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖(a • v, fderiv ℝ σ w v)‖ ≤ _
  rw [Prod.norm_def, norm_smul, Real.norm_eq_abs]
  apply max_le
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg v)
  · exact ((fderiv ℝ σ w).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg a)) (norm_nonneg v))

theorem fderiv_fderiv_with_slave_apply {N : E × Z → F} {a : ℝ} {σ : E → Z} {w : E}
    (hσ : ContDiffAt ℝ 2 σ w) (hN : ContDiffAt ℝ 2 N (a • w, σ w)) (u v : E) :
    fderiv ℝ (fderiv ℝ (fun y => N (a • y, σ y))) w u v =
      fderiv ℝ N (a • w, σ w) (0, fderiv ℝ (fderiv ℝ σ) w u v) +
        fderiv ℝ (fderiv ℝ N) (a • w, σ w)
          (a • u, fderiv ℝ σ w u) (a • v, fderiv ℝ σ w v) := by
  have hσD := (hσ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hND := (hN.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hW := (a • ContinuousLinearMap.id ℝ E).hasFDerivAt.prodMk
    (hσ.differentiableAt (by norm_num)).hasFDerivAt
  have hne := hW.continuousAt.eventually ((hN.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)).eventually (by norm_num))
  have hd : (fun y => fderiv ℝ (fun z => N (a • z, σ z)) y v) =ᶠ[𝓝 w]
      fun y => fderiv ℝ N (a • y, σ y) (a • v, fderiv ℝ σ y v) := by
    filter_upwards [(hσ.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)).eventually (by norm_num), hne] with y hy hny
    rw [fderiv_with_slave (hy.differentiableAt (by norm_num)) (hny.differentiableAt (by norm_num))]
    rfl
  have hf : ContDiffAt ℝ 2 (fun y => N (a • y, σ y)) w :=
    hN.comp w ((contDiffAt_id.const_smul a).prodMk hσ)
  have hfD := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hv := hσD.hasFDerivAt.clm_apply (hasFDerivAt_const (c := v) w)
  have hp := (hasFDerivAt_const (c := a • v) w).prodMk hv
  have hn := (hND.hasFDerivAt.comp w hW).clm_apply hp
  have hh := (hfD.hasFDerivAt.clm_apply (hasFDerivAt_const (c := v) w)).unique (hn.congr_of_eventuallyEq hd)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.flip_apply, zero_apply, Function.comp_apply,
    add_apply, ContinuousLinearMap.map_zero, zero_add,
    smul_apply, ContinuousLinearMap.id_apply] using
      congrArg (fun L : E →L[ℝ] F => L u) hh

theorem norm_fderiv_fderiv_with_slave_le {N : E × Z → F} {a : ℝ} {σ : E → Z} {w : E}
    (hσ : ContDiffAt ℝ 2 σ w) (hN : ContDiffAt ℝ 2 N (a • w, σ w)) :
    ‖fderiv ℝ (fderiv ℝ (fun y => N (a • y, σ y))) w‖ ≤
      ‖fderiv ℝ N (a • w, σ w)‖ * ‖fderiv ℝ (fderiv ℝ σ) w‖ +
        ‖fderiv ℝ (fderiv ℝ N) (a • w, σ w)‖ * (|a| + ‖fderiv ℝ σ w‖) ^ 2 := by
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
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [fderiv_fderiv_with_slave_apply hσ hN]
  have hquad : ‖DDN (a • u, D u) (a • v, D v)‖ ≤ ‖DDN‖ * P ^ 2 * ‖u‖ * ‖v‖ := by
    calc
      _ ≤ ‖DDN‖ * ‖(a • u, D u)‖ * ‖(a • v, D v)‖ :=
        ((DDN _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (DDN.le_opNorm _) (norm_nonneg _))
      _ ≤ ‖DDN‖ * (P * ‖u‖) * (P * ‖v‖) := by gcongr; exact hp u; exact hp v
      _ = _ := by ring
  have hlin : ‖DN (0, DD u v)‖ ≤ ‖DN‖ * ‖DD‖ * ‖u‖ * ‖v‖ := by
    calc
      _ ≤ ‖DN‖ * ‖DD u v‖ := by
        simpa only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] using DN.le_opNorm (0, DD u v)
      _ ≤ ‖DN‖ * (‖DD‖ * ‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_left
        (((DD u).le_opNorm v).trans (mul_le_mul_of_nonneg_right (DD.le_opNorm u) (norm_nonneg v))) (norm_nonneg DN)
      _ = _ := by ring
  calc
    _ ≤ ‖DN (0, DD u v)‖ + ‖DDN (a • u, D u) (a • v, D v)‖ := norm_add_le _ _
    _ ≤ ‖DN‖ * ‖DD‖ * ‖u‖ * ‖v‖ + ‖DDN‖ * P ^ 2 * ‖u‖ * ‖v‖ := add_le_add hlin hquad
    _ = _ := by dsimp only [DN, DD, DDN, P, D]; ring

end BGK

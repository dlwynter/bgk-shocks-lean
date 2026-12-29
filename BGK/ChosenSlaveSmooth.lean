module

public import BGK.SmoothSlaveBranch

/-! # Smoothness of the unique selected slave on its whole center ball -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set Metric
open scoped Topology ContDiff NNReal

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

theorem exists_smooth_chosen_slave (G : E × Z → Z) {M R : ℝ}
    (hG : ∀ w z, ‖w‖ ≤ M → ‖z‖ ≤ R →
      ContDiffAt ℝ ∞ G (w, z) ∧ ‖fderiv ℝ G (w, z)‖ ≤ 1 / 2)
    (hsolve : ∀ w, ‖w‖ ≤ M → ∃! z : Z, ‖z‖ ≤ R ∧ z = -G (w, z)) :
    ∃ σ : E → Z,
      (∀ w, ‖w‖ ≤ M → ‖σ w‖ ≤ R ∧ σ w = -G (w, σ w)) ∧
      LipschitzOnWith 1 σ (closedBall 0 M) ∧
      (∀ w, ‖w‖ < M → ContDiffAt ℝ ∞ σ w) := by
  classical
  let σ := fun w : E => if hw : ‖w‖ ≤ M then Classical.choose (hsolve w hw) else 0
  have hσ (w : E) (hw : ‖w‖ ≤ M) : ‖σ w‖ ≤ R ∧ σ w = -G (w, σ w) := by
    dsimp only [σ]
    rw [dif_pos hw]
    exact (Classical.choose_spec (hsolve w hw)).1
  have hLip : LipschitzOnWith 1 σ (closedBall 0 M) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro w hw v hv
    have hw' : ‖w‖ ≤ M := by simpa only [mem_closedBall, dist_zero_right] using hw
    have hv' : ‖v‖ ≤ M := by simpa only [mem_closedBall, dist_zero_right] using hv
    have hrectangle : Convex ℝ ((closedBall (0 : E) M) ×ˢ (closedBall (0 : Z) R)) :=
      (convex_closedBall 0 M).prod (convex_closedBall 0 R)
    have hg := hrectangle.norm_image_sub_le_of_norm_fderiv_le (f := G) (C := (1 / 2 : ℝ))
      (fun u hu => ((hG u.1 u.2 (by simpa only [mem_closedBall, dist_zero_right] using hu.1)
        (by simpa only [mem_closedBall, dist_zero_right] using hu.2)).1).differentiableAt (by simp))
      (fun u hu => (hG u.1 u.2 (by simpa only [mem_closedBall, dist_zero_right] using hu.1)
        (by simpa only [mem_closedBall, dist_zero_right] using hu.2)).2)
      (x := (v, σ v)) (y := (w, σ w))
      ⟨hv, by simpa only [mem_closedBall, dist_zero_right] using (hσ v hv').1⟩
      ⟨hw, by simpa only [mem_closedBall, dist_zero_right] using (hσ w hw').1⟩
    have hew : G (w, σ w) = -σ w := by
      have hh := congrArg (fun z : Z => -z) (hσ w hw').2
      simpa only [neg_neg] using hh.symm
    have hev : G (v, σ v) = -σ v := by
      have hh := congrArg (fun z : Z => -z) (hσ v hv').2
      simpa only [neg_neg] using hh.symm
    rw [hew, hev, neg_sub_neg, norm_sub_rev] at hg
    have hpair : ‖(w, σ w) - (v, σ v)‖ ≤ ‖w - v‖ + ‖σ w - σ v‖ := by
      simp only [Prod.sub_def, Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    have hh := hg.trans (mul_le_mul_of_nonneg_left hpair (by norm_num : (0 : ℝ) ≤ 1 / 2))
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    linarith
  refine ⟨σ, hσ, hLip, fun w hw => ?_⟩
  have hnb : closedBall (0 : E) M ∈ 𝓝 w :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds (by simpa only [mem_ball, dist_zero_right] using hw)) ball_subset_closedBall
  have hcont : ContinuousAt σ w := hLip.continuousOn.continuousAt hnb
  have hg := hG w (σ w) hw.le (hσ w hw.le).1
  let S := ContinuousLinearMap.id ℝ Z
  have hsmall : ‖S‖ * ‖fderiv ℝ G (w, σ w)‖ < 1 := by
    have hh := mul_le_mul_of_nonneg_right (show ‖S‖ ≤ 1 from ContinuousLinearMap.norm_id_le)
      (norm_nonneg (fderiv ℝ G (w, σ w)))
    simp only [one_mul] at hh
    exact (hh.trans hg.2).trans_lt (by norm_num)
  have hc := contDiffAt_slaveResidual S (0 : Z) hg.1
  have hi := slaveResidual_partial_isInvertible S (0 : Z) (hg.1.differentiableAt (by simp)) hsmall
  let τ := hc.implicitFunction (by simp) hi
  have hzero (v : E) (hv : ‖v‖ ≤ M) : slaveResidual S G (0 : Z) (v, σ v) = 0 := by
    change σ v + (0 + G (v, σ v)) = 0
    rw [zero_add]
    exact add_eq_zero_iff_eq_neg.mpr (hσ v hv).2
  have he := (continuousAt_id.prodMk hcont).eventually (hc.eventually_apply_eq_iff_implicitFunction (by simp) hi)
  have heq : σ =ᶠ[𝓝 w] τ := by
    filter_upwards [he, hnb] with v hv hvb
    have hv' : ‖v‖ ≤ M := by simpa only [mem_closedBall, dist_zero_right] using hvb
    simp only [id_eq] at hv
    exact (hv.mp (by rw [hzero v hv', hzero w hw.le])).symm
  exact (hc.contDiffAt_implicitFunction (by simp) hi).congr_of_eventuallyEq heq

end BGK

module

public import BGK.FluxPathRemainder

/-! # Quantifying the nonlinear error from adding a quadratic-size slave -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set Metric
open scoped Topology ContDiff

variable {E Z F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem norm_sub_le_of_linear_fderiv_bound {G H : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {N : G → H} {r C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hρr : ρ < r)
    (hN : ∀ U, ‖U‖ < r → DifferentiableAt ℝ N U ∧ ‖fderiv ℝ N U‖ ≤ C * ‖U‖)
    {W V : G} (hW : ‖W‖ ≤ ρ) (hV : ‖V‖ ≤ ρ) :
    ‖N W - N V‖ ≤ C * ρ * ‖W - V‖ := by
  have hd (U : G) (hU : U ∈ closedBall 0 ρ) : DifferentiableAt ℝ N U := by
    have hu : ‖U‖ ≤ ρ := by simpa only [mem_closedBall, dist_zero_right] using hU
    exact (hN U (hu.trans_lt hρr)).1
  have hb (U : G) (hU : U ∈ closedBall 0 ρ) : ‖fderiv ℝ N U‖ ≤ C * ρ := by
    have hu : ‖U‖ ≤ ρ := by simpa only [mem_closedBall, dist_zero_right] using hU
    exact (hN U (hu.trans_lt hρr)).2.trans (mul_le_mul_of_nonneg_left hu hC)
  exact (convex_closedBall (0 : G) ρ).norm_image_sub_le_of_norm_fderiv_le hd hb
    (by simpa only [mem_closedBall, dist_zero_right] using hV)
    (by simpa only [mem_closedBall, dist_zero_right] using hW)

def slaveNonlinearError (N : E × Z → F) (a : ℝ) (σ : E → Z) (w : E) : F :=
  N (a • w, σ w) - N (a • w, 0)

theorem fderiv_slaveNonlinearError_apply {N : E × Z → F} {a : ℝ} {σ : E → Z} {w : E}
    (hN₁ : DifferentiableAt ℝ N (a • w, σ w)) (hN₀ : DifferentiableAt ℝ N (a • w, 0))
    (hσ : DifferentiableAt ℝ σ w) (v : E) :
    fderiv ℝ (slaveNonlinearError N a σ) w v =
      (fderiv ℝ N (a • w, σ w) - fderiv ℝ N (a • w, 0)) (a • v, 0) +
        fderiv ℝ N (a • w, σ w) (0, fderiv ℝ σ w v) := by
  have h₁ := hN₁.hasFDerivAt.comp w (((a • ContinuousLinearMap.id ℝ E).hasFDerivAt).prodMk hσ.hasFDerivAt)
  have h₀ := hN₀.hasFDerivAt.comp w (((a • ContinuousLinearMap.id ℝ E).hasFDerivAt).prodMk (hasFDerivAt_const (0 : Z) w))
  have hh : HasFDerivAt (slaveNonlinearError N a σ)
      ((fderiv ℝ N (a • w, σ w)).comp ((a • ContinuousLinearMap.id ℝ E).prod (fderiv ℝ σ w)) -
        (fderiv ℝ N (a • w, 0)).comp ((a • ContinuousLinearMap.id ℝ E).prod 0)) w := h₁.sub h₀
  rw [hh.fderiv]
  change fderiv ℝ N (a • w, σ w) (a • v, fderiv ℝ σ w v) -
    fderiv ℝ N (a • w, 0) (a • v, 0) = _
  have he : (a • v, fderiv ℝ σ w v) = (a • v, 0) + (0, fderiv ℝ σ w v) := by simp
  rw [he, map_add, ContinuousLinearMap.sub_apply]
  abel

/-- All variation terms of the added slave are retained. The nonlinear
hypotheses in this reusable estimate will be discharged by the actual BGK
uniform chart bounds. -/
theorem slaveNonlinearError_bounds {N : E × Z → F} {a r C ρ : ℝ} {σ : E → Z} {w : E}
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hρr : ρ < r)
    (hN : ∀ U, ‖U‖ < r → ContDiffAt ℝ ∞ N U ∧
      ‖fderiv ℝ N U‖ ≤ C * ‖U‖ ∧ ‖fderiv ℝ (fderiv ℝ N) U‖ ≤ C)
    (hσ : DifferentiableAt ℝ σ w) (hW : ‖(a • w, σ w)‖ ≤ ρ) (hV : ‖(a • w, (0 : Z))‖ ≤ ρ) :
    ‖slaveNonlinearError N a σ w‖ ≤ C * ρ * ‖σ w‖ ∧
    ∀ v : E, ‖fderiv ℝ (slaveNonlinearError N a σ) w v‖ ≤
      (C * ‖σ w‖ * |a| + C * ρ * ‖fderiv ℝ σ w‖) * ‖v‖ := by
  have hdiff : ‖(a • w, σ w) - (a • w, (0 : Z))‖ = ‖σ w‖ := by
    simp only [Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  have hN₁ := hN (a • w, σ w) (hW.trans_lt hρr)
  have hN₀ := hN (a • w, (0 : Z)) (hV.trans_lt hρr)
  have hLip : ‖fderiv ℝ N (a • w, σ w) - fderiv ℝ N (a • w, 0)‖ ≤ C * ‖σ w‖ := by
    have hd (U : E × Z) (hU : U ∈ ball 0 r) : DifferentiableAt ℝ (fderiv ℝ N) U :=
      (((hN U (by simpa only [mem_ball, dist_zero_right] using hU)).1.fderiv_right (m := 1)
        (by simp)).differentiableAt (by norm_num))
    have hb (U : E × Z) (hU : U ∈ ball 0 r) : ‖fderiv ℝ (fderiv ℝ N) U‖ ≤ C :=
      (hN U (by simpa only [mem_ball, dist_zero_right] using hU)).2.2
    rw [← hdiff]
    exact (convex_ball (0 : E × Z) r).norm_image_sub_le_of_norm_fderiv_le hd hb
      (by simpa only [mem_ball, dist_zero_right] using hV.trans_lt hρr)
      (by simpa only [mem_ball, dist_zero_right] using hW.trans_lt hρr)
  have hDN : ‖fderiv ℝ N (a • w, σ w)‖ ≤ C * ρ :=
    hN₁.2.1.trans (mul_le_mul_of_nonneg_left hW hC)
  constructor
  · simpa only [slaveNonlinearError, hdiff] using norm_sub_le_of_linear_fderiv_bound hC hρ hρr
      (fun U hU => ⟨(hN U hU).1.differentiableAt (by simp), (hN U hU).2.1⟩) hW hV
  · intro v
    rw [fderiv_slaveNonlinearError_apply (hN₁.1.differentiableAt (by simp))
      (hN₀.1.differentiableAt (by simp)) hσ]
    have hnorm₁ : ‖(a • v, (0 : Z))‖ = |a| * ‖v‖ := by
      simp only [Prod.norm_def, norm_zero, norm_smul, Real.norm_eq_abs,
        max_eq_left (mul_nonneg (abs_nonneg a) (norm_nonneg v))]
    have hnorm₂ : ‖((0 : E), fderiv ℝ σ w v)‖ ≤ ‖fderiv ℝ σ w‖ * ‖v‖ := by
      simpa only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] using (fderiv ℝ σ w).le_opNorm v
    calc
      _ ≤ ‖(fderiv ℝ N (a • w, σ w) - fderiv ℝ N (a • w, 0)) (a • v, 0)‖ +
        ‖fderiv ℝ N (a • w, σ w) (0, fderiv ℝ σ w v)‖ := norm_add_le _ _
      _ ≤ (C * ‖σ w‖) * ‖(a • v, (0 : Z))‖ + (C * ρ) * ‖((0 : E), fderiv ℝ σ w v)‖ :=
        add_le_add ((fderiv ℝ N (a • w, σ w) - fderiv ℝ N (a • w, 0)).le_of_opNorm_le hLip _)
          ((fderiv ℝ N (a • w, σ w)).le_of_opNorm_le hDN _)
      _ ≤ (C * ‖σ w‖) * (|a| * ‖v‖) + (C * ρ) * (‖fderiv ℝ σ w‖ * ‖v‖) := by
        rw [hnorm₁]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hnorm₂ (mul_nonneg hC hρ))
      _ = _ := by ring

end BGK

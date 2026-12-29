module

public import BGK.SonicFamilyCoordinates

/-! # Norm estimates for weighted kernel continuity -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]

theorem kernelMoment_sub_integrable (r : ℕ) {f g : ℝ → E}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (hfw : Integrable (fun t => ‖f t‖ * |t| ^ r))
    (hgw : Integrable (fun t => ‖g t‖ * |t| ^ r)) :
    Integrable (fun t => ‖f t - g t‖ * |t| ^ r) := by
  apply (hfw.add hgw).mono' ((hf.sub hg).norm.mul (continuous_abs.pow r).aestronglyMeasurable)
  exact Eventually.of_forall fun t => by
    change ‖‖f t - g t‖ * |t| ^ r‖ ≤ ‖f t‖ * |t| ^ r + ‖g t‖ * |t| ^ r
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)

theorem kernelMoment_difference_tendsto_sub {X : Type*} {l : Filter X}
    (r : ℕ) {f g : X → ℝ → E} {f₀ g₀ : ℝ → E}
    (hf : ∀ x, AEStronglyMeasurable (f x) volume) (hg : ∀ x, AEStronglyMeasurable (g x) volume)
    (hf₀ : AEStronglyMeasurable f₀ volume) (hg₀ : AEStronglyMeasurable g₀ volume)
    (hdf : ∀ x, Integrable (fun t => ‖f x t - f₀ t‖ * |t| ^ r))
    (hdg : ∀ x, Integrable (fun t => ‖g x t - g₀ t‖ * |t| ^ r))
    (htf : Tendsto (fun x => ∫ t, ‖f x t - f₀ t‖ * |t| ^ r) l (𝓝 0))
    (htg : Tendsto (fun x => ∫ t, ‖g x t - g₀ t‖ * |t| ^ r) l (𝓝 0)) :
    Tendsto (fun x => ∫ t, ‖(f x t - g x t) - (f₀ t - g₀ t)‖ * |t| ^ r) l (𝓝 0) := by
  have he (x : X) (t : ℝ) : (f x t - g x t) - (f₀ t - g₀ t) =
      (f x t - f₀ t) - (g x t - g₀ t) := by abel
  simp_rw [he]
  apply squeeze_zero' (Eventually.of_forall fun x => integral_nonneg fun t => by positivity)
    (Eventually.of_forall fun x => ?_)
  · simpa only [add_zero] using htf.add htg
  · rw [← integral_add (hdf x) (hdg x)]
    apply integral_mono (kernelMoment_sub_integrable r ((hf x).sub hf₀) ((hg x).sub hg₀) (hdf x) (hdg x))
      ((hdf x).add (hdg x))
    intro t
    change ‖(f x t - f₀ t) - (g x t - g₀ t)‖ * |t| ^ r ≤ _
    simp only [Pi.add_apply]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)

/-- A fixed finite-dimensional constant controls the norm by all actual
collision matrix entries. -/
theorem collisionOperator_norm_le_entries {n : ℕ} (A : CollisionOperator n) :
    ‖A‖ ≤ ‖(collisionOperatorFromColumns (n := n)).toContinuousLinearMap‖ *
      ∑ j, ∑ i, ‖A (Pi.single j 1) i‖ := by
  let e := (collisionOperatorFromColumns (n := n)).toContinuousLinearMap
  have hc : ‖fun j => A (Pi.single j 1)‖ ≤ ∑ j, ∑ i, ‖A (Pi.single j 1) i‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    exact (Finset.single_le_sum (fun k _ => norm_nonneg (A (Pi.single j 1) k)) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun i _ => norm_nonneg (A (Pi.single k 1) i))) (Finset.mem_univ j))
  have he : e (fun j => A (Pi.single j 1)) = A :=
    (collisionOperatorFromColumns (n := n)).apply_symm_apply A
  have hh := (e.le_opNorm _).trans (mul_le_mul_of_nonneg_left hc (norm_nonneg e))
  rwa [he] at hh

theorem collisionKernel_moment_norm_bound {n : ℕ} (r : ℕ) {F : ℝ → CollisionOperator n}
    (hF : AEStronglyMeasurable F volume)
    (hi : ∀ j i, Integrable (fun t => ‖F t (Pi.single j 1) i‖ * |t| ^ r)) :
    (∫ t, ‖F t‖ * |t| ^ r) ≤
      ‖(collisionOperatorFromColumns (n := n)).toContinuousLinearMap‖ *
        ∑ j, ∑ i, ∫ t, ‖F t (Pi.single j 1) i‖ * |t| ^ r := by
  let C := ‖(collisionOperatorFromColumns (n := n)).toContinuousLinearMap‖
  have hsum := integrable_finsetSum Finset.univ (fun j _ => integrable_finsetSum Finset.univ (fun i _ => hi j i))
  have hb (t : ℝ) : ‖F t‖ * |t| ^ r ≤ C * ∑ j, ∑ i, ‖F t (Pi.single j 1) i‖ * |t| ^ r := by
    have hh := mul_le_mul_of_nonneg_right (collisionOperator_norm_le_entries (F t)) (show 0 ≤ |t| ^ r by positivity)
    simpa only [Finset.sum_mul, mul_assoc, C] using hh
  have hleft : Integrable (fun t => ‖F t‖ * |t| ^ r) :=
    (hsum.const_mul C).mono' (hF.norm.mul (continuous_abs.pow r).aestronglyMeasurable)
      (Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖F t‖ * |t| ^ r)] using hb t)
  calc
    _ ≤ ∫ t, C * ∑ j, ∑ i, ‖F t (Pi.single j 1) i‖ * |t| ^ r := integral_mono hleft (hsum.const_mul C) hb
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum Finset.univ (fun j _ => integrable_finsetSum Finset.univ (fun i _ => hi j i))]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      exact integral_finsetSum Finset.univ (fun i _ => hi j i)

theorem collisionKernel_tendsto_moment_of_entries {X : Type*} {l : Filter X} {n : ℕ}
    (r : ℕ) {F : X → ℝ → CollisionOperator n} {F₀ : ℝ → CollisionOperator n}
    (hF : ∀ x, AEStronglyMeasurable (F x) volume) (hF₀ : AEStronglyMeasurable F₀ volume)
    (hi : ∀ x j i, Integrable (fun t => ‖(F x t - F₀ t) (Pi.single j 1) i‖ * |t| ^ r))
    (ht : ∀ j i, Tendsto (fun x => ∫ t, ‖(F x t - F₀ t) (Pi.single j 1) i‖ * |t| ^ r) l (𝓝 0)) :
    Tendsto (fun x => ∫ t, ‖F x t - F₀ t‖ * |t| ^ r) l (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun x => integral_nonneg fun t => by positivity)
    (Eventually.of_forall fun x => collisionKernel_moment_norm_bound r ((hF x).sub hF₀) (hi x))
  have hs := tendsto_finsetSum Finset.univ (fun j _ => tendsto_finsetSum Finset.univ (fun i _ => ht j i))
  simpa only [Finset.sum_const_zero, mul_zero, Pi.sub_apply] using hs.const_mul
    ‖(collisionOperatorFromColumns (n := n)).toContinuousLinearMap‖

end BGK

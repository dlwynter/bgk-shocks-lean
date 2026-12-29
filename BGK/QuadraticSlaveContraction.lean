module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting

/-! # A quantitative noncenter contraction from a quadratic remainder -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Metric
open scoped Topology NNReal

variable {E Z F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- This general contraction lemma is applied below to the actual BGK
remainder, with its analytic and numerical hypotheses separately proved. -/
theorem exists_unique_quadratic_slave (S : F →L[ℝ] Z) (N : E × Z → F)
    (b : F) (α : E) {r ρ R B C b₀ : ℝ}
    (hρ : 0 ≤ ρ) (hR : 0 ≤ R) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hρr : ρ < r) (hRρ : R ≤ ρ) (hα : ‖α‖ ≤ ρ)
    (hS : ‖S‖ ≤ B) (hb : ‖b‖ ≤ b₀)
    (hN : ∀ W, ‖W‖ < r → DifferentiableAt ℝ N W ∧
      ‖N W‖ ≤ C * ‖W‖ ^ 2 ∧ ‖fderiv ℝ N W‖ ≤ C * ‖W‖)
    (hball : B * (b₀ + C * ρ ^ 2) ≤ R)
    (hcontract : B * (C * ρ) ≤ 1 / 2) :
    ∃! z : Z, ‖z‖ ≤ R ∧ z = -S (b + N (α, z)) := by
  let T := fun z : Z => -S (b + N (α, z))
  have hW (z : Z) (hz : ‖z‖ ≤ R) : ‖(α, z)‖ ≤ ρ :=
    max_le hα (hz.trans hRρ)
  have hmaps : MapsTo T (closedBall 0 R) (closedBall 0 R) := by
    intro z hz
    have hz' : ‖z‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hz
    have hNz := (hN (α, z) ((hW z hz').trans_lt hρr)).2.1
    have hNρ : ‖N (α, z)‖ ≤ C * ρ ^ 2 := hNz.trans (by gcongr; exact hW z hz')
    have ht : ‖T z‖ ≤ R := by
      dsimp only [T]
      rw [norm_neg]
      calc
        _ ≤ ‖S‖ * ‖b + N (α, z)‖ := S.le_opNorm _
        _ ≤ B * (b₀ + C * ρ ^ 2) := mul_le_mul hS
          ((norm_add_le _ _).trans (add_le_add hb hNρ)) (norm_nonneg _) hB
        _ ≤ R := hball
    simpa only [mem_closedBall, dist_zero_right] using ht
  have hLip (z w : Z) (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
      ‖T z - T w‖ ≤ (1 / 2 : ℝ) * ‖z - w‖ := by
    have hNdiff : ‖N (α, z) - N (α, w)‖ ≤ (C * ρ) * ‖z - w‖ := by
      have h := (convex_closedBall (0 : E × Z) ρ).norm_image_sub_le_of_norm_fderiv_le
        (f := N) (C := C * ρ)
        (fun V hV => (hN V (lt_of_le_of_lt (by simpa only [mem_closedBall, dist_zero_right] using hV) hρr)).1)
        (fun V hV => ((hN V (lt_of_le_of_lt (by simpa only [mem_closedBall, dist_zero_right] using hV) hρr)).2.2).trans
          (mul_le_mul_of_nonneg_left (by simpa only [mem_closedBall, dist_zero_right] using hV) hC))
        (x := (α, w)) (y := (α, z))
        (by simpa only [mem_closedBall, dist_zero_right] using hW w hw)
        (by simpa only [mem_closedBall, dist_zero_right] using hW z hz)
      simpa only [Prod.sub_def, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg (z - w))] using h
    have he : T z - T w = -S (N (α, z) - N (α, w)) := by
      dsimp only [T]
      rw [map_add, map_add, map_sub]
      abel
    rw [he, norm_neg]
    calc
      _ ≤ ‖S‖ * ‖N (α, z) - N (α, w)‖ := S.le_opNorm _
      _ ≤ B * ((C * ρ) * ‖z - w‖) := mul_le_mul hS hNdiff (norm_nonneg _) hB
      _ = (B * (C * ρ)) * ‖z - w‖ := (mul_assoc _ _ _).symm
      _ ≤ (1 / 2 : ℝ) * ‖z - w‖ := mul_le_mul_of_nonneg_right hcontract (norm_nonneg _)
  have hcon : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict T _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
    change dist (T z.val) (T w.val) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist z.val w.val
    rw [dist_eq_norm, dist_eq_norm]
    exact hLip z.val w.val (by simpa only [mem_closedBall, dist_zero_right] using z.property)
      (by simpa only [mem_closedBall, dist_zero_right] using w.property)
  obtain ⟨z, hz, hfixed, _⟩ := hcon.exists_fixedPoint' isClosed_closedBall.isComplete hmaps
    (x := 0) (by simpa only [mem_closedBall, dist_self] using hR) (edist_ne_top _ _)
  have hz' : ‖z‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hz
  refine ⟨z, ⟨hz', hfixed.eq.symm⟩, fun w hw => ?_⟩
  have hh := hLip w z hw.1 hz'
  change ‖T w - T z‖ ≤ _ at hh
  rw [show T w = w from hw.2.symm, hfixed.eq] at hh
  have hzero : ‖w - z‖ = 0 := by linarith [norm_nonneg (w - z)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

end BGK

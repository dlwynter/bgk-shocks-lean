module

public import BGK.QuadraticSlaveContraction

/-! # Quantitative scales for the quadratic slave ball -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology

/-- All numerical conditions for the slave contraction hold on one positive
amplitude interval, including amplitude zero. -/
theorem exists_slave_scale_constants {r B C E M : ℝ}
    (hr : 0 < r) (hB : 0 < B) (hC : 0 < C) (hE : 0 < E) (hM : 0 < M) :
    ∃ R a₀ : ℝ, 0 < R ∧ 0 < a₀ ∧ ∀ a : ℝ, 0 ≤ a → a ≤ a₀ →
      (M + 1) * a < r ∧ R * a ^ 2 ≤ (M + 1) * a ∧
      B * (E * a ^ 2 + C * ((M + 1) * a) ^ 2) ≤ R * a ^ 2 ∧
      B * (C * ((M + 1) * a)) ≤ 1 / 2 := by
  let R := B * (E + C * (M + 1) ^ 2) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have ht₁ : Tendsto (fun a : ℝ => R * a) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using (show Continuous (fun a : ℝ => R * a) from by fun_prop).tendsto (0 : ℝ)
  have ht₂ : Tendsto (fun a : ℝ => (M + 1) * a) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using (show Continuous (fun a : ℝ => (M + 1) * a) from by fun_prop).tendsto (0 : ℝ)
  have ht₃ : Tendsto (fun a : ℝ => B * (C * ((M + 1) * a))) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using (show Continuous (fun a : ℝ => B * (C * ((M + 1) * a))) from by fun_prop).tendsto (0 : ℝ)
  have he : ∀ᶠ a : ℝ in 𝓝 0,
      R * a < 1 ∧ (M + 1) * a < r ∧ B * (C * ((M + 1) * a)) < 1 / 2 :=
    (ht₁.eventually (gt_mem_nhds zero_lt_one)).and
      ((ht₂.eventually (gt_mem_nhds hr)).and (ht₃.eventually (gt_mem_nhds (by norm_num))))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨R, ε / 2, hR, half_pos hε, fun a ha haε => ?_⟩
  have haB : a ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ha]
    linarith
  obtain ⟨haR, har, hac⟩ := hball haB
  refine ⟨har, ?_, ?_, hac.le⟩
  · have hh := mul_le_mul_of_nonneg_right haR.le ha
    nlinarith [mul_nonneg hM.le ha]
  · have heq : B * (E * a ^ 2 + C * ((M + 1) * a) ^ 2) =
        (R - 1) * a ^ 2 := by dsimp only [R]; ring
    rw [heq]
    nlinarith [sq_nonneg a]

end BGK

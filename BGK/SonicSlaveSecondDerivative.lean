module

public import BGK.SonicSlaveFirstDerivative
public import BGK.SlaveSecondDerivative

/-! # Uniform second derivative of the actual sonic slave -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set Metric
open scoped Topology ContDiff BoundedContinuousFunction

attribute [local irreducible] sonicSlaveSolverL fluxSonicPhysicalInverseL

instance scalarSlaveSecondDerivativeNorm :
    Norm (ScalarPath →L[ℝ] (ScalarPath →L[ℝ] NoncenterPath)) :=
  ContinuousLinearMap.hasOpNorm (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := ScalarPath) (F := ScalarPath →L[ℝ] NoncenterPath)

/-- Both total derivatives of the actual unnormalized slave have size
`O(a^2)`, on one positive sonic interval. -/
theorem exists_uniform_BGK_slave_two_derivatives (n : ℕ) {M : ℝ} (hM : 0 < M) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ, ∃ δ R K₁ K₂ : ℝ,
      0 < δ ∧ 0 < R ∧ 0 < K₁ ∧ 0 < K₂ ∧
      ∀ m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ), ∃ hm : 0 < m,
        ∃ D : BGKSlaveMapData n κ hκ m hm M R, ∀ w : ScalarPath, ‖w‖ < M →
          ‖fderiv ℝ D.toFun w‖ ≤ K₁ * amplitude (gasDimension n) m ^ 2 ∧
          ‖fderiv ℝ (fderiv ℝ D.toFun) w‖ ≤ K₂ * amplitude (gasDimension n) m ^ 2 := by
  obtain ⟨κ, hκ, δ₀, R, K₁, hδ₀, hR, hK₁, hs⟩ := exists_uniform_BGK_slave_first_derivative n hM
  let m₀ : SonicParameter := ⟨upstreamSpeed n 1, (upstreamSpeed_sonic n).1⟩
  obtain ⟨_, D₀, _⟩ := hs m₀.val ⟨le_rfl, by dsimp only [m₀]; linarith⟩
  obtain ⟨δN, r, C, hδN, hr, hC, hN⟩ := exists_sonic_fixed_chart_nonlinear_bounds n hκ D₀.base_mem
  obtain ⟨B, hB, hS⟩ := sonicSlaveSolverL_eventually_bounded n m₀
  have ha₀ : amplitude (gasDimension n) m₀.val = 0 :=
    amplitude_at_sonic (gasDimension_ge_one n) m₀.property (upstreamSpeed_sonic n).2
  have hat : Tendsto (fun s : SonicParameter => amplitude (gasDimension n) s.val) (𝓝 m₀) (𝓝 0) := by
    simpa only [ContinuousAt, ha₀] using (continuous_sonicAmplitude n).continuousAt (x := m₀)
  have ht₁ := hat.const_mul R
  have ht₂ := hat.const_mul (M + 1)
  have ht₃ := (ht₂.const_mul C).const_mul B
  have ht₄ := hat.const_mul K₁
  simp only [mul_zero] at ht₁ ht₂ ht₃ ht₄
  have he := hS.and ((ht₁.eventually (gt_mem_nhds zero_lt_one)).and
    ((ht₂.eventually (gt_mem_nhds hr)).and
      ((ht₃.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
        (ht₄.eventually (gt_mem_nhds zero_lt_one)))))
  obtain ⟨δ₁, hδ₁, hI⟩ := sonic_eventually_closed_interval m₀ _ he
  let K₂ := 8 * B * C
  have hK₂ : 0 < K₂ := by dsimp [K₂]; positivity
  refine ⟨κ, hκ, min δ₀ (min δN δ₁), R, K₁, K₂,
    lt_min hδ₀ (lt_min hδN hδ₁), hR, hK₁, hK₂, fun m hm => ?_⟩
  have hm₀ : m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ₀) :=
    ⟨hm.1, hm.2.trans (add_le_add le_rfl (min_le_left _ _))⟩
  have hmN : m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δN) :=
    ⟨hm.1, hm.2.trans (add_le_add le_rfl ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hm₁ : m ∈ Icc m₀.val (m₀.val + δ₁) :=
    ⟨hm.1, hm.2.trans (add_le_add le_rfl ((min_le_right _ _).trans (min_le_right _ _)))⟩
  obtain ⟨hm', D, hD⟩ := hs m hm₀
  obtain ⟨_, hSm, hRa, hρr, hsmall₀, hKa⟩ := hI m hm₁
  obtain ⟨_, hNm⟩ := hN m hmN
  refine ⟨hm', D, fun w hw => ⟨hD w hw, ?_⟩⟩
  let a := amplitude (gasDimension n) m
  let S := sonicSlaveSolverL (n := n) hm'
  let N := fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)
  let b := a ^ 2 • sonicForcingPath n m
  have ha : 0 ≤ a := sonicAmplitude_nonneg_of_ge n hm.1
  have hWa : ‖(a • w, D.toFun w)‖ ≤ (M + 1) * a := by
    apply max_le
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
      nlinarith [mul_le_mul_of_nonneg_left hw.le ha]
    · have hz := D.norm_bound w hw.le
      have hh := mul_le_mul_of_nonneg_right hRa.le ha
      change ‖D.toFun w‖ ≤ (M + 1) * a
      change ‖D.toFun w‖ ≤ R * a ^ 2 at hz
      change R * a * a ≤ 1 * a at hh
      nlinarith [mul_nonneg hM.le ha]
  have hWr : ‖(a • w, D.toFun w)‖ < r := hWa.trans_lt hρr
  have hNr := (hNm (a • w, D.toFun w) hWr).2 (shockCollisionFlux n m)
  have hSN : ‖S‖ * ‖fderiv ℝ N (a • w, D.toFun w)‖ ≤ B * (C * ((M + 1) * a)) := by
    have hDN := hNr.2.2.1.trans (mul_le_mul_of_nonneg_left hWa hC.le)
    exact mul_le_mul hSm hDN (norm_nonneg (fderiv ℝ N (a • w, D.toFun w))) hB.le
  have hsmall : ‖S‖ * ‖fderiv ℝ N (a • w, D.toFun w)‖ ≤ 1 / 2 := hSN.trans hsmall₀.le
  have heq : D.toFun =ᶠ[𝓝 w] fun v => -S (b + N (a • v, D.toFun v)) := by
    have hnb : ball (0 : ScalarPath) M ∈ 𝓝 w := isOpen_ball.mem_nhds
      (by simpa only [mem_ball, dist_zero_right] using hw)
    filter_upwards [hnb] with v hv
    have hv' : ‖v‖ ≤ M := (show ‖v‖ < M by simpa only [mem_ball, dist_zero_right] using hv).le
    exact (sonicSlave_equation_iff hκ hm' D.base_mem _).mp (D.equation v hv')
  have hP : |a| + ‖fderiv ℝ D.toFun w‖ ≤ 2 * a := by
    rw [abs_of_nonneg ha]
    have hh := mul_le_mul_of_nonneg_right hKa.le ha
    have hd := hD w hw
    change K₁ * a * a ≤ 1 * a at hh
    change ‖fderiv ℝ D.toFun w‖ ≤ K₁ * a ^ 2 at hd
    nlinarith
  have hdd := norm_fderiv_fderiv_slave_solution_le S N b a
    ((D.smooth w hw).of_le (by simp)) (hNr.1.of_le (by simp)) heq hsmall
  have hnN : 0 ≤ ‖fderiv ℝ (fderiv ℝ N) (a • w, D.toFun w)‖ := by
    exact ContinuousLinearMap.opNorm_nonneg (𝕜 := ℝ) (𝕜₂ := ℝ)
      (E := FluxPath) (F := FluxPath →L[ℝ] CollisionMomentPaths n) _
  calc
    _ ≤ 2 * ‖S‖ * ‖fderiv ℝ (fderiv ℝ N) (a • w, D.toFun w)‖ *
        (|a| + ‖fderiv ℝ D.toFun w‖) ^ 2 := hdd
    _ ≤ 2 * B * C * (2 * a) ^ 2 := by
      gcongr <;> first | exact hnN | positivity | exact hSm | exact hNr.2.2.2 | exact hP
    _ = K₂ * amplitude (gasDimension n) m ^ 2 := by dsimp only [K₂, a]; ring

end BGK

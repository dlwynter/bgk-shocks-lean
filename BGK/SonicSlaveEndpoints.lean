module

public import BGK.FluxPathEndpoints
public import BGK.ClosedContractionInvariant

/-! # Endpoint preservation of the actual nonlinear slave -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set Metric
open scoped Topology ContDiff BoundedContinuousFunction

attribute [local irreducible] sonicSlaveSolverL fluxSonicPhysicalInverseL

theorem sonicSlaveIteration_eq_sub_actual {n : ℕ} {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ) (W : FluxPath) :
    -sonicSlaveSolverL (n := n) hm (amplitude (gasDimension n) m ^ 2 • sonicForcingPath n m +
      fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m) W) =
    W.2 - sonicSlaveSolverL (n := n) hm
      (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m) (sonicFluxPath n m + W)) := by
  have hforce : fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m) (sonicFluxPath n m) =
      amplitude (gasDimension n) m ^ 2 • sonicForcingPath n m := by
    rw [fullFluxPathMomentOperator_sonic hκ hm.ne' hA]
    unfold sonicForcingPath
    rw [smul_smul, mul_comm]
  have he : amplitude (gasDimension n) m ^ 2 • sonicForcingPath n m +
      fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m) W =
      fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m) (sonicFluxPath n m + W) -
        fderiv ℝ (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)) (sonicFluxPath n m) W := by
    rw [fluxPathNonlinearRemainder, hforce]
    abel
  rw [he, map_sub, sonicSlaveSolverL_derivative hκ hm hA]
  abel

/-- On a nontrivial sonic interval the actual normalized slave has the
previous uniform derivative bounds and vanishes at both spatial ends for
every center path with limits `+1,-1`. Endpoint preservation is proved by
iteration in a closed space, not imposed on the chosen slave. -/
theorem exists_uniform_BGK_slave_with_endpoints (n : ℕ) {M : ℝ} (hM : 0 < M) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ, ∃ δ R K₁ K₂ : ℝ,
      0 < δ ∧ 0 < R ∧ 0 < K₁ ∧ 0 < K₂ ∧
      ∀ m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ), ∃ hm : 0 < m,
        ∃ D : BGKSlaveMapData n κ hκ m hm M R,
          (∀ w : ScalarPath, ‖w‖ ≤ M → ‖D.normalized w‖ ≤ R) ∧
          (∀ w : ScalarPath, ‖w‖ < M → ContDiffAt ℝ ∞ D.normalized w ∧
            ‖fderiv ℝ D.normalized w‖ ≤ K₁ ∧
            ‖fderiv ℝ (fderiv ℝ D.normalized) w‖ ≤ K₂) ∧
          (∀ w : ScalarPath, ‖w‖ ≤ M → Tendsto w atBot (𝓝 1) → Tendsto w atTop (𝓝 (-1)) →
            NoncenterZeroEnds (D.normalized w)) ∧
          (∀ w : ScalarPath, ‖w‖ ≤ M → ‖sonicSlaveSolverL (n := n) hm‖ *
            ‖fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m))
              (amplitude (gasDimension n) m • w, D.toFun w)‖ ≤ 1 / 2) := by
  obtain ⟨κ, hκ, δ₀, R, K₁, K₂, hδ₀, hR, hK₁, hK₂, hs⟩ := exists_uniform_BGK_normalized_slave n hM
  let m₀ : SonicParameter := ⟨upstreamSpeed n 1, (upstreamSpeed_sonic n).1⟩
  obtain ⟨_, D₀, _, _⟩ := hs m₀.val ⟨le_rfl, by dsimp only [m₀]; linarith⟩
  obtain ⟨δN, r, C, hδN, hr, hC, hN⟩ := exists_sonic_fixed_chart_nonlinear_bounds n hκ D₀.base_mem
  obtain ⟨B, hB, hS⟩ := sonicSlaveSolverL_eventually_bounded n m₀
  have ha₀ : amplitude (gasDimension n) m₀.val = 0 :=
    amplitude_at_sonic (gasDimension_ge_one n) m₀.property (upstreamSpeed_sonic n).2
  have hat : Tendsto (fun s : SonicParameter => amplitude (gasDimension n) s.val) (𝓝 m₀) (𝓝 0) := by
    simpa only [ContinuousAt, ha₀] using (continuous_sonicAmplitude n).continuousAt (x := m₀)
  have ht₁ := hat.const_mul (2 * R)
  have ht₂ := hat.const_mul (M + 1)
  have ht₃ := (ht₂.const_mul C).const_mul B
  simp only [mul_zero] at ht₁ ht₂ ht₃
  have he := hS.and ((ht₁.eventually (gt_mem_nhds zero_lt_one)).and
    ((ht₂.eventually (gt_mem_nhds hr)).and (ht₃.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))))
  obtain ⟨δ₁, hδ₁, hI⟩ := sonic_eventually_closed_interval m₀ _ he
  refine ⟨κ, hκ, min δ₀ (min δN δ₁), R, K₁, K₂,
    lt_min hδ₀ (lt_min hδN hδ₁), hR, hK₁, hK₂, fun m hm => ?_⟩
  have hm₀ : m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ₀) :=
    ⟨hm.1, hm.2.trans (add_le_add le_rfl (min_le_left _ _))⟩
  have hmN : m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δN) :=
    ⟨hm.1, hm.2.trans (add_le_add le_rfl ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hm₁ : m ∈ Icc m₀.val (m₀.val + δ₁) :=
    ⟨hm.1, hm.2.trans (add_le_add le_rfl ((min_le_right _ _).trans (min_le_right _ _)))⟩
  obtain ⟨hm', D, hDnorm, hDder⟩ := hs m hm₀
  obtain ⟨_, hSm, hRa, hρr, hsmall₀⟩ := hI m hm₁
  obtain ⟨_, hNm⟩ := hN m hmN
  let a := amplitude (gasDimension n) m
  let S := sonicSlaveSolverL (n := n) hm'
  let N := fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)
  let b := a ^ 2 • sonicForcingPath n m
  have ha : 0 ≤ a := sonicAmplitude_nonneg_of_ge n hm.1
  have hWa (w : ScalarPath) (hw : ‖w‖ ≤ M) (Z : NoncenterPath)
      (hZ : ‖Z‖ ≤ 2 * (R * a ^ 2)) : ‖(a • w, Z)‖ ≤ (M + 1) * a := by
    apply max_le
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
      nlinarith [mul_le_mul_of_nonneg_left hw ha]
    · have hh := mul_le_mul_of_nonneg_right hRa.le ha
      change 2 * R * a * a ≤ 1 * a at hh
      nlinarith [mul_nonneg hM.le ha]
  have hdata (w : ScalarPath) (hw : ‖w‖ ≤ M) (Z : NoncenterPath) (hZ : ‖Z‖ ≤ 2 * (R * a ^ 2)) :=
    hNm (a • w, Z) ((hWa w hw Z hZ).trans_lt hρr)
  have hDN (w : ScalarPath) (hw : ‖w‖ ≤ M) (Z : NoncenterPath) (hZ : ‖Z‖ ≤ 2 * (R * a ^ 2)) :
      DifferentiableAt ℝ N (a • w, Z) ∧ ‖S‖ * ‖fderiv ℝ N (a • w, Z)‖ ≤ 1 / 2 := by
    have hd := (hdata w hw Z hZ).2 (shockCollisionFlux n m)
    refine ⟨hd.1.differentiableAt (by simp), ?_⟩
    have hb : ‖fderiv ℝ N (a • w, Z)‖ ≤ C * ((M + 1) * a) :=
      hd.2.2.1.trans (mul_le_mul_of_nonneg_left (hWa w hw Z hZ) hC.le)
    exact (mul_le_mul hSm hb (norm_nonneg (fderiv ℝ N (a • w, Z))) hB.le).trans hsmall₀.le
  refine ⟨hm', D, (fun w hw => (hDnorm w hw).1), hDder, ?_, ?_⟩
  · intro w hw hwl hwr
    let T := fun Z : NoncenterPath => -S (b + N (a • w, Z))
    have hzfixed : T (D.toFun w) = D.toFun w :=
      ((sonicSlave_equation_iff hκ hm' D.base_mem _).mp (D.equation w hw)).symm
    have hzends : NoncenterZeroEnds (D.toFun w) := by
      apply closed_property_of_small_fixedPoint T (by positivity : 0 ≤ R * a ^ 2)
        (D.norm_bound w hw) hzfixed
        (fun _ _ hu hv => norm_slave_iteration_sub_le S N b (a • w) (hDN w hw) hu hv)
        isClosed_noncenterZeroEnds noncenterZeroEnds_zero
      intro Z hZ hends
      change NoncenterZeroEnds (-sonicSlaveSolverL (n := n) hm'
        (amplitude (gasDimension n) m ^ 2 • sonicForcingPath n m +
          fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m) (a • w, Z)))
      rw [sonicSlaveIteration_eq_sub_actual hκ hm' D.base_mem]
      exact hends.sub (sonicSlaveSolverL_zero_ends hm' _
        (fullFluxPathMomentOperator_shock_zero_ends hκ hm' w Z (hdata w hw Z hZ).1 hwl hwr hends))
    exact hzends.smul _
  · intro w hw
    apply (hDN w hw (D.toFun w) ?_).2
    exact (D.norm_bound w hw).trans (by
      change R * a ^ 2 ≤ 2 * (R * a ^ 2)
      nlinarith [mul_nonneg hR.le (sq_nonneg a)])

end BGK

module

public import BGK.CaptureQuadraticBounds

/-! # Exhaustive identification with the constructed nonlinear slave -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology ContDiff BoundedContinuousFunction

theorem small_slave_fixed_point_unique
    {E Z F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : F →L[ℝ] Z) (N : E × Z → F) (b : F) (α : E) (z y : Z)
    {B C r ρ : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hρr : ρ < r)
    (hS : ‖S‖ ≤ B)
    (hN : ∀ U, ‖U‖ < r → DifferentiableAt ℝ N U ∧ ‖fderiv ℝ N U‖ ≤ C * ‖U‖)
    (hz : ‖(α, z)‖ ≤ ρ) (hy : ‖(α, y)‖ ≤ ρ)
    (hez : z = -S (b + N (α, z))) (hey : y = -S (b + N (α, y)))
    (hsmall : B * C * ρ ≤ 1 / 2) : z = y := by
  have hNdiff := norm_sub_le_of_linear_fderiv_bound hC hρ hρr hN hz hy
  have hnorm : ‖(α, z) - (α, y)‖ = ‖z - y‖ := by
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  rw [hnorm] at hNdiff
  have he : z - y = -S (N (α, z) - N (α, y)) := by
    calc
      _ = -S (b + N (α, z)) - -S (b + N (α, y)) := congrArg₂ (fun v w : Z => v - w) hez hey
      _ = _ := by rw [map_sub, map_add, map_add]; abel
  have hb : ‖z - y‖ ≤ (B * C * ρ) * ‖z - y‖ := by
    conv_lhs => rw [he, norm_neg]
    calc
      _ ≤ B * ‖N (α, z) - N (α, y)‖ := S.le_of_opNorm_le hS _
      _ ≤ B * (C * ρ * ‖z - y‖) := mul_le_mul_of_nonneg_left hNdiff hB
      _ = _ := by ring
  have hs := mul_le_mul_of_nonneg_right hsmall (norm_nonneg (z - y))
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _)))

attribute [local irreducible] sonicSlaveSolverL fluxSonicPhysicalInverseL

/-- An arbitrary original weak profile is on any constructed slave map in
the same chart. Its membership in the slave's original quadratic ball is
not assumed: both solutions are compared in the proved small neighborhood. -/
theorem exists_uniform_weak_slave_capture (n : ℕ) {κ M R : ℝ} (hκ : 0 < κ)
    (hbase : sonicFluxPath n (upstreamSpeed n 1) ∈ FluxPathGaussianDomain n κ)
    (hM : 2 ≤ M) (hR : 0 < R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Ma : ℝ, 1 < Ma → Ma < 1 + δ →
      ∀ p : CompactMaxwellianPath n, p.IsShockMomentPath Ma →
      ∀ hm : 0 < upstreamSpeed n Ma,
      ∀ D : BGKSlaveMapData n κ hκ (upstreamSpeed n Ma) hm M R,
        let a := amplitude (gasDimension n) (upstreamSpeed n Ma)
        let W := p.captureFluxPath - sonicFluxPath n (upstreamSpeed n Ma)
        W.2 = D.toFun (a⁻¹ • W.1) := by
  let m₀ : SonicParameter := ⟨upstreamSpeed n 1, (upstreamSpeed_sonic n).1⟩
  obtain ⟨δN, r, C, hδN, hr, hC, hN⟩ := exists_sonic_fixed_chart_nonlinear_bounds n hκ hbase
  obtain ⟨B, hB, hS⟩ := sonicSlaveSolverL_eventually_bounded n m₀
  let e := min r ((1 / 2) / (B * C))
  have he : 0 < e := lt_min hr (by positivity)
  have ha₀ : amplitude (gasDimension n) m₀.val = 0 :=
    amplitude_at_sonic (gasDimension_ge_one n) m₀.property (upstreamSpeed_sonic n).2
  have hsmall : ∀ᶠ s : SonicParameter in 𝓝 m₀, (2 + R) * amplitude (gasDimension n) s.val < e := by
    have hh := ((continuous_sonicAmplitude n).const_mul (2 + R)).continuousAt (x := m₀)
    exact hh.eventually (gt_mem_nhds (show (2 + R) * amplitude (gasDimension n) m₀.val < e by
      rw [ha₀, mul_zero]
      exact he))
  obtain ⟨δI, hδI, hI⟩ := sonic_eventually_closed_interval m₀ _ (hS.and hsmall)
  obtain ⟨δS, hδS, hSmall⟩ := exists_uniform_weak_flux_path_smallness n he
  obtain ⟨δA, hδA, hAmp⟩ := exists_uniform_weak_amplitude_bound n
  refine ⟨min δS (min δA (min δN δI / m₀.val)),
    lt_min hδS (lt_min hδA (div_pos (lt_min hδN hδI) m₀.property)), fun Ma hMa hMδ p hp hm D => ?_⟩
  let m := upstreamSpeed n Ma
  let a := amplitude (gasDimension n) m
  let W := p.captureFluxPath - sonicFluxPath n m
  let u := a⁻¹ • W.1
  have ha : 0 < a := amplitude_pos (gasDimension_ge_one n) hm (upstream_supersonic n hMa).2
  have ha1 : a ≤ 1 := by
    have hh := downstream_volume_pos (gasDimension_ge_one n) hm
    dsimp [a, m, amplitude]
    linarith
  have hW : ‖W‖ < e := hSmall Ma hMa (hMδ.trans_le (add_le_add le_rfl (min_le_left _ _))) p hp
  have hα : ‖W.1‖ ≤ 2 * a := hAmp Ma hMa
    (hMδ.trans_le (add_le_add le_rfl ((min_le_right _ _).trans (min_le_left _ _)))) p hp
  have hu : ‖u‖ ≤ M := by
    change ‖a⁻¹ • W.1‖ ≤ M
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
    calc
      _ ≤ a⁻¹ * (2 * a) := mul_le_mul_of_nonneg_left hα (inv_nonneg.mpr ha.le)
      _ = 2 := by field_simp
      _ ≤ M := hM
  have hau : a • u = W.1 := by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  let V : FluxPath := (W.1, D.toFun u)
  have hVbound : ‖V‖ ≤ (2 + R) * a := by
    apply max_le
    · exact hα.trans (by nlinarith [mul_pos hR ha])
    · have hh : a ^ 2 ≤ a := by nlinarith
      exact (D.norm_bound u hu).trans
        ((mul_le_mul_of_nonneg_left hh hR.le).trans (by linarith))
  have hmi := upstreamSpeed_mem_sonic_interval hMa.le
    (hMδ.le.trans (add_le_add le_rfl ((min_le_right _ _).trans (min_le_right _ _))))
  have hmN : m ∈ Icc m₀.val (m₀.val + δN) :=
    ⟨hmi.1, hmi.2.trans (add_le_add le_rfl (min_le_left _ _))⟩
  have hmI : m ∈ Icc m₀.val (m₀.val + δI) :=
    ⟨hmi.1, hmi.2.trans (add_le_add le_rfl (min_le_right _ _))⟩
  obtain ⟨_, hSm, hAm⟩ := hI m hmI
  have hV : ‖V‖ < e := hVbound.trans_lt hAm
  obtain ⟨hA, hNm⟩ := hN m hmN
  have hdomain := (hNm W (hW.trans_le (min_le_left _ _))).1
  have hz : fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m) (sonicFluxPath n m + W) = 0 := by
    have hw : sonicFluxPath n m + W = p.captureFluxPath := by dsimp [W]; abel
    rw [hw] at hdomain ⊢
    exact p.captureFluxPath_momentOperator_zero hp hMa hκ hdomain
  have heW := (sonicSlave_equation_iff hκ hm hA W).mp
    (show sonicSlaveSolverL hm (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m) (sonicFluxPath n m + W)) = 0 by
      rw [hz, map_zero])
  have heV := (sonicSlave_equation_iff hκ hm hA (a • u, D.toFun u)).mp (D.equation u hu)
  rw [hau] at heV
  let ρ := max ‖W‖ ‖V‖
  have hρ : 0 ≤ ρ := (norm_nonneg W).trans (le_max_left _ _)
  have hρe : ρ < e := max_lt hW hV
  have hcoef : B * C * ρ ≤ 1 / 2 := by
    have hh := (lt_div_iff₀ (mul_pos hB hC)).mp (hρe.trans_le (min_le_right _ _))
    nlinarith
  exact small_slave_fixed_point_unique (sonicSlaveSolverL (n := n) hm)
    (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m))
    (a ^ 2 • sonicForcingPath n m) W.1 W.2 (D.toFun u) hB.le hC.le hρ
    (hρe.trans_le (min_le_left _ _)) hSm
    (fun U hU => ⟨((hNm U hU).2 _).1.differentiableAt (by simp), ((hNm U hU).2 _).2.2.1⟩)
    (le_max_left _ _) (le_max_right _ _) heW heV hcoef

end BGK

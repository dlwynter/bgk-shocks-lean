module

public import BGK.WeakUniformFluxSmallness

/-! # The first quantitative estimate for arbitrary weak profiles

The noncenter component is controlled by the actual center size and the
shock amplitude, before the Burgers scaling has been established.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology BoundedContinuousFunction

theorem rough_slave_bound
    {E Z F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : F →L[ℝ] Z) (b N : F) (W : E × Z) {a B C A : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hS : ‖S‖ ≤ B) (hb : ‖b‖ ≤ A) (hN : ‖N‖ ≤ C * ‖W‖ ^ 2)
    (he : W.2 = -S (a ^ 2 • b + N)) (hsmall : B * C * ‖W‖ ≤ 1 / 2) :
    ‖W.2‖ ≤ (2 * B * (A + C)) * (a ^ 2 + ‖W.1‖ ^ 2) := by
  have hsquare : ‖W‖ ^ 2 ≤ ‖W.1‖ ^ 2 + ‖W‖ * ‖W.2‖ := by
    rw [Prod.norm_def]
    rcases le_total ‖W.1‖ ‖W.2‖ with h | h
    · rw [max_eq_right h]
      nlinarith [sq_nonneg ‖W.1‖]
    · rw [max_eq_left h]
      nlinarith [norm_nonneg W.1, norm_nonneg W.2]
  have hbase : ‖W.2‖ ≤ B * (a ^ 2 * A + C * (‖W.1‖ ^ 2 + ‖W‖ * ‖W.2‖)) := by
    calc
      _ = ‖S (a ^ 2 • b + N)‖ := by rw [he, norm_neg]
      _ ≤ ‖S‖ * ‖a ^ 2 • b + N‖ := S.le_opNorm _
      _ ≤ B * (a ^ 2 * A + C * (‖W.1‖ ^ 2 + ‖W‖ * ‖W.2‖)) := by
        apply mul_le_mul hS _ (norm_nonneg _) hB
        apply (norm_add_le _ _).trans
        apply add_le_add
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg a)]
          exact mul_le_mul_of_nonneg_left hb (sq_nonneg a)
        · exact hN.trans (mul_le_mul_of_nonneg_left hsquare hC)
  have habsorb := mul_le_mul_of_nonneg_right hsmall (norm_nonneg W.2)
  have hcoef : B * (a ^ 2 * A + C * ‖W.1‖ ^ 2) ≤
      B * (A + C) * (a ^ 2 + ‖W.1‖ ^ 2) := by
    have h1 := mul_nonneg hC (sq_nonneg a)
    have h2 := mul_nonneg hA (sq_nonneg ‖W.1‖)
    nlinarith [mul_nonneg hB h1, mul_nonneg hB h2]
  nlinarith

theorem upstreamSpeed_mem_sonic_interval {n : ℕ} {Ma δ : ℝ}
    (hMa : 1 ≤ Ma) (hδ : Ma ≤ 1 + δ / upstreamSpeed n 1) :
    upstreamSpeed n Ma ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ) := by
  have hm := (upstreamSpeed_sonic n).1
  have he : upstreamSpeed n Ma = upstreamSpeed n 1 * Ma := by simp only [upstreamSpeed, mul_one]
  constructor
  · rw [he]
    nlinarith
  · have hh := mul_le_mul_of_nonneg_left hδ hm.le
    have hc : upstreamSpeed n 1 * (δ / upstreamSpeed n 1) = δ := by field_simp
    rw [mul_add, mul_one, hc] at hh
    rw [he]
    exact hh

attribute [local irreducible] sonicSlaveSolverL fluxSonicPhysicalInverseL

/-- The manuscript's rough slave estimate, for every actual weak-shock
moment path. All smallness, Gaussian, Taylor and inverse inputs are proved. -/
theorem exists_uniform_weak_rough_slave_bound (n : ℕ) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
      ∀ Ma : ℝ, 1 < Ma → Ma < 1 + δ → ∀ p : CompactMaxwellianPath n,
        p.IsShockMomentPath Ma →
        let W := p.captureFluxPath - sonicFluxPath n (upstreamSpeed n Ma)
        ‖W.2‖ ≤ K * (amplitude (gasDimension n) (upstreamSpeed n Ma) ^ 2 + ‖W.1‖ ^ 2) := by
  let m₀ : SonicParameter := ⟨upstreamSpeed n 1, (upstreamSpeed_sonic n).1⟩
  obtain ⟨κ, hκ, δ₀, r, C, hδ₀, hr, hC, hN⟩ := exists_sonic_uniform_nonlinear_bounds n
  obtain ⟨B, hB, hS⟩ := sonicSlaveSolverL_eventually_bounded n m₀
  let A := ‖sonicForcingPath n m₀.val‖ + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have he : ∀ᶠ s : SonicParameter in 𝓝 m₀, ‖sonicForcingPath n s.val‖ ≤ A := by
    exact (((continuous_sonicForcingPath n).norm.continuousAt).eventually
      (gt_mem_nhds (show ‖sonicForcingPath n m₀.val‖ < A by dsimp [A]; linarith))).mono (fun _ h => h.le)
  obtain ⟨δ₁, hδ₁, hI⟩ := sonic_eventually_closed_interval m₀ _ (hS.and he)
  let e := min r ((1 / 2) / (B * C))
  have hepos : 0 < e := lt_min hr (by positivity)
  obtain ⟨δs, hδs, hs⟩ := exists_uniform_weak_flux_path_smallness n hepos
  refine ⟨min δs (min δ₀ δ₁ / m₀.val), 2 * B * (A + C),
    lt_min hδs (div_pos (lt_min hδ₀ hδ₁) m₀.property), by positivity, fun Ma hMa hMδ p hp => ?_⟩
  let m := upstreamSpeed n Ma
  let W := p.captureFluxPath - sonicFluxPath n m
  have hW : ‖W‖ < e := hs Ma hMa (hMδ.trans_le (add_le_add le_rfl (min_le_left _ _))) p hp
  have hmδ : m ∈ Icc m₀.val (m₀.val + min δ₀ δ₁) :=
    upstreamSpeed_mem_sonic_interval hMa.le (hMδ.le.trans (add_le_add le_rfl (min_le_right _ _)))
  have hmδ₀ : m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ₀) :=
    ⟨hmδ.1, hmδ.2.trans (add_le_add le_rfl (min_le_left _ _))⟩
  have hmδ₁ : m ∈ Icc m₀.val (m₀.val + δ₁) :=
    ⟨hmδ.1, hmδ.2.trans (add_le_add le_rfl (min_le_right _ _))⟩
  obtain ⟨hm, hSm, hAm⟩ := hI m hmδ₁
  obtain ⟨hbase, hn⟩ := hN m hmδ₀
  obtain ⟨hdomain, hrem⟩ := hn W (hW.trans_le (min_le_left _ _))
  have hfull : fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m) (sonicFluxPath n m + W) = 0 := by
    have hw : sonicFluxPath n m + W = p.captureFluxPath := by dsimp [W]; abel
    rw [hw] at hdomain ⊢
    exact p.captureFluxPath_momentOperator_zero hp hMa hκ hdomain
  have hslave := (sonicSlave_equation_iff hκ hm hbase W).mp
    (show sonicSlaveSolverL (n := n) hm
      (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m) (sonicFluxPath n m + W)) = 0 by
      rw [hfull, map_zero])
  have hsmall : B * C * ‖W‖ ≤ 1 / 2 := by
    have hh := (lt_div_iff₀ (mul_pos hB hC)).mp (hW.trans_le (min_le_right _ _))
    nlinarith
  exact rough_slave_bound (sonicSlaveSolverL (n := n) hm) (sonicForcingPath n m)
    (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m) W) W
    hB.le hC.le hA.le hSm hAm (hrem _).2.1 hslave hsmall

end BGK

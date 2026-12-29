module

public import BGK.SonicUniformRoughBurgers

/-! # Arbitrarily small relative scalar error for every weak shock -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology BoundedContinuousFunction

theorem norm_prod_sq_le_center_slave {E Z : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup Z] (W : E × Z) :
    ‖W‖ ^ 2 ≤ ‖W.1‖ ^ 2 + ‖W‖ * ‖W.2‖ := by
  rw [Prod.norm_def]
  rcases le_total ‖W.1‖ ‖W.2‖ with h | h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg ‖W.1‖]
  · rw [max_eq_left h]
    nlinarith [norm_nonneg W.1, norm_nonneg W.2]

theorem rough_total_sq_le {E Z : Type*} [NormedAddCommGroup E] [NormedAddCommGroup Z]
    (W : E × Z) {a K : ℝ} (hZ : ‖W.2‖ ≤ K * (a ^ 2 + ‖W.1‖ ^ 2))
    (hsmall : ‖W‖ * K ≤ 1) : a ^ 2 + ‖W‖ ^ 2 ≤ 2 * (a ^ 2 + ‖W.1‖ ^ 2) := by
  have hh := norm_prod_sq_le_center_slave W
  have hmul := mul_le_mul_of_nonneg_left hZ (norm_nonneg W)
  have hs := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ a ^ 2 + ‖W.1‖ ^ 2 by positivity)
  nlinarith

/-- The scalar error is arbitrarily small relative to the quadratic size,
uniformly over ALL original admissible weak-shock moment paths. -/
theorem exists_uniform_weak_relative_burgers_error (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ Ma : ℝ, 1 < Ma → Ma < 1 + δ → ∀ p : CompactMaxwellianPath n,
        p.IsShockMomentPath Ma →
        let W := p.captureFluxPath - sonicFluxPath n (upstreamSpeed n Ma)
        ∃ W' : FluxPath,
          HasDerivAt (fun s => fluxTranslateL s W) W' 0 ∧ FluxUniformContinuous W' ∧
          (∀ x, HasDerivAt (fun y => fluxEvaluationL y W) (fluxEvaluationL x W') x) ∧
          ‖W'.1 + weakBurgersSpeed (gasDimension n) (upstreamSpeed n Ma) •
            (BoundedContinuousFunction.const ℝ (amplitude (gasDimension n) (upstreamSpeed n Ma) ^ 2) - W.1 * W.1)‖ ≤
            ε * (amplitude (gasDimension n) (upstreamSpeed n Ma) ^ 2 + ‖W.1‖ ^ 2) := by
  obtain ⟨δZ, KZ, hδZ, hKZ, hZ⟩ := exists_uniform_weak_rough_slave_bound n
  obtain ⟨δD, KD, hδD, hKD, hD⟩ := exists_uniform_weak_rough_derivative_bound n
  obtain ⟨κ, hκ, δR, r, KR, hδR, hr, hKR, hR⟩ := exists_sonic_uniform_rough_burgers_bound n
  let e := min r (min (1 / KZ) (ε / (KR * (KZ + 2 * KD))))
  have he : 0 < e := lt_min hr (lt_min (by positivity) (by positivity))
  obtain ⟨δS, hδS, hS⟩ := exists_uniform_weak_flux_path_smallness n he
  let ms := upstreamSpeed n 1
  have hms : 0 < ms := (upstreamSpeed_sonic n).1
  refine ⟨min δZ (min δD (min δS (δR / ms))),
    lt_min hδZ (lt_min hδD (lt_min hδS (div_pos hδR hms))), fun Ma hMa hMδ p hp => ?_⟩
  have hMZ : Ma < 1 + δZ := hMδ.trans_le (add_le_add le_rfl (min_le_left _ _))
  have hMD : Ma < 1 + δD := hMδ.trans_le (add_le_add le_rfl ((min_le_right _ _).trans (min_le_left _ _)))
  have hMS : Ma < 1 + δS := hMδ.trans_le (add_le_add le_rfl ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hMR : Ma ≤ 1 + δR / ms := hMδ.le.trans (add_le_add le_rfl ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  let m := upstreamSpeed n Ma
  let a := amplitude (gasDimension n) m
  let W := p.captureFluxPath - sonicFluxPath n m
  have hW : ‖W‖ < e := hS Ma hMa hMS p hp
  have hZb : ‖W.2‖ ≤ KZ * (a ^ 2 + ‖W.1‖ ^ 2) := hZ Ma hMa hMZ p hp
  obtain ⟨W', hd, hu', hx, hDb⟩ := hD Ma hMa hMD p hp
  have hsmall : ‖W‖ * KZ ≤ 1 := by
    have hh := hW.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    exact (lt_div_iff₀ hKZ).mp hh |>.le
  have htot := rough_total_sq_le W hZb hsmall
  have hD' : ‖W'‖ ≤ (2 * KD) * (a ^ 2 + ‖W.1‖ ^ 2) := by
    calc
      _ ≤ KD * (a ^ 2 + ‖W‖ ^ 2) := hDb
      _ ≤ KD * (2 * (a ^ 2 + ‖W.1‖ ^ 2)) := mul_le_mul_of_nonneg_left htot hKD.le
      _ = _ := by ring
  have hRm := (hR m (upstreamSpeed_mem_sonic_interval hMa.le hMR)).2 W W'
    (hW.trans_le (min_le_left _ _)) (hp.captureDeviation_uniformContinuous hMa) hu' hd
  have hz : fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m) (sonicFluxPath n m + W) = 0 := by
    have hw : sonicFluxPath n m + W = p.captureFluxPath := by dsimp [W]; abel
    rw [hw]
    exact p.captureFluxPath_momentOperator_zero hp hMa hκ (by simpa only [hw] using hRm.1)
  have hcoef : KR * ‖W‖ * (KZ + 2 * KD) ≤ ε := by
    have hh := (lt_div_iff₀ (mul_pos hKR (by positivity : 0 < KZ + 2 * KD))).mp
      (hW.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith
  refine ⟨W', hd, hu', hx, (hRm.2 hz).trans ?_⟩
  calc
    KR * (‖W‖ * ‖W.2‖ + ‖W‖ * ‖W'‖) ≤
        KR * (‖W‖ * (KZ * (a ^ 2 + ‖W.1‖ ^ 2)) +
          ‖W‖ * ((2 * KD) * (a ^ 2 + ‖W.1‖ ^ 2))) := by gcongr
    _ = (KR * ‖W‖ * (KZ + 2 * KD)) * (a ^ 2 + ‖W.1‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (by positivity)

end BGK

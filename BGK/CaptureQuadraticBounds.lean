module

public import BGK.CaptureAmplitude

/-! # Quadratic noncenter and derivative capture, with derivative endpoints -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology BoundedContinuousFunction

/-- Norm derivatives of translation orbits preserve finite-endpoint decay:
the difference quotients vanish at both ends and the C0 subspace is closed. -/
theorem pathZeroEnds_of_translation_orbit_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f f' : ℝ →ᵇ E) {a b : E}
    (hl : Tendsto f atBot (𝓝 a)) (hr : Tendsto f atTop (𝓝 b))
    (hd : HasDerivAt (fun s => pathTranslateL E s f) f' 0) : PathZeroEnds f' := by
  apply isClosed_pathZeroEnds.mem_of_tendsto hd.tendsto_slope
  filter_upwards [] with s
  rw [slope_def_module, sub_zero, pathTranslateL_zero]
  apply PathZeroEnds.smul
  constructor
  · simpa only [Function.comp_def, id_eq, sub_self, FunLike.coe_sub, Pi.sub_def, pathTranslateL_apply] using
      (hl.comp (tendsto_atBot_add_const_right atBot s tendsto_id)).sub hl
  · simpa only [Function.comp_def, id_eq, sub_self, FunLike.coe_sub, Pi.sub_def, pathTranslateL_apply] using
      (hr.comp (tendsto_atTop_add_const_right atTop s tendsto_id)).sub hr

/-- Both the noncenter correction and the full spatial slope are O(a²),
uniformly for every original admissible weak shock. The center derivative
vanishes at both infinities, as needed for the unchanged C0^1 phase space. -/
theorem exists_uniform_weak_quadratic_capture (n : ℕ) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
      ∀ Ma : ℝ, 1 < Ma → Ma < 1 + δ → ∀ p : CompactMaxwellianPath n,
        p.IsShockMomentPath Ma →
        let a := amplitude (gasDimension n) (upstreamSpeed n Ma)
        let W := p.captureFluxPath - sonicFluxPath n (upstreamSpeed n Ma)
        ‖W.1‖ ≤ 2 * a ∧ ‖W.2‖ ≤ K * a ^ 2 ∧
        ∃ W' : FluxPath,
          HasDerivAt (fun s => fluxTranslateL s W) W' 0 ∧ FluxUniformContinuous W' ∧
          (∀ x, HasDerivAt (fun y => fluxEvaluationL y W) (fluxEvaluationL x W') x) ∧
          PathZeroEnds W'.1 ∧ ‖W'‖ ≤ K * a ^ 2 := by
  obtain ⟨δA, hδA, hA⟩ := exists_uniform_weak_amplitude_bound n
  obtain ⟨δZ, KZ, hδZ, hKZ, hZ⟩ := exists_uniform_weak_rough_slave_bound n
  obtain ⟨δD, KD, hδD, hKD, hD⟩ := exists_uniform_weak_rough_derivative_bound n
  let H := 2 + 5 * KZ
  have hH : 0 < H := by dsimp [H]; positivity
  let K := 5 * KZ + KD * (1 + H ^ 2) + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hZK : 5 * KZ ≤ K := by
    have hh : 0 ≤ KD * (1 + H ^ 2) := by positivity
    dsimp [K]
    linarith
  have hDK : KD * (1 + H ^ 2) ≤ K := by dsimp [K]; linarith
  refine ⟨min δA (min δZ δD), K, lt_min hδA (lt_min hδZ hδD), hK, fun Ma hMa hMδ p hp => ?_⟩
  let m := upstreamSpeed n Ma
  let a := amplitude (gasDimension n) m
  let W := p.captureFluxPath - sonicFluxPath n m
  have hm := upstream_supersonic n hMa
  have ha : 0 < a := amplitude_pos (gasDimension_ge_one n) hm.1 hm.2
  have ha1 : a ≤ 1 := by
    have hy := downstream_volume_pos (gasDimension_ge_one n) hm.1
    dsimp [a, amplitude, m]
    linarith
  have hc : ‖W.1‖ ≤ 2 * a := hA Ma hMa (hMδ.trans_le (add_le_add le_rfl (min_le_left _ _))) p hp
  have hzb := hZ Ma hMa (hMδ.trans_le (add_le_add le_rfl ((min_le_right _ _).trans (min_le_left _ _)))) p hp
  obtain ⟨W', hd, hu, hx, hdb⟩ := hD Ma hMa
    (hMδ.trans_le (add_le_add le_rfl ((min_le_right _ _).trans (min_le_right _ _)))) p hp
  have hz : ‖W.2‖ ≤ (5 * KZ) * a ^ 2 := by
    calc
      _ ≤ KZ * (a ^ 2 + ‖W.1‖ ^ 2) := hzb
      _ ≤ KZ * (a ^ 2 + (2 * a) ^ 2) := by gcongr
      _ = _ := by ring
  have hw : ‖W‖ ≤ H * a := by
    apply max_le
    · apply hc.trans
      dsimp [H]
      nlinarith [mul_pos hKZ ha]
    · apply hz.trans
      have hsq : a ^ 2 ≤ a := by nlinarith
      calc
        _ ≤ (5 * KZ) * a := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ ≤ H * a := by dsimp [H]; nlinarith
  have hdB : ‖W'‖ ≤ K * a ^ 2 := by
    calc
      _ ≤ KD * (a ^ 2 + ‖W‖ ^ 2) := hdb
      _ ≤ KD * (a ^ 2 + (H * a) ^ 2) := by gcongr
      _ = (KD * (1 + H ^ 2)) * a ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hDK (sq_nonneg a)
  obtain ⟨hl, hr⟩ := hp.captureCenter_limits hMa
  exact ⟨hc, hz.trans (mul_le_mul_of_nonneg_right hZK (sq_nonneg a)), W', hd, hu, hx,
    pathZeroEnds_of_translation_orbit_derivative W.1 W'.1 hl hr hd.fst, hdB⟩

end BGK

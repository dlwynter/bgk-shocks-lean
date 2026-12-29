module

public import BGK.BurgersCaptureComparison

/-! # Normalized captured centers and the exact phase correction space -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology BoundedContinuousFunction ZeroAtInfty

def normalizedCaptureCenter (a : ℝ) (α : ScalarPath) : ScalarPath :=
  a⁻¹ • pathScaleL ℝ a⁻¹ α

theorem normalizedCaptureCenter_scale {a : ℝ} (ha : a ≠ 0) (α : ScalarPath) :
    pathScaleL ℝ a (normalizedCaptureCenter a α) = a⁻¹ • α := by
  rw [normalizedCaptureCenter, map_smul, pathScaleL_mul, mul_inv_cancel₀ ha, pathScaleL_one]

theorem normalizedCaptureCenter_reconstruct {a : ℝ} (ha : a ≠ 0) (α : ScalarPath) :
    a • pathScaleL ℝ a (normalizedCaptureCenter a α) = α := by
  rw [normalizedCaptureCenter_scale ha, smul_smul, mul_inv_cancel₀ ha, one_smul]

theorem normalizedCaptureCenter_phase {a : ℝ} {α : ScalarPath} (hα : α 0 = 0) :
    normalizedCaptureCenter a α 0 = 0 := by
  simp only [normalizedCaptureCenter, smul_apply, pathScaleL_apply, mul_zero, hα, smul_zero]

theorem exists_uniform_weak_normalized_center (n : ℕ) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
      ∀ Ma : ℝ, 1 < Ma → Ma < 1 + δ → ∀ p : CompactMaxwellianPath n,
        p.IsShockMomentPath Ma →
        let a := amplitude (gasDimension n) (upstreamSpeed n Ma)
        let w := normalizedCaptureCenter a (p.captureFluxPath - sonicFluxPath n (upstreamSpeed n Ma)).1
        ‖w‖ ≤ 2 ∧ Tendsto w atBot (𝓝 1) ∧ Tendsto w atTop (𝓝 (-1)) ∧
        ∃ w' : ScalarPath, ‖w'‖ ≤ K ∧ (∀ x, HasDerivAt w (w' x) x) ∧ PathZeroEnds w' := by
  obtain ⟨δ, K, hδ, hK, hs⟩ := exists_uniform_weak_quadratic_capture n
  refine ⟨δ, K, hδ, hK, fun Ma hMa hMδ p hp => ?_⟩
  let m := upstreamSpeed n Ma
  let a := amplitude (gasDimension n) m
  let W := p.captureFluxPath - sonicFluxPath n m
  let w := normalizedCaptureCenter a W.1
  have hm := upstream_supersonic n hMa
  have ha : 0 < a := amplitude_pos (gasDimension_ge_one n) hm.1 hm.2
  obtain ⟨hα, _, W', hd, _, hx, hz, hD⟩ := hs Ma hMa hMδ p hp
  let w' : ScalarPath := (a⁻¹) ^ 2 • pathScaleL ℝ a⁻¹ W'.1
  have hw : ‖w‖ ≤ 2 := by
    change ‖a⁻¹ • pathScaleL ℝ a⁻¹ W.1‖ ≤ 2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), norm_pathScaleL ℝ (inv_ne_zero ha.ne')]
    calc
      _ ≤ a⁻¹ * (2 * a) := mul_le_mul_of_nonneg_left hα (inv_nonneg.mpr ha.le)
      _ = _ := by field_simp
  have hw' : ‖w'‖ ≤ K := by
    change ‖(a⁻¹) ^ 2 • pathScaleL ℝ a⁻¹ W'.1‖ ≤ K
    rw [inv_pow]
    exact norm_inv_sq_smul_le hK.le
      ((norm_pathScaleL_le ℝ _ _).trans ((norm_fst_le W').trans hD))
  obtain ⟨hl, hr⟩ := hp.captureCenter_limits hMa
  change Tendsto W.1 atBot (𝓝 a) at hl
  change Tendsto W.1 atTop (𝓝 (-a)) at hr
  refine ⟨hw, ?_, ?_, w', hw', ?_, (hz.pathScale (inv_pos.mpr ha)).smul _⟩
  · have hh := (pathScaleL_tendsto_atBot (inv_pos.mpr ha) hl).const_smul a⁻¹
    change Tendsto w atBot (𝓝 1)
    simpa only [w, normalizedCaptureCenter, FunLike.coe_smul, Pi.smul_def, smul_eq_mul, inv_mul_cancel₀ ha.ne'] using hh
  · have hh := (pathScaleL_tendsto_atTop (inv_pos.mpr ha) hr).const_smul a⁻¹
    change Tendsto w atTop (𝓝 (-1))
    simpa only [w, normalizedCaptureCenter, FunLike.coe_smul, Pi.smul_def, smul_eq_mul, mul_neg, inv_mul_cancel₀ ha.ne'] using hh
  · exact hasDerivAt_amplitude_pathScale ℝ (a := a⁻¹) (fun x => (hx x).fst)

/-- A captured scalar path determines an actual member of the unchanged
phase-zero C0^1 space, with a radius compatible with local uniqueness. -/
theorem exists_phaseC1_of_captured_path {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hsmall : ε ≤ c / 8) (w w' : ScalarPath)
    (hd : ∀ x, HasDerivAt w (w' x) x) (hphase : w 0 = 0) (hw : ‖w‖ ≤ 2)
    (hl : Tendsto w atBot (𝓝 1)) (hr : Tendsto w atTop (𝓝 (-1))) (hz : PathZeroEnds w')
    (herr : ‖w' + c • (BoundedContinuousFunction.const ℝ 1 - w * w)‖ ≤ ε) :
    ∃ v : PhaseC1, burgersPathJet c v = (w, w') ∧ ‖v‖ ≤ 4 * burgersInverseBound c * ε := by
  have hv0 : PathZeroEnds (w - burgersPath c) := by
    constructor
    · simpa only [FunLike.coe_sub, Pi.sub_def, burgersPath_apply, sub_self] using hl.sub (burgersProfile_tendsto_atBot hc)
    · simpa only [FunLike.coe_sub, Pi.sub_def, burgersPath_apply, sub_self] using hr.sub (burgersProfile_tendsto_atTop hc)
  have hv1 : PathZeroEnds (w' - burgersSlopePath c) := hz.sub (burgersSlopePath_zero_ends hc)
  let v0 : DecayingFunction := ⟨(w - burgersPath c).toContinuousMap, pathZeroEnds_iff_cocompact.mp hv0⟩
  let v1 : DecayingFunction := ⟨(w' - burgersSlopePath c).toContinuousMap, pathZeroEnds_iff_cocompact.mp hv1⟩
  have hvd (x : ℝ) : HasDerivAt v0 (v1 x) x := (hd x).sub (burgersPath_hasDerivAt c x)
  have hvp : v0 0 = 0 := by
    change w 0 - burgersPath c 0 = 0
    rw [hphase, burgersPath_apply, burgersProfile_zero, sub_self]
  let v : PhaseC1 := ⟨(v0, v1), hvd, hvp⟩
  have h0 : v0.toBCF = w - burgersPath c := by ext x; rfl
  have h1 : v1.toBCF = w' - burgersSlopePath c := by ext x; rfl
  have hjet : burgersPathJet c v = (w, w') := by
    change (burgersPath c + v0.toBCF, burgersSlopePath c + v1.toBCF) = (w, w')
    rw [h0, h1, add_sub_cancel, add_sub_cancel]
  obtain ⟨hval, hslope⟩ := burgers_capture_C1 hc hε hsmall w w' hd hphase hw herr
  refine ⟨v, hjet, ?_⟩
  change max ‖v0‖ ‖v1‖ ≤ _
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f := v0), ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f := v1), h0, h1]
  apply max_le
  · apply hval.trans
    have hp : 0 < (1 / c) * ε := mul_pos (one_div_pos.mpr hc) hε
    calc
      2 * ε / c = 2 * (1 / c) * ε := by ring
      _ ≤ _ := by unfold burgersInverseBound; nlinarith
  · apply hslope.trans
    have hp : 0 < (1 / c) * ε := mul_pos (one_div_pos.mpr hc) hε
    unfold burgersInverseBound
    nlinarith

end BGK

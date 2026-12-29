module

public import BGK.NormalizedCapture

/-! # Exact phase selection and capture in the BGK correction space -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology BoundedContinuousFunction

namespace CompactMaxwellianPath
variable {n : ℕ} {p q : CompactMaxwellianPath n} {Ma : ℝ}

theorem captureFluxPath_translated (p : CompactMaxwellianPath n) {r : ℝ}
    (hr : 0 < r) (hf : ∀ x, r ≤ p.rho x) (s : ℝ) :
    (p.translated s).captureFluxPath = fluxTranslateL s p.captureFluxPath := by
  apply fluxPath_eq_of_evaluation
  intro x
  rw [(p.translated s).captureFluxPath_apply hr (fun y => hf (y + s)),
    fluxEvaluationL_translate, p.captureFluxPath_apply hr hf]
  rfl

theorem IsShockMomentPath.exists_capture_phase (hp : p.IsShockMomentPath Ma) (hMa : 1 < Ma) :
    ∃ s : ℝ, ((p.translated s).captureFluxPath - sonicFluxPath n (upstreamSpeed n Ma)).1 0 = 0 := by
  let α := (p.captureFluxPath - sonicFluxPath n (upstreamSpeed n Ma)).1
  let a := amplitude (gasDimension n) (upstreamSpeed n Ma)
  have hm := upstream_supersonic n hMa
  have ha : 0 < a := amplitude_pos (gasDimension_ge_one n) hm.1 hm.2
  obtain ⟨hl, hr⟩ := hp.captureCenter_limits hMa
  have hex : ∃ s, α s = 0 := by
    apply intermediate_value_univ₂_eventually₂ (l₁ := atTop) (l₂ := atBot) α.continuous continuous_const
    · exact (hr.eventually (gt_mem_nhds (show -a < 0 by linarith))).mono (fun _ h => h.le)
    · exact (hl.eventually (lt_mem_nhds ha)).mono (fun _ h => h.le)
  obtain ⟨s, hs⟩ := hex
  obtain ⟨r, hrho, hf⟩ := hp.density_floor hMa
  refine ⟨s, ?_⟩
  have ht : (p.translated s).captureFluxPath - sonicFluxPath n (upstreamSpeed n Ma) =
      fluxTranslateL s (p.captureFluxPath - sonicFluxPath n (upstreamSpeed n Ma)) := by
    rw [p.captureFluxPath_translated hrho hf, map_sub, fluxTranslateL_sonicFluxPath]
  rw [ht]
  simpa only [fluxTranslateL_apply, pathTranslateL_apply, zero_add] using hs

theorem IsShockMomentPath.physicalState_eq_of_capture_eq
    (hp : p.IsShockMomentPath Ma) (hq : q.IsShockMomentPath Ma) (hMa : 1 < Ma)
    (he : p.captureFluxPath = q.captureFluxPath) (x : ℝ) : p.physicalState x = q.physicalState x := by
  obtain ⟨r, hr, hf⟩ := hp.density_floor hMa
  obtain ⟨s, hs, hg⟩ := hq.density_floor hMa
  rw [← p.captureFluxPath_physical hr hf (hp.mean_eq_normal hMa), he,
    q.captureFluxPath_physical hs hg (hq.mean_eq_normal hMa)]

theorem IsShockMomentPath.translateEq_of_translated_capture_eq
    (hp : p.IsShockMomentPath Ma) (hq : q.IsShockMomentPath Ma) (hMa : 1 < Ma)
    (s t : ℝ) (he : (p.translated s).captureFluxPath = (q.translated t).captureFluxPath) :
    p.TranslateEq q (t - s) := by
  intro x
  have hh := (hp.translated s).physicalState_eq_of_capture_eq (hq.translated t) hMa he (x - s)
  change p.physicalState (x - s + s) = q.physicalState (x - s + t) at hh
  rw [sub_add_cancel, show x - s + t = x + (t - s) by ring] at hh
  exact ⟨congrArg Prod.fst hh, congrArg (fun b : NaturalState n => b.2.1) hh,
    congrArg (fun b : NaturalState n => b.2.2) hh⟩

end CompactMaxwellianPath

namespace BGKSlaveMapData
variable {n : ℕ} {κ m M R : ℝ} {hκ : 0 < κ} {hm : 0 < m}

theorem reconstructedFluxPath_normalized_capture (D : BGKSlaveMapData n κ hκ m hm M R)
    (P : FluxPath) (ha : amplitude (gasDimension n) m ≠ 0)
    (hs : (P - sonicFluxPath n m).2 = D.toFun
      ((amplitude (gasDimension n) m)⁻¹ • (P - sonicFluxPath n m).1)) :
    D.reconstructedFluxPath
      (normalizedCaptureCenter (amplitude (gasDimension n) m) (P - sonicFluxPath n m).1) = P := by
  unfold reconstructedFluxPath
  rw [normalizedCaptureCenter_reconstruct ha, normalizedCaptureCenter_scale ha, ← hs]
  change sonicFluxPath n m + (P - sonicFluxPath n m) = P
  abel

theorem phaseCorrection_of_captured_zero {Ma A : ℝ}
    (hmMa : m = upstreamSpeed n Ma) (D : BGKSlaveMapData n κ hκ m hm M R)
    (p : CompactMaxwellianPath n) (hp : p.IsShockMomentPath Ma) (hMa : 1 < Ma)
    (hM : 2 < M) (hA : 0 < A) (w w' : ScalarPath)
    (hw : ‖w‖ ≤ 2) (hphase : w 0 = 0)
    (hl : Tendsto w atBot (𝓝 1)) (hr : Tendsto w atTop (𝓝 (-1)))
    (hd : ∀ x, HasDerivAt w (w' x) x) (hz : PathZeroEnds w')
    (hrec : D.reconstructedFluxPath w = p.captureFluxPath)
    (hsmall : A * amplitude (gasDimension n) m ≤ weakBurgersSpeed (gasDimension n) m / 8)
    (hR : ‖D.scalarRemainder (w, w')‖ ≤ A * amplitude (gasDimension n) m) :
    ∃ v : PhaseC1,
      ‖v‖ ≤ 2 * burgersInverseBound (weakBurgersSpeed (gasDimension n) m) * (2 * A) * amplitude (gasDimension n) m ∧
      fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)
        (D.reconstructedFluxPath (burgersPathJet (weakBurgersSpeed (gasDimension n) m) v).1) = 0 ∧
      D.reconstructedFluxPath (burgersPathJet (weakBurgersSpeed (gasDimension n) m) v).1 = p.captureFluxPath := by
  have ha : 0 < amplitude (gasDimension n) m := by
    rw [hmMa]
    exact amplitude_pos (gasDimension_ge_one n) (upstream_supersonic n hMa).1 (upstream_supersonic n hMa).2
  have hc : 0 < weakBurgersSpeed (gasDimension n) m := weakBurgersSpeed_pos (gasDimension_ge_one n) hm
  have hwm : ‖w‖ < M := hw.trans_lt hM
  have hzero : fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m) (D.reconstructedFluxPath w) = 0 := by
    have hdom := D.reconstructedFluxPath_physical hwm.le
    rw [hrec] at hdom ⊢
    rw [hmMa]
    exact p.captureFluxPath_momentOperator_zero hp hMa hκ hdom
  have he : ∀ x, w' x + weakBurgersSpeed (gasDimension n) m * (1 - w x ^ 2) +
      D.scalarRemainder (w, w') x = 0 :=
    (D.full_equation_iff_scalarRemainder ha.ne' hwm w' hd hz.uniformContinuous).mp hzero
  have herr : ‖w' + weakBurgersSpeed (gasDimension n) m •
      (BoundedContinuousFunction.const ℝ 1 - w * w)‖ ≤ A * amplitude (gasDimension n) m := by
    have hh : w' + weakBurgersSpeed (gasDimension n) m •
        (BoundedContinuousFunction.const ℝ 1 - w * w) = -D.scalarRemainder (w, w') := by
      ext x
      have hx := he x
      change w' x + weakBurgersSpeed (gasDimension n) m * (1 - w x * w x) = -D.scalarRemainder (w, w') x
      nlinarith
    rw [hh, norm_neg]
    exact hR
  obtain ⟨v, hv, hnorm⟩ := exists_phaseC1_of_captured_path hc (mul_pos hA ha) hsmall w w'
    hd hphase hw hl hr hz herr
  refine ⟨v, ?_, ?_, ?_⟩
  · exact hnorm.trans_eq (by ring)
  · rw [congrArg Prod.fst hv]
    exact hzero
  · rw [congrArg Prod.fst hv]
    exact hrec

end BGKSlaveMapData
end BGK

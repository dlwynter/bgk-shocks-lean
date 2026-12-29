module

public import BGK.CapturePhaseCorrection
public import BGK.WeakShockExistence
public import BGK.SonicLocalUniqueness

/-! # The unchanged full weak BGK-shock existence and exhaustive uniqueness

Every admissible profile enters the actual phase correction ball by the
proved physical compactness, amplitude and derivative estimates, slave
identification and scalar comparison. No capture hypothesis is assumed.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology BoundedContinuousFunction

attribute [local irreducible] sonicSlaveSolverL fluxSonicPhysicalInverseL
  sonicFullSolverL sonicCenterSolverL sonicSlowCenterSolverL

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- Exhaustive uniqueness of phase-fixed moment paths on one actual weak
Mach interval, in every velocity dimension. -/
theorem exists_uniform_weak_phase_uniqueness (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Ma : ℝ, 1 < Ma → Ma < 1 + δ →
      ∀ p q : CompactMaxwellianPath n, p.IsShockMomentPath Ma → q.IsShockMomentPath Ma →
        (p.captureFluxPath - sonicFluxPath n (upstreamSpeed n Ma)).1 0 = 0 →
        (q.captureFluxPath - sonicFluxPath n (upstreamSpeed n Ma)).1 0 = 0 →
        p.captureFluxPath = q.captureFluxPath := by
  obtain ⟨δN, K, hδN, hK, hNorm⟩ := exists_uniform_weak_normalized_center n
  let m₀ : SonicParameter := ⟨upstreamSpeed n 1, (upstreamSpeed_sonic n).1⟩
  let c := fun s : SonicParameter => weakBurgersSpeed (gasDimension n) s.val
  have hc (s : SonicParameter) : 0 < c s := weakBurgersSpeed_pos (gasDimension_ge_one n) s.property
  have hcc : Continuous c := (continuous_weakBurgersSpeed (gasDimension_ge_one n)).comp continuous_subtype_val
  let C := c m₀ + 1
  have hC : 0 < C := by dsimp only [C]; linarith [hc m₀]
  let M := K + 2 * C + 4
  have hM : 0 < M := by dsimp [M]; positivity
  have hM2 : 2 < M := by dsimp [M]; linarith
  have hKM : K ≤ M := by dsimp [M]; linarith
  obtain ⟨κ, hκ, δ₀, R, K₁, K₂, A, hδ₀, hR, _, _, hA, hred⟩ := exists_uniform_BGK_scalarRemainder n hM
  obtain ⟨_, D₀, _⟩ := hred m₀.val ⟨le_rfl, by dsimp only [m₀]; linarith⟩
  obtain ⟨δS, hδS, hSlave⟩ := exists_uniform_weak_slave_capture n hκ D₀.base_mem hM2.le hR
  have hB : Continuous (fun s : SonicParameter => burgersInverseBound (c s)) := by
    unfold burgersInverseBound
    exact (continuous_const.div hcc (fun s => (hc s).ne')).add continuous_const
  have hth : Continuous (fun s : SonicParameter => burgersAmplitudeThreshold (c s) (2 * A)) := by
    unfold burgersAmplitudeThreshold
    apply continuous_const.div
    · fun_prop
    · intro s
      have hk := burgersInverseBound_pos (hc s)
      have hc' := hc s
      positivity
  have ha₀ : amplitude (gasDimension n) m₀.val = 0 :=
    amplitude_at_sonic (gasDimension_ge_one n) m₀.property (upstreamSpeed_sonic n).2
  have hsmall : ∀ᶠ s : SonicParameter in 𝓝 m₀,
      amplitude (gasDimension n) s.val < burgersAmplitudeThreshold (c s) (2 * A) :=
    (continuous_sonicAmplitude n).continuousAt.eventually_lt hth.continuousAt
      (by rw [ha₀]; exact burgersAmplitudeThreshold_pos (hc m₀) (by positivity))
  have hcap : ∀ᶠ s : SonicParameter in 𝓝 m₀,
      A * amplitude (gasDimension n) s.val < c s / 8 :=
    ((continuous_sonicAmplitude n).const_mul A).continuousAt.eventually_lt
      (hcc.div_const 8).continuousAt (by rw [ha₀, mul_zero]; exact div_pos (hc m₀) (by norm_num))
  have hrad : Tendsto (fun s : SonicParameter =>
      2 * burgersInverseBound (c s) * (2 * A) * amplitude (gasDimension n) s.val) (𝓝 m₀) (𝓝 0) := by
    have ht := (((hB.const_mul (2 : ℝ)).mul_const (2 * A)).mul (continuous_sonicAmplitude n)).continuousAt.tendsto (x := m₀)
    simpa only [Pi.mul_apply, Pi.mul_def, ha₀, mul_zero] using ht
  have hceil : ∀ᶠ s : SonicParameter in 𝓝 m₀, c s < C :=
    hcc.continuousAt.eventually (gt_mem_nhds (by dsimp [C]; linarith))
  obtain ⟨δI, hδI, hI⟩ := sonic_eventually_closed_interval m₀ _
    (hceil.and (hsmall.and (hcap.and (hrad.eventually (gt_mem_nhds zero_lt_one)))))
  refine ⟨min δN (min δS (min δ₀ δI / m₀.val)),
    lt_min hδN (lt_min hδS (div_pos (lt_min hδ₀ hδI) m₀.property)), fun Ma hMa hMδ p q hp hq hpp hqp => ?_⟩
  let m := upstreamSpeed n Ma
  let a := amplitude (gasDimension n) m
  have hMN : Ma < 1 + δN := hMδ.trans_le (add_le_add le_rfl (min_le_left _ _))
  have hMS : Ma < 1 + δS := hMδ.trans_le (add_le_add le_rfl ((min_le_right _ _).trans (min_le_left _ _)))
  have hmi := upstreamSpeed_mem_sonic_interval hMa.le
    (hMδ.le.trans (add_le_add le_rfl ((min_le_right _ _).trans (min_le_right _ _))))
  have hm₀ : m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ₀) :=
    ⟨hmi.1, hmi.2.trans (add_le_add le_rfl (min_le_left _ _))⟩
  have hmI : m ∈ Icc m₀.val (m₀.val + δI) :=
    ⟨hmi.1, hmi.2.trans (add_le_add le_rfl (min_le_right _ _))⟩
  obtain ⟨hm, D, _, _, hends, hDends, hrem⟩ := hred m hm₀
  obtain ⟨_, hcm, hsmallm, hcapm, hrm⟩ := hI m hmI
  have ha : 0 < a := amplitude_pos (gasDimension_ge_one n) hm (upstream_supersonic n hMa).2
  have hcm' : weakBurgersSpeed (gasDimension n) m < C := hcm
  have hrm' : 2 * burgersInverseBound (weakBurgersSpeed (gasDimension n) m) * (2 * A) * a < 1 := hrm
  have hvalue : 1 + 2 * burgersInverseBound (weakBurgersSpeed (gasDimension n) m) * (2 * A) * a < M := by
    dsimp only [M]
    linarith
  have hslope : 2 * |weakBurgersSpeed (gasDimension n) m| +
      2 * burgersInverseBound (weakBurgersSpeed (gasDimension n) m) * (2 * A) * a ≤ M := by
    rw [abs_of_pos (weakBurgersSpeed_pos (gasDimension_ge_one n) hm)]
    dsimp only [M]
    linarith
  obtain ⟨v, hv, huniq⟩ := D.existsUnique_burgersCorrection_of_scalar_bounds ha hA hsmallm.le
    hvalue hslope hends hDends (hrem ha)
  have hcapture (P : CompactMaxwellianPath n) (hP : P.IsShockMomentPath Ma)
      (hphase : (P.captureFluxPath - sonicFluxPath n m).1 0 = 0) :
      ∃ u : PhaseC1,
        ‖u‖ ≤ 2 * burgersInverseBound (weakBurgersSpeed (gasDimension n) m) * (2 * A) * a ∧
        fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)
          (D.reconstructedFluxPath (burgersPathJet (weakBurgersSpeed (gasDimension n) m) u).1) = 0 ∧
        D.reconstructedFluxPath (burgersPathJet (weakBurgersSpeed (gasDimension n) m) u).1 = P.captureFluxPath := by
    obtain ⟨hw, hl, hr, w', hw', hd, hz⟩ := hNorm Ma hMa hMN P hP
    let w := normalizedCaptureCenter a (P.captureFluxPath - sonicFluxPath n m).1
    have hslave := hSlave Ma hMa hMS P hP hm D
    have hrec : D.reconstructedFluxPath w = P.captureFluxPath :=
      D.reconstructedFluxPath_normalized_capture P.captureFluxPath ha.ne' hslave
    have hRsize := (hrem ha w w' (hw.trans_lt hM2) (hw'.trans hKM) hd hz.uniformContinuous).1
    exact D.phaseCorrection_of_captured_zero rfl P hP hMa hM2 hA w w' hw
      (normalizedCaptureCenter_phase hphase) hl hr hd hz hrec hcapm.le hRsize
  obtain ⟨vp, hvp, hzp, hprec⟩ := hcapture p hp hpp
  obtain ⟨vq, hvq, hzq, hqrec⟩ := hcapture q hq hqp
  have heqp : vp = v := huniq vp ⟨hvp, hzp⟩
  have heqq : vq = v := huniq vq ⟨hvq, hzq⟩
  rw [← hprec, ← hqrec, heqp, heqq]

/-- All moment shocks, including those not produced by the contraction,
are translates of one another for sufficiently weak Mach number. -/
theorem exists_uniform_weak_moment_uniqueness (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Ma : ℝ, 1 < Ma → Ma < 1 + δ →
      ∀ p q : CompactMaxwellianPath n, p.IsShockMomentPath Ma → q.IsShockMomentPath Ma →
        ∃ s : ℝ, p.TranslateEq q s := by
  obtain ⟨δ, hδ, hs⟩ := exists_uniform_weak_phase_uniqueness n
  refine ⟨δ, hδ, fun Ma hMa hMδ p q hp hq => ?_⟩
  obtain ⟨s, hsp⟩ := hp.exists_capture_phase hMa
  obtain ⟨t, htq⟩ := hq.exists_capture_phase hMa
  have he := hs Ma hMa hMδ (p.translated s) (q.translated t) (hp.translated s) (hq.translated t) hsp htq
  exact ⟨t - s, hp.translateEq_of_translated_capture_eq hq hMa s t he⟩

/-- The original full small-BGK-shock existence and exhaustive uniqueness
target, with no additional hypotheses and no new axioms. -/
theorem weakShockExistenceUniqueness : WeakShockExistenceUniqueness := by
  intro n
  obtain ⟨δE, hδE, hE⟩ := weakShockExistence n
  obtain ⟨δU, hδU, hU⟩ := exists_uniform_weak_moment_uniqueness n
  refine ⟨min δE δU, lt_min hδE hδU, fun Ma hMa hMδ => ?_⟩
  obtain ⟨f, hf⟩ := hE Ma hMa (hMδ.trans_le (add_le_add le_rfl (min_le_left _ _)))
  obtain ⟨p, hp, _⟩ := hf.exists_shockMomentPath hMa
  apply (exists_unique_admissible_iff_shockMomentPath hMa).mpr
  exact ⟨p, hp, fun q hq => hU Ma hMa
    (hMδ.trans_le (add_le_add le_rfl (min_le_right _ _))) q p hq hp⟩

end BGK

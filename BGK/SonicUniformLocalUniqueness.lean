module

public import BGK.SonicLocalUniqueness

/-! # An actual uniform interval of locally unique BGK shocks -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology BoundedContinuousFunction

/-- All inverse, slave, remainder, endpoint and smallness hypotheses are
proved. The uniqueness domain is explicitly the phase-fixed Burgers ball;
no claim of exhaustive kinetic capture is made here. -/
theorem exists_uniform_BGK_local_uniqueness (n : ℕ) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ, ∃ δ M R A : ℝ,
      0 < δ ∧ 0 < M ∧ 0 < R ∧ 0 < A ∧
      ∀ m ∈ Ioc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ), ∃ hm : 0 < m,
        ∃ D : BGKSlaveMapData n κ hκ m hm M R,
          ∃! v : PhaseC1,
            ‖v‖ ≤ 2 * burgersInverseBound (weakBurgersSpeed (gasDimension n) m) * (2 * A) * amplitude (gasDimension n) m ∧
            fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)
              (D.reconstructedFluxPath (burgersPathJet (weakBurgersSpeed (gasDimension n) m) v).1) = 0 := by
  let m₀ : SonicParameter := ⟨upstreamSpeed n 1, (upstreamSpeed_sonic n).1⟩
  let c := fun s : SonicParameter => weakBurgersSpeed (gasDimension n) s.val
  have hc (s : SonicParameter) : 0 < c s := weakBurgersSpeed_pos (gasDimension_ge_one n) s.property
  have hcc : Continuous c := (continuous_weakBurgersSpeed (gasDimension_ge_one n)).comp continuous_subtype_val
  let C := c m₀ + 1
  have hC : 0 < C := by dsimp only [C]; linarith [hc m₀]
  let M := 2 * C + 3
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨κ, hκ, δ₀, R, K₁, K₂, A, hδ₀, hR, _, _, hA, hred⟩ := exists_uniform_BGK_scalarRemainder n hM
  have hK : Continuous (fun s : SonicParameter => burgersInverseBound (c s)) := by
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
  have hrad : Tendsto (fun s : SonicParameter =>
      2 * burgersInverseBound (c s) * (2 * A) * amplitude (gasDimension n) s.val) (𝓝 m₀) (𝓝 0) := by
    have ht := (((hK.const_mul (2 : ℝ)).mul_const (2 * A)).mul (continuous_sonicAmplitude n)).continuousAt.tendsto (x := m₀)
    simpa only [Pi.mul_apply, Pi.mul_def, ha₀, mul_zero] using ht
  have hceil : ∀ᶠ s : SonicParameter in 𝓝 m₀, c s < C :=
    hcc.continuousAt.eventually (gt_mem_nhds (by dsimp [C]; linarith))
  obtain ⟨δ₁, hδ₁, hI⟩ := sonic_eventually_closed_interval m₀ _
    (hceil.and (hsmall.and (hrad.eventually (gt_mem_nhds zero_lt_one))))
  refine ⟨κ, hκ, min δ₀ δ₁, M, R, A, lt_min hδ₀ hδ₁, hM, hR, hA, fun m hm => ?_⟩
  have hm₀ : m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ₀) :=
    ⟨hm.1.le, hm.2.trans (add_le_add le_rfl (min_le_left _ _))⟩
  have hm₁ : m ∈ Icc m₀.val (m₀.val + δ₁) :=
    ⟨hm.1.le, hm.2.trans (add_le_add le_rfl (min_le_right _ _))⟩
  obtain ⟨hm', D, _, _, hends, hDends, hR⟩ := hred m hm₀
  obtain ⟨hm'', hcm, hsmallm, hrm⟩ := hI m hm₁
  have ham := sonicAmplitude_pos_of_gt n hm.1
  have hcm' : weakBurgersSpeed (gasDimension n) m < C := hcm
  have hrm' : 2 * burgersInverseBound (weakBurgersSpeed (gasDimension n) m) * (2 * A) *
      amplitude (gasDimension n) m < 1 := hrm
  refine ⟨hm', D, ?_⟩
  apply D.existsUnique_burgersCorrection_of_scalar_bounds ham hA hsmallm.le
  · dsimp only [M]
    linarith
  · rw [abs_of_pos (weakBurgersSpeed_pos (gasDimension_ge_one n) hm')]
    dsimp only [M]
    linarith
  · exact hends
  · exact hDends
  · exact hR ham

end BGK

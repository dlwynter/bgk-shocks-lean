module

public import BGK.SonicBurgersConstruction

/-! # Existence of actual small BGK flux shocks, with every analytic input proved -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology BoundedContinuousFunction

theorem sonicAmplitude_pos_of_gt (n : ℕ) {m : ℝ} (hm : upstreamSpeed n 1 < m) :
    0 < amplitude (gasDimension n) m := by
  have hs := upstreamSpeed_sonic n
  have hd : 0 < gasDimension n := lt_of_lt_of_le (by norm_num) (gasDimension_ge_one n)
  have hsq : upstreamSpeed n 1 ^ 2 < m ^ 2 := by nlinarith
  apply amplitude_pos (gasDimension_ge_one n) (hs.1.trans hm)
  have hh := mul_lt_mul_of_pos_left hsq hd
  rwa [hs.2] at hh

/-- For every velocity dimension, the actual full BGK moment equation has
a physical Gaussian-chart shock zero for every mass in a nontrivial
right-hand sonic interval. No inverse or remainder estimate is assumed. -/
theorem exists_uniform_BGK_flux_shock (n : ℕ) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ, ∃ δ : ℝ, 0 < δ ∧
      ∀ m ∈ Ioc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ), Nonempty (FluxShockData n κ hκ m) := by
  let m₀ : SonicParameter := ⟨upstreamSpeed n 1, (upstreamSpeed_sonic n).1⟩
  let c := fun s : SonicParameter => weakBurgersSpeed (gasDimension n) s.val
  have hc (s : SonicParameter) : 0 < c s := weakBurgersSpeed_pos (gasDimension_ge_one n) s.property
  have hcc : Continuous c := (continuous_weakBurgersSpeed (gasDimension_ge_one n)).comp continuous_subtype_val
  let C := c m₀ + 1
  have hC : 0 < C := by dsimp only [C]; linarith [hc m₀]
  let M := 2 * C + 3
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨κ, hκ, δ₀, R, K₁, K₂, A, hδ₀, _, _, _, hA, hred⟩ := exists_uniform_BGK_scalarRemainder n hM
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
  refine ⟨κ, hκ, min δ₀ δ₁, lt_min hδ₀ hδ₁, fun m hm => ?_⟩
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
  apply D.exists_fluxShockData_of_scalar_bounds ham hA hsmallm.le
  · dsimp only [M]
    linarith
  · rw [abs_of_pos (weakBurgersSpeed_pos (gasDimension_ge_one n) hm')]
    dsimp only [M]
    linarith
  · exact hends
  · exact hDends
  · exact hR ham

end BGK

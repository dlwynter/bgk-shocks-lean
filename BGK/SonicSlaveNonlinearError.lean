module

public import BGK.SonicSlaveC0
public import BGK.NonlinearSlaveError

/-! # The actual slave changes the nonlinear remainder by O(a^3) -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set Metric
open scoped Topology ContDiff BoundedContinuousFunction

attribute [local irreducible] sonicSlaveSolverL fluxSonicPhysicalInverseL
local instance : NormedAddCommGroup (ScalarPath →L[ℝ] NoncenterPath) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
local instance : NormedSpace ℝ (ScalarPath →L[ℝ] NoncenterPath) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)

namespace BGKSlaveMapData
variable {n : ℕ} {κ m M R : ℝ} {hκ : 0 < κ} {hm : 0 < m}

def nonlinearError (D : BGKSlaveMapData n κ hκ m hm M R) : ScalarPath → CollisionMomentPaths n :=
  slaveNonlinearError (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m))
    (amplitude (gasDimension n) m) D.toFun

/-- Differentiated reconstruction, including the zero-amplitude endpoint. -/
theorem fderiv_toFun_normalized (D : BGKSlaveMapData n κ hκ m hm M R)
    {w : ScalarPath} (hw : ‖w‖ < M) :
    fderiv ℝ D.toFun w = amplitude (gasDimension n) m ^ 2 • fderiv ℝ D.normalized w := by
  have he : D.toFun =ᶠ[𝓝 w] fun u => amplitude (gasDimension n) m ^ 2 • D.normalized u := by
    filter_upwards [isOpen_ball.mem_nhds (by simpa only [mem_ball, dist_zero_right] using hw : w ∈ ball 0 M)] with u hu
    exact (D.normalized_reconstruct (show ‖u‖ ≤ M from
      (show ‖u‖ < M by simpa only [mem_ball, dist_zero_right] using hu).le)).symm
  exact ((((D.normalized_smooth hw).differentiableAt (by simp)).hasFDerivAt.const_smul
    (amplitude (gasDimension n) m ^ 2)).congr_of_eventuallyEq he).fderiv

theorem norm_fderiv_toFun_of_normalized (D : BGKSlaveMapData n κ hκ m hm M R)
    {w : ScalarPath} (hw : ‖w‖ < M) {K : ℝ} (hK : ‖fderiv ℝ D.normalized w‖ ≤ K) :
    ‖fderiv ℝ D.toFun w‖ ≤ K * amplitude (gasDimension n) m ^ 2 := by
  rw [D.fderiv_toFun_normalized hw, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hK (sq_nonneg (amplitude (gasDimension n) m))

end BGKSlaveMapData

/-- The actual slave retains the C0 properties and all normalized derivative
bounds, and its additional contribution and total variation in the kinetic
nonlinearity have uniform cubic amplitude bounds. No BGK estimate is assumed. -/
theorem exists_uniform_BGK_slave_nonlinear_error (n : ℕ) {M : ℝ} (hM : 0 < M) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ, ∃ δ R K₁ K₂ C : ℝ,
      0 < δ ∧ 0 < R ∧ 0 < K₁ ∧ 0 < K₂ ∧ 0 < C ∧
      ∀ m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ), ∃ hm : 0 < m,
        ∃ D : BGKSlaveMapData n κ hκ m hm M R,
          (∀ w : ScalarPath, ‖w‖ ≤ M → ‖D.normalized w‖ ≤ R) ∧
          (∀ w : ScalarPath, ‖w‖ < M → ContDiffAt ℝ ∞ D.normalized w ∧
            ‖fderiv ℝ D.normalized w‖ ≤ K₁ ∧ ‖fderiv ℝ (fderiv ℝ D.normalized) w‖ ≤ K₂) ∧
          (∀ w : ScalarPath, ‖w‖ ≤ M → Tendsto w atBot (𝓝 1) → Tendsto w atTop (𝓝 (-1)) →
            NoncenterZeroEnds (D.normalized w)) ∧
          (∀ w : ScalarPath, ‖w‖ < M → ∀ v : ScalarPath, PathZeroEnds v →
            NoncenterZeroEnds (fderiv ℝ D.normalized w v)) ∧
          (∀ w : ScalarPath, ‖w‖ < M →
            ‖D.nonlinearError w‖ ≤ C * amplitude (gasDimension n) m ^ 3 ∧
            ∀ v : ScalarPath, ‖fderiv ℝ D.nonlinearError w v‖ ≤
              C * amplitude (gasDimension n) m ^ 3 * ‖v‖) := by
  obtain ⟨κ, hκ, δ₀, R, K₁, K₂, hδ₀, hR, hK₁, hK₂, hs⟩ := exists_uniform_BGK_slave_C0 n hM
  let m₀ : SonicParameter := ⟨upstreamSpeed n 1, (upstreamSpeed_sonic n).1⟩
  obtain ⟨_, D₀, _⟩ := hs m₀.val ⟨le_rfl, by dsimp only [m₀]; linarith⟩
  obtain ⟨δN, r, C, hδN, hr, hC, hN⟩ := exists_sonic_fixed_chart_nonlinear_bounds n hκ D₀.base_mem
  have ha₀ : amplitude (gasDimension n) m₀.val = 0 :=
    amplitude_at_sonic (gasDimension_ge_one n) m₀.property (upstreamSpeed_sonic n).2
  have hat : Tendsto (fun s : SonicParameter => amplitude (gasDimension n) s.val) (𝓝 m₀) (𝓝 0) := by
    simpa only [ContinuousAt, ha₀] using (continuous_sonicAmplitude n).continuousAt (x := m₀)
  have ht₁ := hat.const_mul R
  have ht₂ := hat.const_mul (M + 1)
  simp only [mul_zero] at ht₁ ht₂
  obtain ⟨δ₁, hδ₁, hI⟩ := sonic_eventually_closed_interval m₀ _
    ((ht₁.eventually (gt_mem_nhds zero_lt_one)).and (ht₂.eventually (gt_mem_nhds hr)))
  let B := C * (M + 1) * R + C * (R + (M + 1) * K₁) + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hB₁ : C * (M + 1) * R ≤ B := by
    have hh : 0 ≤ C * (R + (M + 1) * K₁) := by positivity
    dsimp [B]; linarith
  have hB₂ : C * (R + (M + 1) * K₁) ≤ B := by
    have hh : 0 ≤ C * (M + 1) * R := by positivity
    dsimp [B]; linarith
  refine ⟨κ, hκ, min δ₀ (min δN δ₁), R, K₁, K₂, B,
    lt_min hδ₀ (lt_min hδN hδ₁), hR, hK₁, hK₂, hB, fun m hm => ?_⟩
  have hm₀ : m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ₀) :=
    ⟨hm.1, hm.2.trans (add_le_add le_rfl (min_le_left _ _))⟩
  have hmN : m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δN) :=
    ⟨hm.1, hm.2.trans (add_le_add le_rfl ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hm₁ : m ∈ Icc m₀.val (m₀.val + δ₁) :=
    ⟨hm.1, hm.2.trans (add_le_add le_rfl ((min_le_right _ _).trans (min_le_right _ _)))⟩
  obtain ⟨hm', D, hnorm, hder, hends, hDends⟩ := hs m hm₀
  obtain ⟨_, hRa, hρr⟩ := hI m hm₁
  obtain ⟨_, hNm⟩ := hN m hmN
  refine ⟨hm', D, hnorm, hder, hends, hDends, fun w hw => ?_⟩
  let a := amplitude (gasDimension n) m
  let N := fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)
  have ha : 0 ≤ a := sonicAmplitude_nonneg_of_ge n hm.1
  have hnormW : ‖(a • w, D.toFun w)‖ ≤ (M + 1) * a := by
    apply max_le
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
      nlinarith [mul_le_mul_of_nonneg_left hw.le ha]
    · have hz := D.norm_bound w hw.le
      have hh := mul_le_mul_of_nonneg_right hRa.le ha
      change ‖D.toFun w‖ ≤ R * a ^ 2 at hz
      change R * a * a ≤ 1 * a at hh
      nlinarith [mul_nonneg hM.le ha]
  have hnormV : ‖(a • w, (0 : NoncenterPath))‖ ≤ (M + 1) * a := by
    apply max_le
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
      nlinarith [mul_le_mul_of_nonneg_left hw.le ha]
    · rw [norm_zero]; positivity
  have hNb (U : FluxPath) (hU : ‖U‖ < r) : ContDiffAt ℝ ∞ N U ∧
      ‖fderiv ℝ N U‖ ≤ C * ‖U‖ ∧ ‖fderiv ℝ (fderiv ℝ N) U‖ ≤ C := by
    have hh := (hNm U hU).2 (shockCollisionFlux n m)
    exact ⟨hh.1, hh.2.2⟩
  obtain ⟨hv, hd⟩ := slaveNonlinearError_bounds hC.le (by positivity : 0 ≤ (M + 1) * a)
    hρr hNb ((D.smooth w hw).differentiableAt (by simp)) hnormW hnormV
  have hz : ‖D.toFun w‖ ≤ R * a ^ 2 := D.norm_bound w hw.le
  have hdz : ‖fderiv ℝ D.toFun w‖ ≤ K₁ * a ^ 2 := D.norm_fderiv_toFun_of_normalized hw (hder w hw).2.1
  constructor
  · calc
      _ ≤ C * ((M + 1) * a) * ‖D.toFun w‖ := hv
      _ ≤ C * ((M + 1) * a) * (R * a ^ 2) := mul_le_mul_of_nonneg_left hz (by positivity)
      _ = (C * (M + 1) * R) * a ^ 3 := by ring
      _ ≤ B * a ^ 3 := mul_le_mul_of_nonneg_right hB₁ (pow_nonneg ha _)
  · intro v
    calc
      _ ≤ (C * ‖D.toFun w‖ * |a| + C * ((M + 1) * a) * ‖fderiv ℝ D.toFun w‖) * ‖v‖ := hd v
      _ ≤ (C * (R * a ^ 2) * a + C * ((M + 1) * a) * (K₁ * a ^ 2)) * ‖v‖ := by
        rw [abs_of_nonneg ha]
        gcongr
      _ = (C * (R + (M + 1) * K₁)) * a ^ 3 * ‖v‖ := by ring
      _ ≤ B * a ^ 3 * ‖v‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hB₂ (pow_nonneg ha _)) (norm_nonneg v)

end BGK

module

public import BGK.SonicPhaseKernel

/-! # Actual weak shocks with trivial continuous phase-fixed kernel -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology BoundedContinuousFunction ZeroAtInfty
attribute [local irreducible] sonicSlaveSolverL fluxSonicPhysicalInverseL sonicFullSolverL

/-- In every dimension, actual phase-fixed weak BGK shocks on a nontrivial
sonic interval have trivial kernels in the original continuous decaying flux
space. All scalar-inverse, slave, regularity and smallness inputs are proved. -/
theorem exists_uniform_BGK_phase_kernel_shock (n : ℕ) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ, ∃ δ : ℝ, 0 < δ ∧
      ∀ m ∈ Ioc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ),
        ∃ q : FluxShockData n κ hκ m,
          q.path.1 0 = sonicVolume (gasDimension n) m ∧
          ∀ V : FluxPath, FluxZeroEnds V → V.1 0 = 0 →
            longitudinalMomentPathL n
              (fderiv ℝ (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)) q.path V) = 0 → V = 0 := by
  let m₀ : SonicParameter := ⟨upstreamSpeed n 1, (upstreamSpeed_sonic n).1⟩
  let c := fun s : SonicParameter => weakBurgersSpeed (gasDimension n) s.val
  have hc (s : SonicParameter) : 0 < c s := weakBurgersSpeed_pos (gasDimension_ge_one n) s.property
  have hcc : Continuous c := (continuous_weakBurgersSpeed (gasDimension_ge_one n)).comp continuous_subtype_val
  let C := c m₀ + 1
  have hC : 0 < C := by dsimp only [C]; linarith [hc m₀]
  let M := 2 * C + 3
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨κ, hκ, δ₀, R, K₁, K₂, A, hδ₀, hRpos, _, _, hA, hred⟩ := exists_uniform_BGK_scalarRemainder n hM
  obtain ⟨_, D₀, _⟩ := hred m₀.val ⟨le_rfl, by dsimp only [m₀]; linarith⟩
  obtain ⟨δN, r, Cn, hδN, hr, hCn, hN⟩ := exists_sonic_fixed_chart_nonlinear_bounds n hκ D₀.base_mem
  obtain ⟨B, hB, hS⟩ := sonicFullSolverL_eventually_bounded n m₀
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
  have hat : Tendsto (fun s : SonicParameter => amplitude (gasDimension n) s.val) (𝓝 m₀) (𝓝 0) := by
    simpa only [ContinuousAt, ha₀] using (continuous_sonicAmplitude n).continuousAt (x := m₀)
  have htR := hat.const_mul R
  have htW := hat.const_mul (M + 1)
  have htN := (htW.const_mul Cn).const_mul B
  simp only [mul_zero] at htR htW htN
  have he := hceil.and (hsmall.and ((hrad.eventually (gt_mem_nhds zero_lt_one)).and
    (hS.and ((htR.eventually (gt_mem_nhds zero_lt_one)).and
      ((htW.eventually (gt_mem_nhds hr)).and (htN.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))))))
  obtain ⟨δ₁, hδ₁, hI⟩ := sonic_eventually_closed_interval m₀ _ he
  refine ⟨κ, hκ, min δ₀ (min δN δ₁), lt_min hδ₀ (lt_min hδN hδ₁), fun m hm => ?_⟩
  have hm₀ : m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ₀) :=
    ⟨hm.1.le, hm.2.trans (add_le_add le_rfl (min_le_left _ _))⟩
  have hm₁ : m ∈ Icc m₀.val (m₀.val + δ₁) :=
    ⟨hm.1.le, hm.2.trans (add_le_add le_rfl ((min_le_right _ _).trans (min_le_right _ _)))⟩
  have hmN : m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δN) :=
    ⟨hm.1.le, hm.2.trans (add_le_add le_rfl ((min_le_right _ _).trans (min_le_left _ _)))⟩
  obtain ⟨hm', D, _, _, hends, hDends, hR⟩ := hred m hm₀
  obtain ⟨hm'', hcm, hsmallm, hrm, hSm, hRa, hWr, hSN⟩ := hI m hm₁
  have ham := sonicAmplitude_pos_of_gt n hm.1
  have hcm' : weakBurgersSpeed (gasDimension n) m < C := hcm
  have hrm' : 2 * burgersInverseBound (weakBurgersSpeed (gasDimension n) m) * (2 * A) *
      amplitude (gasDimension n) m < 1 := hrm
  have hvalue : 1 + 2 * burgersInverseBound (weakBurgersSpeed (gasDimension n) m) * (2 * A) *
      amplitude (gasDimension n) m < M := by
    dsimp only [M]
    linarith
  have hslope : 2 * |weakBurgersSpeed (gasDimension n) m| +
      2 * burgersInverseBound (weakBurgersSpeed (gasDimension n) m) * (2 * A) *
      amplitude (gasDimension n) m ≤ M := by
    rw [abs_of_pos (weakBurgersSpeed_pos (gasDimension_ge_one n) hm')]
    dsimp only [M]
    linarith
  obtain ⟨v, hv, q, hq, e, heq⟩ := D.exists_regularReduced_fluxShockData_of_scalar_bounds
    ham hA hsmallm.le hvalue hslope hends hDends (hR ham)
  let a := amplitude (gasDimension n) m
  let w := (burgersPathJet (weakBurgersSpeed (gasDimension n) m) v).1
  let u := pathScaleL ℝ a w
  let W : FluxPath := (a • u, D.toFun u)
  have hw : ‖w‖ < M := (burgersPathJet_norms _ v).1.trans_lt
    ((add_le_add le_rfl hv).trans_lt hvalue)
  have hu : ‖u‖ ≤ M := ((norm_pathScaleL_le ℝ a w).trans_lt hw).le
  have hWa : ‖W‖ ≤ (M + 1) * a := by
    apply max_le
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos ham]
      nlinarith [mul_le_mul_of_nonneg_left hu ham.le]
    · have hz := D.norm_bound u hu
      have hh := mul_le_mul_of_nonneg_right hRa.le ham.le
      change ‖D.toFun u‖ ≤ (M + 1) * a
      change ‖D.toFun u‖ ≤ R * a ^ 2 at hz
      change R * a * a ≤ 1 * a at hh
      nlinarith [mul_nonneg hM.le ham.le]
  obtain ⟨_, hNm⟩ := hN m hmN
  have hNr := (hNm W (hWa.trans_lt hWr)).2 (shockCollisionFlux n m)
  have hsmall' : ‖sonicSignedSolverL (n := n) hm'‖ *
      ‖fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)) W‖ < 1 := by
    have hDN := hNr.2.2.1.trans (mul_le_mul_of_nonneg_left hWa hCn.le)
    have hSb := (norm_sonicSignedSolverL_le (n := n) hm').trans hSm
    calc
      _ ≤ B * (Cn * ((M + 1) * a)) := mul_le_mul hSb hDN (ContinuousLinearMap.opNorm_nonneg _) hB.le
      _ < 1 := hSN.trans (by norm_num)
  refine ⟨q, ?_, fun V hV hphase hz => ?_⟩
  · rw [hq]
    change sonicVolume (gasDimension n) m + a * w (a * 0) = sonicVolume (gasDimension n) m
    have hp := correctedBurgersProfile_phase (weakBurgersSpeed (gasDimension n) m) v
    change w 0 = 0 at hp
    rw [mul_zero, hp, mul_zero, add_zero]
  · rw [hq] at hz
    exact D.phase_kernel_eq_zero ham hends hDends hw hsmall' e heq V hV hphase hz

end BGK

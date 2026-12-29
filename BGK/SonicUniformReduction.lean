module

public import BGK.SonicTotalDerivativeBounds

/-! # Uniform bounds for the complete reduced BGK nonlinearity -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology ContDiff BoundedContinuousFunction

attribute [local irreducible] sonicSlaveSolverL fluxSonicPhysicalInverseL

/-- The same actually constructed slave has its endpoint and derivative
properties and the total normalized error required in the Burgers reduction.
The derivative includes every slave variation. -/
theorem exists_uniform_BGK_reduction_bounds (n : ℕ) {M : ℝ} (hM : 0 < M) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ, ∃ δ R K₁ K₂ C K : ℝ,
      0 < δ ∧ 0 < R ∧ 0 < K₁ ∧ 0 < K₂ ∧ 0 < C ∧ 0 < K ∧
      ∀ m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ), ∃ hm : 0 < m,
        ∃ D : BGKSlaveMapData n κ hκ m hm M R,
          (∀ w : ScalarPath, ‖w‖ ≤ M → ‖D.normalized w‖ ≤ R) ∧
          (∀ w : ScalarPath, ‖w‖ < M → ContDiffAt ℝ ∞ D.normalized w ∧
            ‖fderiv ℝ D.normalized w‖ ≤ K₁ ∧ ‖fderiv ℝ (fderiv ℝ D.normalized) w‖ ≤ K₂) ∧
          (∀ w : ScalarPath, ‖w‖ ≤ M → Tendsto w atBot (𝓝 1) → Tendsto w atTop (𝓝 (-1)) →
            NoncenterZeroEnds (D.normalized w)) ∧
          (∀ w : ScalarPath, ‖w‖ < M → ∀ v : ScalarPath, PathZeroEnds v →
            NoncenterZeroEnds (fderiv ℝ D.normalized w v)) ∧
          (0 < amplitude (gasDimension n) m → ∀ w w' : ScalarPath, ‖w‖ < M → ‖w'‖ ≤ M →
            (∀ x, HasDerivAt w (w' x) x) → UniformContinuous w' →
            ‖D.reducedEulerError w‖ ≤ C * amplitude (gasDimension n) m ∧
            ∀ v v' : ScalarPath, (∀ x, HasDerivAt v (v' x) x) → UniformContinuous v' →
              ‖fderiv ℝ D.reducedEulerError w v‖ ≤
                C * amplitude (gasDimension n) m * (‖v‖ + ‖v'‖)) ∧
          (∀ w : ScalarPath, ‖w‖ < M →
            ‖fderiv ℝ D.reducedNonlinearity w‖ ≤ K ∧
            ‖fderiv ℝ (fderiv ℝ D.reducedNonlinearity) w‖ ≤ K) := by
  obtain ⟨κ, hκ, δ₀, R, K₁, K₂, CE, hδ₀, hR, hK₁, hK₂, hCE, hs⟩ :=
    exists_uniform_BGK_reducedEulerError n hM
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
    ((ht₁.eventually (gt_mem_nhds zero_lt_one)).and
      ((ht₂.eventually (gt_mem_nhds hr)).and (hat.eventually (gt_mem_nhds zero_lt_one))))
  let K := C * (M + 1) * (1 + K₁) + (C * (M + 1) * K₂ + C * (1 + K₁) ^ 2) + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hKf : C * (M + 1) * (1 + K₁) ≤ K := by
    have hh : 0 ≤ C * (M + 1) * K₂ + C * (1 + K₁) ^ 2 := by positivity
    dsimp [K]; linarith
  have hKs : C * (M + 1) * K₂ + C * (1 + K₁) ^ 2 ≤ K := by
    have hh : 0 ≤ C * (M + 1) * (1 + K₁) := by positivity
    dsimp [K]; linarith
  refine ⟨κ, hκ, min δ₀ (min δN δ₁), R, K₁, K₂, CE, K,
    lt_min hδ₀ (lt_min hδN hδ₁), hR, hK₁, hK₂, hCE, hK, fun m hm => ?_⟩
  have hm₀ : m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ₀) :=
    ⟨hm.1, hm.2.trans (add_le_add le_rfl (min_le_left _ _))⟩
  have hmN : m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δN) :=
    ⟨hm.1, hm.2.trans (add_le_add le_rfl ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hm₁ : m ∈ Icc m₀.val (m₀.val + δ₁) :=
    ⟨hm.1, hm.2.trans (add_le_add le_rfl ((min_le_right _ _).trans (min_le_right _ _)))⟩
  obtain ⟨hm', D, hnorm, hder, hends, hDends, herr⟩ := hs m hm₀
  obtain ⟨_, hRa, hρr, ha1⟩ := hI m hm₁
  obtain ⟨_, hNm⟩ := hN m hmN
  refine ⟨hm', D, hnorm, hder, hends, hDends, herr, ?_⟩
  let a := amplitude (gasDimension n) m
  have ha : 0 ≤ a := sonicAmplitude_nonneg_of_ge n hm.1
  have ha₁ : a ≤ 1 := ha1.le
  have ha₂ : a ^ 2 ≤ a := by nlinarith
  have htotal (w : ScalarPath) (hw : ‖w‖ < M) :
      ‖fderiv ℝ D.totalNonlinearity w‖ ≤ K * a ^ 2 ∧
      ‖fderiv ℝ (fderiv ℝ D.totalNonlinearity) w‖ ≤ K * a ^ 2 := by
    have hW : ‖(a • w, D.toFun w)‖ ≤ (M + 1) * a := by
      apply max_le
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
        nlinarith [mul_le_mul_of_nonneg_left hw.le ha]
      · have hz : ‖D.toFun w‖ ≤ R * a ^ 2 := D.norm_bound w hw.le
        have hh := mul_le_mul_of_nonneg_right hRa.le ha
        change R * a * a ≤ 1 * a at hh
        nlinarith [mul_nonneg hM.le ha]
    have hNW := (hNm (a • w, D.toFun w) (hW.trans_lt hρr)).2 (shockCollisionFlux n m)
    have hDN := hNW.2.2.1.trans (mul_le_mul_of_nonneg_left hW hC.le)
    have hDN₀ : ‖fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m))
        (a • w, D.toFun w)‖ ≤ C * (M + 1) := hDN.trans (by nlinarith [mul_nonneg hC.le hM.le])
    have hds : ‖fderiv ℝ D.toFun w‖ ≤ K₁ * a ^ 2 := D.norm_fderiv_toFun_of_normalized hw (hder w hw).2.1
    have hdds : ‖fderiv ℝ (fderiv ℝ D.toFun) w‖ ≤ K₂ * a ^ 2 :=
      D.norm_fderiv_fderiv_toFun_of_normalized hw (hder w hw).2.2
    have hP : |a| + ‖fderiv ℝ D.toFun w‖ ≤ (1 + K₁) * a := by
      rw [abs_of_nonneg ha]
      nlinarith [mul_le_mul_of_nonneg_left ha₂ hK₁.le]
    constructor
    · calc
        _ ≤ ‖fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m))
          (a • w, D.toFun w)‖ * (|a| + ‖fderiv ℝ D.toFun w‖) := D.norm_totalNonlinearity_fderiv_le hw
        _ ≤ (C * ((M + 1) * a)) * ((1 + K₁) * a) := by gcongr
        _ = (C * (M + 1) * (1 + K₁)) * a ^ 2 := by ring
        _ ≤ K * a ^ 2 := mul_le_mul_of_nonneg_right hKf (sq_nonneg a)
    · calc
        _ ≤ ‖fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m))
            (a • w, D.toFun w)‖ * ‖fderiv ℝ (fderiv ℝ D.toFun) w‖ +
            ‖fderiv ℝ (fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)))
              (a • w, D.toFun w)‖ * (|a| + ‖fderiv ℝ D.toFun w‖) ^ 2 := D.norm_totalNonlinearity_fderiv_fderiv_le hw
        _ ≤ (C * (M + 1)) * (K₂ * a ^ 2) + C * ((1 + K₁) * a) ^ 2 := by
          gcongr
          · exact ContinuousLinearMap.opNorm_nonneg (𝕜 := ℝ) (𝕜₂ := ℝ)
              (E := ScalarPath) (F := ScalarPath →L[ℝ] NoncenterPath) _
          · exact hNW.2.2.2
        _ = (C * (M + 1) * K₂ + C * (1 + K₁) ^ 2) * a ^ 2 := by ring
        _ ≤ K * a ^ 2 := mul_le_mul_of_nonneg_right hKs (sq_nonneg a)
  have hcancel : (a ^ 2)⁻¹ * (K * a ^ 2) ≤ K := by
    by_cases ha0 : a = 0
    · simp only [ha0, zero_pow (by decide : 2 ≠ 0), inv_zero, zero_mul]; exact hK.le
    · have he : (a ^ 2)⁻¹ * (K * a ^ 2) = K := by field_simp
      exact he.le
  intro w hw
  have hsw : ‖pathScaleL ℝ a w‖ < M := (norm_pathScaleL_le ℝ a w).trans_lt hw
  have hh := htotal _ hsw
  exact ⟨(D.norm_reducedNonlinearity_fderiv_le hw).trans
    ((mul_le_mul_of_nonneg_left hh.1 (inv_nonneg.mpr (sq_nonneg a))).trans hcancel),
    (D.norm_reducedNonlinearity_fderiv_fderiv_le hw).trans
      ((mul_le_mul_of_nonneg_left hh.2 (inv_nonneg.mpr (sq_nonneg a))).trans hcancel)⟩

end BGK

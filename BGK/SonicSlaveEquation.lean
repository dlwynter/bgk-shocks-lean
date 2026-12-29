module

public import BGK.SonicSlaveExistence

/-! # Identification of the slave fixed point with the actual BGK equation -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology ContDiff BoundedContinuousFunction

attribute [local irreducible] sonicSlaveSolverL fluxSonicPhysicalInverseL

theorem sonicSlaveSolverL_derivative {n : ℕ} {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ) (J : CollisionIndex n → ℝ) (W : FluxPath) :
    sonicSlaveSolverL (n := n) hm
      (fderiv ℝ (fullFluxPathMomentOperator κ hκ J) (sonicFluxPath n m) W) = W.2 := by
  have hfactor : (longitudinalMomentPathL n).comp
      (fderiv ℝ (fullFluxPathMomentOperator κ hκ J) (sonicFluxPath n m)) =
        (fluxSonicPhysicalL (n := n) κ hκ m).comp fluxCenterResolventL := by
    rw [fderiv_fullFluxPathMomentOperator_sonic_factorization hκ hm J hA]
    rfl
  have hinverse : (fluxSonicPhysicalInverseL (n := n) hm).comp
      (fluxSonicPhysicalL (n := n) κ hκ m) = ContinuousLinearMap.id ℝ FluxPath := by
    apply ContinuousLinearMap.ext
    intro V
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    exact fluxSonicPhysical_left_inverse hκ hm hA V
  have hlinear : (sonicSlaveSolverL (n := n) hm).comp
      (fderiv ℝ (fullFluxPathMomentOperator κ hκ J) (sonicFluxPath n m)) =
        ContinuousLinearMap.snd ℝ ScalarPath NoncenterPath := by
    rw [sonicSlaveSolverL]
    simp only [ContinuousLinearMap.comp_assoc]
    rw [hfactor, ← ContinuousLinearMap.comp_assoc (fluxSonicPhysicalInverseL (n := n) hm),
      hinverse, ContinuousLinearMap.id_comp]
    apply ContinuousLinearMap.ext
    intro V
    rfl
  have hh := congrArg (fun L : FluxPath →L[ℝ] NoncenterPath => L W) hlinear
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd'] using hh

/-- The nonlinear fixed point is exactly the noncenter projection of the
actual physical BGK equation after applying its actual sonic inverse. -/
theorem sonicSlave_equation_iff {n : ℕ} {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ) (W : FluxPath) :
    sonicSlaveSolverL (n := n) hm
      (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m) (sonicFluxPath n m + W)) = 0 ↔
    W.2 = -sonicSlaveSolverL (n := n) hm
      (amplitude (gasDimension n) m ^ 2 • sonicForcingPath n m +
        fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m) W) := by
  let A := sonicFluxPath n m
  let J := shockCollisionFlux n m
  have hdecomp : fullFluxPathMomentOperator κ hκ J (A + W) =
      fullFluxPathMomentOperator κ hκ J A +
        fderiv ℝ (fullFluxPathMomentOperator κ hκ J) A W + fluxPathNonlinearRemainder κ hκ J A W := by
    unfold fluxPathNonlinearRemainder
    abel
  have hforce : fullFluxPathMomentOperator κ hκ J A =
      amplitude (gasDimension n) m ^ 2 • sonicForcingPath n m := by
    rw [fullFluxPathMomentOperator_sonic hκ hm.ne' hA]
    unfold sonicForcingPath
    rw [smul_smul, mul_comm]
  change sonicSlaveSolverL (n := n) hm (fullFluxPathMomentOperator κ hκ J (A + W)) = 0 ↔ _
  rw [hdecomp, hforce, map_add, map_add, sonicSlaveSolverL_derivative hκ hm hA]
  have he : sonicSlaveSolverL (n := n) hm (amplitude (gasDimension n) m ^ 2 • sonicForcingPath n m) + W.2 +
      sonicSlaveSolverL (n := n) hm (fluxPathNonlinearRemainder κ hκ J A W) =
        W.2 + sonicSlaveSolverL (n := n) hm (amplitude (gasDimension n) m ^ 2 • sonicForcingPath n m +
          fluxPathNonlinearRemainder κ hκ J A W) := by
    rw [map_add]
    abel
  rw [he, add_eq_zero_iff_eq_neg]

theorem continuous_sonicAmplitude (n : ℕ) :
    Continuous (fun m : SonicParameter => amplitude (gasDimension n) m.val) := by
  unfold amplitude downstreamVolume
  have hd : gasDimension n + 1 ≠ 0 := by have := gasDimension_ge_one n; linarith
  exact (continuous_const.sub ((((continuous_subtype_val.pow 2).add_const (gasDimension n)).add_const 2).div
    (continuous_const.mul (continuous_subtype_val.pow 2)) (fun m => mul_ne_zero hd (pow_ne_zero _ m.property.ne')))).div_const 2

theorem sonicAmplitude_nonneg_of_ge (n : ℕ) {m : ℝ} (hm : upstreamSpeed n 1 ≤ m) :
    0 ≤ amplitude (gasDimension n) m := by
  obtain ⟨hms, hs⟩ := upstreamSpeed_sonic n
  rcases lt_or_eq_of_le hm with hlt | heq
  · have hm' : 0 < m := hms.trans hlt
    have hsq : upstreamSpeed n 1 ^ 2 < m ^ 2 := by nlinarith
    have hd : 0 < gasDimension n := by have := gasDimension_ge_one n; linarith
    have hshock := mul_lt_mul_of_pos_left hsq hd
    rw [hs] at hshock
    exact (amplitude_pos (gasDimension_ge_one n) hm' hshock).le
  · rw [← heq, amplitude_at_sonic (gasDimension_ge_one n) hms hs]

/-- A uniform, unique solution of the actual BGK noncenter equation for
every bounded center path of the small-shock amplitude. This is a slave
construction, not yet a solution of the remaining scalar center equation. -/
theorem exists_uniform_BGK_slave_with_linearization (n : ℕ) {M : ℝ} (hM : 0 < M) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ, ∃ δ R : ℝ, 0 < δ ∧ 0 < R ∧
      ∀ m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ), ∃ hm : 0 < m,
        sonicFluxPath n m ∈ FluxPathGaussianDomain n κ ∧
        ∀ w : ScalarPath, ‖w‖ ≤ M →
          (∀ Z : NoncenterPath, ‖Z‖ ≤ R * amplitude (gasDimension n) m ^ 2 →
            sonicFluxPath n m + (amplitude (gasDimension n) m • w, Z) ∈ FluxPathGaussianDomain n κ ∧
            ‖sonicSlaveSolverL (n := n) hm‖ *
              ‖fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m))
                (amplitude (gasDimension n) m • w, Z)‖ ≤ 1 / 2) ∧
          ∃! Z : NoncenterPath,
          ‖Z‖ ≤ R * amplitude (gasDimension n) m ^ 2 ∧
          sonicFluxPath n m + (amplitude (gasDimension n) m • w, Z) ∈ FluxPathGaussianDomain n κ ∧
          sonicSlaveSolverL (n := n) hm
            (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)
              (sonicFluxPath n m + (amplitude (gasDimension n) m • w, Z))) = 0 := by
  obtain ⟨κ, hκ, δ₀, a₀, R, hδ₀, ha₀, hR, hslave⟩ := exists_uniform_scaled_BGK_slave n hM
  let m₀ : SonicParameter := ⟨upstreamSpeed n 1, (upstreamSpeed_sonic n).1⟩
  have ha_at : amplitude (gasDimension n) m₀.val = 0 :=
    amplitude_at_sonic (gasDimension_ge_one n) m₀.property (upstreamSpeed_sonic n).2
  have he : ∀ᶠ s : SonicParameter in 𝓝 m₀, amplitude (gasDimension n) s.val ≤ a₀ := by
    have hh := (continuous_sonicAmplitude n).continuousAt.eventually
      (gt_mem_nhds (show amplitude (gasDimension n) m₀.val < a₀ by rw [ha_at]; exact ha₀))
    exact hh.mono fun s hs => hs.le
  obtain ⟨δ₁, hδ₁, hsmall⟩ := sonic_eventually_closed_interval m₀ _ he
  refine ⟨κ, hκ, min δ₀ δ₁, R, lt_min hδ₀ hδ₁, hR, fun m hm => ?_⟩
  have hm₀ : m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ₀) :=
    ⟨hm.1, hm.2.trans (add_le_add le_rfl (min_le_left δ₀ δ₁))⟩
  have hm₁ : m ∈ Icc m₀.val (m₀.val + δ₁) :=
    ⟨hm.1, hm.2.trans (add_le_add le_rfl (min_le_right δ₀ δ₁))⟩
  obtain ⟨_, ham⟩ := hsmall m hm₁
  obtain ⟨hm', hAm, hsolve⟩ := hslave m hm₀
  refine ⟨hm', hAm, fun w hw => ?_⟩
  obtain ⟨hdomain, hpartial, Z, hZ, huniq⟩ := hsolve (amplitude (gasDimension n) m)
    (sonicAmplitude_nonneg_of_ge n hm.1) ham w hw
  refine ⟨(fun Y hY => ⟨hdomain Y hY, hpartial Y hY⟩), Z, ⟨hZ.1, hdomain Z hZ.1, (sonicSlave_equation_iff hκ hm' hAm _).mpr hZ.2⟩, fun Y hY => ?_⟩
  exact huniq Y ⟨hY.1, (sonicSlave_equation_iff hκ hm' hAm _).mp hY.2.2⟩

theorem exists_uniform_BGK_slave (n : ℕ) {M : ℝ} (hM : 0 < M) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ, ∃ δ R : ℝ, 0 < δ ∧ 0 < R ∧
      ∀ m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ), ∃ hm : 0 < m,
        sonicFluxPath n m ∈ FluxPathGaussianDomain n κ ∧
        ∀ w : ScalarPath, ‖w‖ ≤ M → ∃! Z : NoncenterPath,
          ‖Z‖ ≤ R * amplitude (gasDimension n) m ^ 2 ∧
          sonicFluxPath n m + (amplitude (gasDimension n) m • w, Z) ∈ FluxPathGaussianDomain n κ ∧
          sonicSlaveSolverL (n := n) hm
            (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)
              (sonicFluxPath n m + (amplitude (gasDimension n) m • w, Z))) = 0 := by
  obtain ⟨κ, hκ, δ, R, hδ, hR, hs⟩ := exists_uniform_BGK_slave_with_linearization n hM
  refine ⟨κ, hκ, δ, R, hδ, hR, fun m hm => ?_⟩
  obtain ⟨hm', hA, hsolve⟩ := hs m hm
  exact ⟨hm', hA, fun w hw => (hsolve w hw).2⟩

end BGK

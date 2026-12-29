module

public import BGK.SonicPathInverseBounds

/-! # Uniform Taylor control of the actual nonlinear sonic equation -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology ContDiff BoundedContinuousFunction

def constantScalarPathL : ℝ →L[ℝ] ScalarPath := (ContinuousLinearMap.id ℝ ℝ).smulRight 1

def constantFluxPathL : FluxState →L[ℝ] FluxPath :=
  constantScalarPathL.prodMap (constantScalarPathL.prodMap constantScalarPathL)

theorem constantFluxPathL_apply (w : FluxState) :
    constantFluxPathL w = constantFluxPath w.1 w.2.1 w.2.2 := by
  ext x <;> simp [constantFluxPathL, constantScalarPathL, constantFluxPath]

theorem continuous_sonicFluxPath (n : ℕ) :
    Continuous (fun m : SonicParameter => sonicFluxPath n m.val) := by
  have he : (fun m : SonicParameter => sonicFluxPath n m.val) =
      fun m => constantFluxPathL (sonicFluxState n m.val) := by
    funext m
    rw [constantFluxPathL_apply]
    rfl
  rw [he]
  exact constantFluxPathL.continuous.comp (continuous_sonicFluxState n)

/-- The prescribed conserved flux only changes the constant forcing. -/
theorem fullFluxPathMomentOperator_flux_shift {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) : fullFluxPathMomentOperator κ hκ J =
      fun A => fullFluxPathMomentOperator κ hκ (fun _ => 0) A - fun i => BoundedContinuousFunction.const ℝ (J i) := by
  funext A i
  apply BoundedContinuousFunction.ext
  intro x
  change _ - J i = (_ - 0) - J i
  rw [sub_zero]

theorem fderiv_fullFluxPathMomentOperator_flux_independent {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) (A : FluxPath) :
    fderiv ℝ (fullFluxPathMomentOperator κ hκ J) A =
      fderiv ℝ (fullFluxPathMomentOperator κ hκ (fun _ => 0)) A := by
  rw [fullFluxPathMomentOperator_flux_shift hκ J]
  exact fderiv_sub_const _

theorem fluxPathNonlinearRemainder_flux_independent {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) (A W : FluxPath) :
    fluxPathNonlinearRemainder κ hκ J A W =
      fluxPathNonlinearRemainder κ hκ (fun _ => 0) A W := by
  unfold fluxPathNonlinearRemainder
  rw [fderiv_fullFluxPathMomentOperator_flux_independent hκ J,
    fullFluxPathMomentOperator_flux_shift hκ J]
  funext i
  apply BoundedContinuousFunction.ext
  intro x
  change (_ - J i) - (_ - J i) - _ = _ - _ - _
  ring

theorem contDiffAt_fluxPathNonlinearRemainder {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) (A W : FluxPath)
    (hW : A + W ∈ FluxPathGaussianDomain n κ) :
    ContDiffAt ℝ ∞ (fluxPathNonlinearRemainder κ hκ J A) W := by
  have hs : ContDiffAt ℝ ∞ (fun V : FluxPath => A + V) W := by fun_prop
  exact (((contDiffAt_fullFluxPathMomentOperator hκ J hW).comp W hs).sub contDiffAt_const).sub
    (fderiv ℝ (fullFluxPathMomentOperator κ hκ J) A).contDiff.contDiffAt

/-- Uniform actual BGK remainder estimates on a nontrivial sonic interval.
The Gaussian chart and all Taylor constants are produced by the proof. -/
theorem exists_sonic_uniform_nonlinear_bounds (n : ℕ) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ, ∃ δ r C : ℝ, 0 < δ ∧ 0 < r ∧ 0 < C ∧
      ∀ m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ),
        sonicFluxPath n m ∈ FluxPathGaussianDomain n κ ∧
        ∀ W : FluxPath, ‖W‖ < r →
          sonicFluxPath n m + W ∈ FluxPathGaussianDomain n κ ∧
          ∀ J : CollisionIndex n → ℝ,
            ContDiffAt ℝ ∞ (fluxPathNonlinearRemainder κ hκ J (sonicFluxPath n m)) W ∧
            ‖fluxPathNonlinearRemainder κ hκ J (sonicFluxPath n m) W‖ ≤ C * ‖W‖ ^ 2 ∧
            ‖fderiv ℝ (fluxPathNonlinearRemainder κ hκ J (sonicFluxPath n m)) W‖ ≤ C * ‖W‖ := by
  let m₀ : SonicParameter := ⟨upstreamSpeed n 1, (upstreamSpeed_sonic n).1⟩
  let A₀ := sonicFluxPath n m₀.val
  obtain ⟨κ, hκ, hA₀, _⟩ := exists_fluxSonicFactorL (n := n) m₀.property
  obtain ⟨ρ, hρ, C, hC, hb, _, hLip, hTaylor, _⟩ := fluxChartLocalTaylorBounds
    (isOpen_fluxPathGaussianDomain n κ) hA₀ (contDiffAt_fullFluxPathMomentOperator hκ (fun _ => 0) hA₀)
  have hn : ∀ᶠ m : SonicParameter in 𝓝 m₀, sonicFluxPath n m.val ∈ Metric.ball A₀ (ρ / 2) :=
    (continuous_sonicFluxPath n).continuousAt.eventually (Metric.ball_mem_nhds A₀ (half_pos hρ))
  obtain ⟨δ, hδ, hmδ⟩ := sonic_eventually_closed_interval m₀ _ hn
  refine ⟨κ, hκ, δ, ρ / 2, C, hδ, half_pos hρ, hC, fun m hm => ?_⟩
  obtain ⟨hm', hmA⟩ := hmδ m hm
  let A := sonicFluxPath n m
  have hdist : ‖A - A₀‖ < ρ / 2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hmA
  have hAb : A ∈ Metric.ball A₀ ρ := by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  refine ⟨hb hAb, fun W hW => ?_⟩
  have hAW : A + W ∈ Metric.ball A₀ ρ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have he : A + W - A₀ = (A - A₀) + W := by abel
    rw [he]
    exact (norm_add_le _ _).trans_lt (by linarith)
  refine ⟨hb hAW, fun J => ⟨contDiffAt_fluxPathNonlinearRemainder hκ J A W (hb hAW), ?_, ?_⟩⟩
  · rw [fluxPathNonlinearRemainder_flux_independent hκ J]
    have ht := hTaylor (A + W) hAW A hAb
    simpa only [add_sub_cancel_left, fluxPathNonlinearRemainder] using ht
  · have he : fluxPathNonlinearRemainder κ hκ J A = fluxPathNonlinearRemainder κ hκ (fun _ => 0) A :=
      funext fun V => fluxPathNonlinearRemainder_flux_independent hκ J A V
    change ‖fderiv ℝ (fluxPathNonlinearRemainder κ hκ J A) W‖ ≤ _
    rw [he, (hasFDerivAt_fluxPathNonlinearRemainder hκ (fun _ => 0) A (hb hAW)).fderiv]
    simpa only [add_sub_cancel_left] using hLip (A + W) hAW A hAb

end BGK

module

public import BGK.SonicNonlinearUniform

/-! # Uniform first and second nonlinear bounds in a prescribed valid sonic chart -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set Metric
open scoped Topology ContDiff BoundedContinuousFunction NNReal

/-- The canonical operator norm, with both scalar fields specified to avoid
ambiguous inference through two nested path-operator spaces. -/
instance fluxPathSecondDerivativeNorm (n : ℕ) :
    Norm (FluxPath →L[ℝ] (FluxPath →L[ℝ] CollisionMomentPaths n)) :=
  ContinuousLinearMap.hasOpNorm (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := FluxPath) (F := FluxPath →L[ℝ] CollisionMomentPaths n)

/-- A fixed Gaussian chart valid at the threshold has common nonlinear
bounds on a positive sonic interval. The second derivative bound is derived
from the actual first-derivative Lipschitz estimate. -/
theorem exists_sonic_fixed_chart_nonlinear_bounds (n : ℕ) {κ : ℝ} (hκ : 0 < κ)
    (hA₀ : sonicFluxPath n (upstreamSpeed n 1) ∈ FluxPathGaussianDomain n κ) :
    ∃ δ r C : ℝ, 0 < δ ∧ 0 < r ∧ 0 < C ∧
      ∀ m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ),
        sonicFluxPath n m ∈ FluxPathGaussianDomain n κ ∧
        ∀ W : FluxPath, ‖W‖ < r →
          sonicFluxPath n m + W ∈ FluxPathGaussianDomain n κ ∧
          ∀ J : CollisionIndex n → ℝ,
            ContDiffAt ℝ ∞ (fluxPathNonlinearRemainder κ hκ J (sonicFluxPath n m)) W ∧
            ‖fluxPathNonlinearRemainder κ hκ J (sonicFluxPath n m) W‖ ≤ C * ‖W‖ ^ 2 ∧
            ‖fderiv ℝ (fluxPathNonlinearRemainder κ hκ J (sonicFluxPath n m)) W‖ ≤ C * ‖W‖ ∧
            ‖fderiv ℝ (fderiv ℝ (fluxPathNonlinearRemainder κ hκ J (sonicFluxPath n m))) W‖ ≤ C := by
  let m₀ : SonicParameter := ⟨upstreamSpeed n 1, (upstreamSpeed_sonic n).1⟩
  let A₀ := sonicFluxPath n m₀.val
  obtain ⟨ρ, hρ, C, hC, hb, _, hLip, hTaylor, _⟩ := fluxChartLocalTaylorBounds
    (isOpen_fluxPathGaussianDomain n κ) hA₀ (contDiffAt_fullFluxPathMomentOperator hκ (fun _ => 0) hA₀)
  have hn : ∀ᶠ m : SonicParameter in 𝓝 m₀, sonicFluxPath n m.val ∈ ball A₀ (ρ / 2) :=
    (continuous_sonicFluxPath n).continuousAt.eventually (ball_mem_nhds A₀ (half_pos hρ))
  obtain ⟨δ, hδ, hmδ⟩ := sonic_eventually_closed_interval m₀ _ hn
  refine ⟨δ, ρ / 2, C, hδ, half_pos hρ, hC, fun m hm => ?_⟩
  obtain ⟨_, hmA⟩ := hmδ m hm
  let A := sonicFluxPath n m
  have hdist : ‖A - A₀‖ < ρ / 2 := by simpa only [mem_ball, dist_eq_norm] using hmA
  have hAb : A ∈ ball A₀ ρ := by rw [mem_ball, dist_eq_norm]; linarith
  have hAW (W : FluxPath) (hW : ‖W‖ < ρ / 2) : A + W ∈ ball A₀ ρ := by
    rw [mem_ball, dist_eq_norm]
    have he : A + W - A₀ = (A - A₀) + W := by abel
    rw [he]
    exact (norm_add_le _ _).trans_lt (by linarith)
  refine ⟨hb hAb, fun W hW => ⟨hb (hAW W hW), fun J => ?_⟩⟩
  have hder (V : FluxPath) (hV : ‖V‖ < ρ / 2) :
      fderiv ℝ (fluxPathNonlinearRemainder κ hκ J A) V =
        fderiv ℝ (fullFluxPathMomentOperator κ hκ (fun _ => 0)) (A + V) -
          fderiv ℝ (fullFluxPathMomentOperator κ hκ (fun _ => 0)) A := by
    rw [(hasFDerivAt_fluxPathNonlinearRemainder hκ J A (hb (hAW V hV))).fderiv,
      fderiv_fullFluxPathMomentOperator_flux_independent hκ J,
      fderiv_fullFluxPathMomentOperator_flux_independent hκ J]
  refine ⟨contDiffAt_fluxPathNonlinearRemainder hκ J A W (hb (hAW W hW)), ?_, ?_, ?_⟩
  · rw [fluxPathNonlinearRemainder_flux_independent hκ J]
    simpa only [add_sub_cancel_left, fluxPathNonlinearRemainder] using hTaylor (A + W) (hAW W hW) A hAb
  · rw [hder W hW]
    simpa only [add_sub_cancel_left] using hLip (A + W) (hAW W hW) A hAb
  · have hDLip : LipschitzOnWith ⟨C, hC.le⟩ (fderiv ℝ (fluxPathNonlinearRemainder κ hκ J A)) (ball 0 (ρ / 2)) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro V hV T hT
      have hV' : ‖V‖ < ρ / 2 := by simpa only [mem_ball, dist_zero_right] using hV
      have hT' : ‖T‖ < ρ / 2 := by simpa only [mem_ball, dist_zero_right] using hT
      rw [dist_eq_norm, dist_eq_norm]
      change ‖fderiv ℝ (fluxPathNonlinearRemainder κ hκ J A) V -
        fderiv ℝ (fluxPathNonlinearRemainder κ hκ J A) T‖ ≤ C * ‖V - T‖
      rw [hder V hV', hder T hT']
      have he {X Y Z : FluxPath →L[ℝ] CollisionMomentPaths n} : (X - Z) - (Y - Z) = X - Y := by abel
      rw [he]
      simpa only [add_sub_add_left_eq_sub] using hLip (A + V) (hAW V hV') (A + T) (hAW T hT')
    exact norm_fderiv_le_of_lipschitzOn (E := FluxPath)
      (F := FluxPath →L[ℝ] CollisionMomentPaths n) ℝ
      (f := fderiv ℝ (fluxPathNonlinearRemainder κ hκ J A))
      (isOpen_ball.mem_nhds (by simpa only [mem_ball, dist_zero_right] using hW)) hDLip

end BGK

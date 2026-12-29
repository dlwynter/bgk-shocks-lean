module

public import BGK.SonicNonlinearUniform
public import BGK.SlaveScaleConstants

/-! # Actual nonlinear BGK slave construction on a uniform sonic interval -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology ContDiff BoundedContinuousFunction

def sonicForcingPath (n : ℕ) (m : ℝ) : CollisionMomentPaths n :=
  sonicEnergyCoefficient n m • collisionEnergyPath n

theorem continuous_sonicForcingPath (n : ℕ) :
    Continuous (fun m : SonicParameter => sonicForcingPath n m.val) := by
  unfold sonicForcingPath sonicEnergyCoefficient
  exact (((continuous_const.mul (continuous_subtype_val.pow 3)).div_const 2)).smul continuous_const

/-- For every fixed center bound, the actual nonlinear noncenter equation
has a unique solution in a quadratic amplitude ball. The Gaussian chart,
inverse bound, remainder estimates and contraction smallness are all proved.
The spatial path `w` is arbitrary bounded continuous; no symmetry or
longitudinal restriction is imposed on the collision output operator. -/
theorem exists_uniform_scaled_BGK_slave (n : ℕ) {M : ℝ} (hM : 0 < M) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ, ∃ δ a₀ R : ℝ, 0 < δ ∧ 0 < a₀ ∧ 0 < R ∧
      ∀ m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ), ∃ hm : 0 < m,
        sonicFluxPath n m ∈ FluxPathGaussianDomain n κ ∧
        ∀ a : ℝ, 0 ≤ a → a ≤ a₀ → ∀ w : ScalarPath, ‖w‖ ≤ M →
          (∀ Z : NoncenterPath, ‖Z‖ ≤ R * a ^ 2 →
            sonicFluxPath n m + (a • w, Z) ∈ FluxPathGaussianDomain n κ) ∧
          (∀ Z : NoncenterPath, ‖Z‖ ≤ R * a ^ 2 →
            ‖sonicSlaveSolverL (n := n) hm‖ *
              ‖fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)) (a • w, Z)‖ ≤ 1 / 2) ∧
          ∃! Z : NoncenterPath, ‖Z‖ ≤ R * a ^ 2 ∧
            Z = -sonicSlaveSolverL (n := n) hm
              (a ^ 2 • sonicForcingPath n m +
                fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m) (a • w, Z)) := by
  let m₀ : SonicParameter := ⟨upstreamSpeed n 1, (upstreamSpeed_sonic n).1⟩
  obtain ⟨κ, hκ, δ₀, r, C, hδ₀, hr, hC, hN⟩ := exists_sonic_uniform_nonlinear_bounds n
  obtain ⟨B, hB, hS⟩ := sonicSlaveSolverL_eventually_bounded n m₀
  let E := ‖sonicForcingPath n m₀.val‖ + 1
  have hE : 0 < E := by dsimp [E]; positivity
  have he : ∀ᶠ s : SonicParameter in 𝓝 m₀, ‖sonicForcingPath n s.val‖ ≤ E := by
    have hh := ((continuous_sonicForcingPath n).norm.continuousAt).eventually
      (gt_mem_nhds (show ‖sonicForcingPath n m₀.val‖ < E by dsimp [E]; linarith))
    exact hh.mono fun s hs => hs.le
  obtain ⟨δ₁, hδ₁, hI⟩ := sonic_eventually_closed_interval m₀ _ (hS.and he)
  obtain ⟨R, a₀, hR, ha₀, hscale⟩ := exists_slave_scale_constants hr hB hC hE hM
  refine ⟨κ, hκ, min δ₀ δ₁, a₀, R, lt_min hδ₀ hδ₁, ha₀, hR, fun m hm => ?_⟩
  have hm₀ : m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ₀) :=
    ⟨hm.1, hm.2.trans (add_le_add le_rfl (min_le_left δ₀ δ₁))⟩
  have hm₁ : m ∈ Icc m₀.val (m₀.val + δ₁) :=
    ⟨hm.1, hm.2.trans (add_le_add le_rfl (min_le_right δ₀ δ₁))⟩
  obtain ⟨hm', hSm, hEm⟩ := hI m hm₁
  obtain ⟨hAm, hNm⟩ := hN m hm₀
  refine ⟨hm', hAm, fun a ha haa₀ w hw => ?_⟩
  obtain ⟨hρr, hRρ, hball, hcontract⟩ := hscale a ha haa₀
  have hα : ‖a • w‖ ≤ (M + 1) * a := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    have hh := mul_le_mul_of_nonneg_left hw ha
    nlinarith
  have hW (Z : NoncenterPath) (hZ : ‖Z‖ ≤ R * a ^ 2) : ‖(a • w, Z)‖ < r :=
    (show ‖(a • w, Z)‖ ≤ (M + 1) * a from max_le hα (hZ.trans hRρ)).trans_lt hρr
  refine ⟨fun Z hZ => (hNm _ (hW Z hZ)).1, ?_, ?_⟩
  · intro Z hZ
    have hD := ((hNm _ (hW Z hZ)).2 (shockCollisionFlux n m)).2.2
    have hDρ : ‖fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)) (a • w, Z)‖ ≤
        C * ((M + 1) * a) := hD.trans (mul_le_mul_of_nonneg_left (max_le hα (hZ.trans hRρ)) hC.le)
    exact (mul_le_mul hSm hDρ (norm_nonneg
      (fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)) (a • w, Z))) hB.le).trans hcontract
  · apply exists_unique_quadratic_slave (sonicSlaveSolverL (n := n) hm')
      (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m))
      (a ^ 2 • sonicForcingPath n m) (a • w)
      (r := r) (ρ := (M + 1) * a) (R := R * a ^ 2) (B := B) (C := C) (b₀ := E * a ^ 2)
      (by positivity) (by positivity) hB.le hC.le hρr hRρ hα hSm
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg a)]
      nlinarith [mul_le_mul_of_nonneg_left hEm (sq_nonneg a)]
    · intro W hW
      obtain ⟨hD, hQ, hD₁⟩ := (hNm W hW).2 (shockCollisionFlux n m)
      exact ⟨hD.differentiableAt (by simp), hQ, hD₁⟩
    · exact hball
    · exact hcontract

end BGK

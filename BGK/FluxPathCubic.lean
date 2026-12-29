module

public import BGK.FluxPathRemainder
public import BGK.QuadraticTaylorDerivative

/-! # Cubic nonlinear remainder of the actual BGK moment equation

The quadratic Taylor polynomial is removed from the actual flux-coordinate
moment map. Its remainder and derivative satisfy cubic and quadratic bounds,
respectively. After the weak-amplitude rescaling, its size and Lipschitz
constant are proportional to the amplitude. These estimates use the supremum
norm on paths; no identification with the scalar reduced equation is asserted.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK
open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction

def fluxPathCubicRemainder {n : ℕ} (κ : ℝ) (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) (A W : FluxPath) : CollisionMomentPaths n :=
  fluxPathNonlinearRemainder κ hκ J A W -
    (1 / 2 : ℝ) • (fderiv ℝ (fderiv ℝ (fullFluxPathMomentOperator κ hκ J)) A W W)

@[simp] theorem fluxPathCubicRemainder_zero {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) (A : FluxPath) :
    fluxPathCubicRemainder κ hκ J A 0 = 0 := by
  simp [fluxPathCubicRemainder, fluxPathNonlinearRemainder_zero]

theorem hasFDerivAt_fluxPathCubicRemainder {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) {A W : FluxPath}
    (hA : A ∈ FluxPathGaussianDomain n κ) (hW : A + W ∈ FluxPathGaussianDomain n κ) :
    HasFDerivAt (fluxPathCubicRemainder κ hκ J A)
      (fderiv ℝ (fullFluxPathMomentOperator κ hκ J) (A + W) -
        fderiv ℝ (fullFluxPathMomentOperator κ hκ J) A -
        fderiv ℝ (fderiv ℝ (fullFluxPathMomentOperator κ hκ J)) A W) W :=
  (hasFDerivAt_fluxPathNonlinearRemainder hκ J A hW).sub
    (hasFDerivAt_quadraticTaylorTerm
      (contDiffAt_fullFluxPathMomentOperator hκ J hA) W)

/-- The actual cubic BGK remainder has the estimates required to make its
weak-amplitude rescaling small. All constants come from the actual moment map. -/
theorem exists_fluxPathCubicRemainder_bounds {n : ℕ} {A : FluxPath}
    (hA : A ∈ FluxPathDomain) (J : CollisionIndex n → ℝ) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ, ∃ r > 0, ∃ C > 0,
      (∀ W : FluxPath, ‖W‖ < r → A + W ∈ FluxPathGaussianDomain n κ) ∧
      (∀ W : FluxPath, ‖W‖ < r →
        ‖fluxPathCubicRemainder κ hκ J A W‖ ≤ C * ‖W‖ ^ 3) ∧
      (∀ W : FluxPath, ‖W‖ < r →
        ‖fderiv ℝ (fluxPathCubicRemainder κ hκ J A) W‖ ≤ C * ‖W‖ ^ 2) ∧
      (∀ ρ : ℝ, 0 ≤ ρ → ρ < r → ∀ W V : FluxPath, ‖W‖ ≤ ρ → ‖V‖ ≤ ρ →
        ‖fluxPathCubicRemainder κ hκ J A W - fluxPathCubicRemainder κ hκ J A V‖ ≤
          C * ρ ^ 2 * ‖W - V‖) := by
  obtain ⟨κ, hκ, hN⟩ := physicalNaturalPath_exists_interior
    (fluxPhysicalComponents_mem (n := n) hA)
  have hAG : A ∈ FluxPathGaussianDomain n κ := ⟨hA, hN⟩
  let F := fullFluxPathMomentOperator κ hκ J
  have hF : ContDiffAt ℝ ∞ F A := contDiffAt_fullFluxPathMomentOperator hκ J hAG
  have hs := isOpen_fluxPathGaussianDomain n κ
  obtain ⟨r₁, hr₁, C₁, hC₁, hb₁, hcubic⟩ := fluxChartLocalCubicBound hs hAG hF
  have hDF : ContDiffAt ℝ ∞ (fderiv ℝ F) A := hF.fderiv_right (by simp)
  obtain ⟨r₂, hr₂, C₂, hC₂, _, _, _, hTaylor, _⟩ := fluxChartLocalTaylorBounds hs hAG hDF
  let r := min r₁ r₂
  let C := max C₁ C₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hC : 0 < C := hC₁.trans_le (le_max_left _ _)
  have hdom (W : FluxPath) (hW : ‖W‖ < r) : A + W ∈ FluxPathGaussianDomain n κ := by
    apply hb₁
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hW.trans_le (min_le_left _ _)
  have hder (W : FluxPath) (hW : ‖W‖ < r) :
      ‖fderiv ℝ (fluxPathCubicRemainder κ hκ J A) W‖ ≤ C * ‖W‖ ^ 2 := by
    rw [(hasFDerivAt_fluxPathCubicRemainder hκ J hAG (hdom W hW)).fderiv]
    have hb : A + W ∈ Metric.ball A r₂ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hW.trans_le (min_le_right _ _)
    have ht := hTaylor (A + W) hb A (Metric.mem_ball_self hr₂)
    simp only [add_sub_cancel_left] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  refine ⟨κ, hκ, r, hr, C, hC, hdom, ?_, hder, ?_⟩
  · intro W hW
    exact (hcubic W (hW.trans_le (min_le_left _ _))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg _) _))
  · intro ρ hρ hρr W V hW hV
    have hd (U : FluxPath) (hU : U ∈ Metric.closedBall 0 ρ) :
        DifferentiableAt ℝ (fluxPathCubicRemainder κ hκ J A) U := by
      have hu : ‖U‖ ≤ ρ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hU
      exact (hasFDerivAt_fluxPathCubicRemainder hκ J hAG (hdom U (hu.trans_lt hρr))).differentiableAt
    have hb (U : FluxPath) (hU : U ∈ Metric.closedBall 0 ρ) :
        ‖fderiv ℝ (fluxPathCubicRemainder κ hκ J A) U‖ ≤ C * ρ ^ 2 := by
      have hu : ‖U‖ ≤ ρ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hU
      exact (hder U (hu.trans_lt hρr)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) hC.le)
    exact (convex_closedBall (0 : FluxPath) ρ).norm_image_sub_le_of_norm_fderiv_le hd hb
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hV)
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hW)

/-- The cubic remainder after the amplitude rescaling of the shock equation. -/
def scaledFluxPathCubicRemainder {n : ℕ} (κ : ℝ) (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) (A : FluxPath) (ε : ℝ) (W : FluxPath) :
    CollisionMomentPaths n :=
  (ε ^ 2)⁻¹ • fluxPathCubicRemainder κ hκ J A (ε • W)

theorem exists_scaledFluxPathCubicRemainder_bounds {n : ℕ} {A : FluxPath}
    (hA : A ∈ FluxPathDomain) (J : CollisionIndex n → ℝ) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ, ∃ r > 0, ∃ C > 0,
      ∀ ε ρ : ℝ, 0 < ε → 0 ≤ ρ → ε * ρ < r →
        (∀ W : FluxPath, ‖W‖ ≤ ρ → A + ε • W ∈ FluxPathGaussianDomain n κ) ∧
        (∀ W : FluxPath, ‖W‖ ≤ ρ →
          ‖scaledFluxPathCubicRemainder κ hκ J A ε W‖ ≤ C * ε * ρ ^ 3) ∧
        (∀ W V : FluxPath, ‖W‖ ≤ ρ → ‖V‖ ≤ ρ →
          ‖scaledFluxPathCubicRemainder κ hκ J A ε W -
            scaledFluxPathCubicRemainder κ hκ J A ε V‖ ≤ C * ε * ρ ^ 2 * ‖W - V‖) := by
  obtain ⟨κ, hκ, r, hr, C, hC, hdom, hsize, _, hlip⟩ :=
    exists_fluxPathCubicRemainder_bounds hA J
  refine ⟨κ, hκ, r, hr, C, hC, ?_⟩
  intro ε ρ hε hρ hsmall
  have hnorm (W : FluxPath) : ‖ε • W‖ = ε * ‖W‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
  have hsmallW (W : FluxPath) (hW : ‖W‖ ≤ ρ) : ‖ε • W‖ < r := by
    rw [hnorm]
    exact (mul_le_mul_of_nonneg_left hW hε.le).trans_lt hsmall
  have hscale : ‖(ε ^ 2)⁻¹‖ = (ε ^ 2)⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hε))]
  refine ⟨fun W hW => hdom _ (hsmallW W hW), ?_, ?_⟩
  · intro W hW
    rw [scaledFluxPathCubicRemainder, norm_smul, hscale]
    calc
      _ ≤ (ε ^ 2)⁻¹ * (C * ‖ε • W‖ ^ 3) :=
        mul_le_mul_of_nonneg_left (hsize _ (hsmallW W hW)) (inv_nonneg.mpr (sq_nonneg ε))
      _ ≤ (ε ^ 2)⁻¹ * (C * (ε * ρ) ^ 3) := by
        gcongr
        rw [hnorm]
        exact mul_le_mul_of_nonneg_left hW hε.le
      _ = C * ε * ρ ^ 3 := by field_simp
  · intro W V hW hV
    unfold scaledFluxPathCubicRemainder
    have he : (ε ^ 2)⁻¹ • fluxPathCubicRemainder κ hκ J A (ε • W) -
        (ε ^ 2)⁻¹ • fluxPathCubicRemainder κ hκ J A (ε • V) =
        (ε ^ 2)⁻¹ • (fluxPathCubicRemainder κ hκ J A (ε • W) -
          fluxPathCubicRemainder κ hκ J A (ε • V)) :=
      (smul_sub ((ε ^ 2)⁻¹ : ℝ) (fluxPathCubicRemainder κ hκ J A (ε • W))
        (fluxPathCubicRemainder κ hκ J A (ε • V))).symm
    rw [he, norm_smul, hscale]
    have hw : ‖ε • W‖ ≤ ε * ρ := by rw [hnorm]; exact mul_le_mul_of_nonneg_left hW hε.le
    have hv : ‖ε • V‖ ≤ ε * ρ := by rw [hnorm]; exact mul_le_mul_of_nonneg_left hV hε.le
    calc
      _ ≤ (ε ^ 2)⁻¹ * (C * (ε * ρ) ^ 2 * ‖ε • W - ε • V‖) :=
        mul_le_mul_of_nonneg_left (hlip (ε * ρ) (mul_nonneg hε.le hρ) hsmall _ _ hw hv)
          (inv_nonneg.mpr (sq_nonneg ε))
      _ = C * ε * ρ ^ 2 * ‖W - V‖ := by
        have heWV : ε • W - ε • V = ε • (W - V) := (smul_sub ε W V).symm
        rw [heWV, hnorm]
        field_simp

end BGK

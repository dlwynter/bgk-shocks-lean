module

public import BGK.SonicZeroRegularity

/-! # Uniform bounded spatial derivatives of every admissible weak shock -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology BoundedContinuousFunction
attribute [local irreducible] sonicSlaveSolverL fluxSonicPhysicalInverseL

theorem sonicFullSolverL_eventually_bounded (n : ℕ) (m : SonicParameter) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : SonicParameter in 𝓝 m, ‖sonicFullSolverL (n := n) s.property‖ ≤ C := by
  obtain ⟨C₀, hC₀, hb⟩ := fluxSonicInverseConvolution_eventually_bounded n m
  let C₁ := (‖fluxRealPartPathL‖ * ‖complexifyFluxPathL‖) * ‖longitudinalMomentPathL n‖
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  refine ⟨C₁ * C₀ + 1, by positivity, ?_⟩
  filter_upwards [hb] with s hs
  have hI := ContinuousLinearMap.opNorm_comp_le (fluxSonicPhysicalInverseL (n := n) s.property) (longitudinalMomentPathL n)
  have hB := fluxSonicPhysicalInverseL_norm_bound (n := n) s.property
  have hh : ‖sonicFullSolverL (n := n) s.property‖ ≤ C₁ * C₀ := by
    calc
      _ ≤ ‖fluxSonicPhysicalInverseL (n := n) s.property‖ * ‖longitudinalMomentPathL n‖ := hI
      _ ≤ (‖fluxRealPartPathL‖ * ‖complexifyFluxPathL‖ * C₀) * ‖longitudinalMomentPathL n‖ := by
        gcongr
        exact hB.trans (mul_le_mul_of_nonneg_left hs (by positivity))
      _ = _ := by dsimp only [C₁]; ring
  linarith

attribute [local irreducible] sonicFullSolverL

theorem norm_sonic_zero_derivative_le {n : ℕ} {κ m B C A : ℝ}
    (hκ : 0 < κ) (hm : 0 < m) (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ)
    (W W' : FluxPath) (hB : 0 ≤ B) (hC : 0 ≤ C) (hcoef : 0 ≤ A)
    (hS : ‖sonicFullSolverL (n := n) hm‖ ≤ B) (hb : ‖sonicForcingPath n m‖ ≤ A)
    (hN : ‖fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m) W‖ ≤ C * ‖W‖ ^ 2)
    (hDN : ‖fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)) W‖ ≤ C * ‖W‖)
    (hz : fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m) (sonicFluxPath n m + W) = 0)
    (hd : W' - sonicSignedSolverL hm
      (fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)) W W') =
        (transportPathL (-1) W.1 - W.1, 0))
    (hsmall : B * C * ‖W‖ ≤ 1 / 2) :
    ‖W'‖ ≤ (2 * B * (A + C)) * (amplitude (gasDimension n) m ^ 2 + ‖W‖ ^ 2) := by
  let a := amplitude (gasDimension n) m
  let N := fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)
  let g := a ^ 2 • sonicForcingPath n m + N W
  let S := sonicSignedSolverL (n := n) hm
  have hg : ‖g‖ ≤ a ^ 2 * A + C * ‖W‖ ^ 2 := by
    apply (norm_add_le _ _).trans
    apply add_le_add _ hN
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg a)]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg a)
  have hcenter := sonicCenterSolverL_equation hκ hm hA W
  rw [hz, map_zero] at hcenter
  have hr : transportPathL (-1) W.1 - W.1 = -sonicCenterSolverL hm g :=
    add_eq_zero_iff_eq_neg.mp hcenter.symm
  have hrb : ‖(transportPathL (-1) W.1 - W.1, (0 : NoncenterPath))‖ ≤
      B * (a ^ 2 * A + C * ‖W‖ ^ 2) := by
    rw [hr]
    simp only [Prod.norm_def, norm_neg, norm_zero, max_eq_left (norm_nonneg _)]
    calc
      ‖sonicCenterSolverL hm g‖ ≤ ‖sonicFullSolverL hm g‖ := le_max_left _ _
      _ ≤ B * ‖g‖ := ((sonicFullSolverL hm).le_opNorm g).trans
        (mul_le_mul_of_nonneg_right hS (norm_nonneg g))
      _ ≤ _ := mul_le_mul_of_nonneg_left hg hB
  have hSb : ‖S‖ ≤ B := (norm_sonicSignedSolverL_le hm).trans hS
  have hlin : ‖S (fderiv ℝ N W W')‖ ≤ B * C * ‖W‖ * ‖W'‖ := by
    calc
      _ ≤ ‖S‖ * ‖fderiv ℝ N W W'‖ := S.le_opNorm _
      _ ≤ B * (‖fderiv ℝ N W‖ * ‖W'‖) :=
        mul_le_mul hSb ((fderiv ℝ N W).le_opNorm W') (norm_nonneg _) hB
      _ ≤ B * ((C * ‖W‖) * ‖W'‖) := by gcongr
      _ = _ := by ring
  have he : W' = S (fderiv ℝ N W W') + (transportPathL (-1) W.1 - W.1, 0) := by
    rw [← hd]
    abel
  have hbound : ‖W'‖ ≤ B * C * ‖W‖ * ‖W'‖ + B * (a ^ 2 * A + C * ‖W‖ ^ 2) := by
    calc
      _ ≤ ‖S (fderiv ℝ N W W')‖ + ‖(transportPathL (-1) W.1 - W.1, (0 : NoncenterPath))‖ := by
        conv_lhs => rw [he]
        exact norm_add_le _ _
      _ ≤ _ := add_le_add hlin hrb
  have ha := mul_le_mul_of_nonneg_right hsmall (norm_nonneg W')
  have h1 := mul_nonneg hB (mul_nonneg hC (sq_nonneg a))
  have h2 := mul_nonneg hB (mul_nonneg hcoef (sq_nonneg ‖W‖))
  change ‖W'‖ ≤ 2 * B * (A + C) * (a ^ 2 + ‖W‖ ^ 2)
  nlinarith

/-- Every admissible weak-shock moment path has a bounded, uniformly
continuous spatial derivative, with a common quantitative rough bound.
No differentiability, Gaussian-domain or proximity hypotheses are added. -/
theorem exists_uniform_weak_rough_derivative_bound (n : ℕ) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
      ∀ Ma : ℝ, 1 < Ma → Ma < 1 + δ → ∀ p : CompactMaxwellianPath n,
        p.IsShockMomentPath Ma →
        let W := p.captureFluxPath - sonicFluxPath n (upstreamSpeed n Ma)
        ∃ W' : FluxPath,
          HasDerivAt (fun s => fluxTranslateL s W) W' 0 ∧ FluxUniformContinuous W' ∧
          (∀ x, HasDerivAt (fun y => fluxEvaluationL y W) (fluxEvaluationL x W') x) ∧
          ‖W'‖ ≤ K * (amplitude (gasDimension n) (upstreamSpeed n Ma) ^ 2 + ‖W‖ ^ 2) := by
  let m₀ : SonicParameter := ⟨upstreamSpeed n 1, (upstreamSpeed_sonic n).1⟩
  obtain ⟨κ, hκ, δ₀, r, C, hδ₀, hr, hC, hN⟩ := exists_sonic_uniform_nonlinear_bounds n
  obtain ⟨B, hB, hS⟩ := sonicFullSolverL_eventually_bounded n m₀
  let A := ‖sonicForcingPath n m₀.val‖ + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have he : ∀ᶠ s : SonicParameter in 𝓝 m₀, ‖sonicForcingPath n s.val‖ ≤ A := by
    exact (((continuous_sonicForcingPath n).norm.continuousAt).eventually
      (gt_mem_nhds (show ‖sonicForcingPath n m₀.val‖ < A by dsimp [A]; linarith))).mono (fun _ h => h.le)
  obtain ⟨δ₁, hδ₁, hI⟩ := sonic_eventually_closed_interval m₀ _ (hS.and he)
  let e := min r ((1 / 2) / (B * C))
  have hepos : 0 < e := lt_min hr (by positivity)
  obtain ⟨δs, hδs, hs⟩ := exists_uniform_weak_flux_path_smallness n hepos
  refine ⟨min δs (min δ₀ δ₁ / m₀.val), 2 * B * (A + C),
    lt_min hδs (div_pos (lt_min hδ₀ hδ₁) m₀.property), by positivity, fun Ma hMa hMδ p hp => ?_⟩
  let m := upstreamSpeed n Ma
  let W := p.captureFluxPath - sonicFluxPath n m
  have hW : ‖W‖ < e := hs Ma hMa (hMδ.trans_le (add_le_add le_rfl (min_le_left _ _))) p hp
  have hmδ : m ∈ Icc m₀.val (m₀.val + min δ₀ δ₁) :=
    upstreamSpeed_mem_sonic_interval hMa.le (hMδ.le.trans (add_le_add le_rfl (min_le_right _ _)))
  have hmδ₀ : m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ₀) :=
    ⟨hmδ.1, hmδ.2.trans (add_le_add le_rfl (min_le_left _ _))⟩
  have hmδ₁ : m ∈ Icc m₀.val (m₀.val + δ₁) :=
    ⟨hmδ.1, hmδ.2.trans (add_le_add le_rfl (min_le_right _ _))⟩
  obtain ⟨hm, hSm, hAm⟩ := hI m hmδ₁
  obtain ⟨hbase, hn⟩ := hN m hmδ₀
  obtain ⟨hdomain, hrem⟩ := hn W (hW.trans_le (min_le_left _ _))
  have hfull : fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m) (sonicFluxPath n m + W) = 0 := by
    have hw : sonicFluxPath n m + W = p.captureFluxPath := by dsimp [W]; abel
    rw [hw] at hdomain ⊢
    exact p.captureFluxPath_momentOperator_zero hp hMa hκ hdomain
  have hsmall : B * C * ‖W‖ ≤ 1 / 2 := by
    have hh := (lt_div_iff₀ (mul_pos hB hC)).mp (hW.trans_le (min_le_right _ _))
    nlinarith
  have hSsigned : ‖sonicSignedSolverL (n := n) hm‖ ≤ B := (norm_sonicSignedSolverL_le hm).trans hSm
  have hsmall' : ‖sonicSignedSolverL (n := n) hm‖ *
      ‖fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)) W‖ < 1 := by
    calc
      _ ≤ B * (C * ‖W‖) := mul_le_mul hSsigned (hrem _).2.2
        (ContinuousLinearMap.opNorm_nonneg _) hB.le
      _ < 1 := by nlinarith
  obtain ⟨W', hd, hu, hx, heq⟩ := exists_deriv_of_small_sonic_zero hκ hm hbase W hdomain
    (hp.captureDeviation_uniformContinuous hMa) hfull hsmall'
  exact ⟨W', hd, hu, hx, norm_sonic_zero_derivative_le hκ hm hbase W W'
    hB.le hC.le hA.le hSm hAm (hrem _).2.1 (hrem _).2.2 hfull heq hsmall⟩

end BGK

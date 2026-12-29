module

public import BGK.SonicLinearRegularity

/-! # C₀¹ regularity of all actual weak-shock kernel vectors

The sonic band, small Taylor derivative and background spatial regularity
are supplied by the proved weak-profile bounds. The kernel direction is
assumed only continuous and vanishing at both ends.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology BoundedContinuousFunction
attribute [local irreducible] sonicSlaveSolverL fluxSonicPhysicalInverseL sonicFullSolverL

/-- Uniformly near Mach one, every decaying continuous kernel vector of
the actual longitudinal BGK derivative has a decaying continuous derivative.
No profile smallness, Gaussian band, or regularity hypotheses are added. -/
theorem exists_uniform_weak_linearized_kernel_regularity (n : ℕ) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ, ∃ δ : ℝ, 0 < δ ∧
      ∀ Ma : ℝ, 1 < Ma → Ma < 1 + δ → ∀ p : CompactMaxwellianPath n,
        p.IsShockMomentPath Ma → p.captureFluxPath ∈ FluxPathGaussianDomain n κ ∧
        ∀ V : FluxPath, FluxZeroEnds V →
          longitudinalMomentPathL n
            (fderiv ℝ (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n (upstreamSpeed n Ma)))
              p.captureFluxPath V) = 0 →
          ∃ V' : FluxPath, HasDerivAt (fun s => fluxTranslateL s V) V' 0 ∧ FluxZeroEnds V' ∧
            (∀ x, HasDerivAt (fun y => fluxEvaluationL y V) (fluxEvaluationL x V') x) := by
  let m₀ : SonicParameter := ⟨upstreamSpeed n 1, (upstreamSpeed_sonic n).1⟩
  obtain ⟨κ, hκ, δ₀, r, C, hδ₀, hr, hC, hN⟩ := exists_sonic_uniform_nonlinear_bounds n
  obtain ⟨B, hB, hS⟩ := sonicFullSolverL_eventually_bounded n m₀
  obtain ⟨δ₁, hδ₁, hI⟩ := sonic_eventually_closed_interval m₀ _ hS
  let e := min r ((1 / 2) / (B * C))
  have hepos : 0 < e := lt_min hr (by positivity)
  obtain ⟨δs, hδs, hs⟩ := exists_uniform_weak_flux_path_smallness n hepos
  refine ⟨κ, hκ, min δs (min δ₀ δ₁ / m₀.val),
    lt_min hδs (div_pos (lt_min hδ₀ hδ₁) m₀.property), fun Ma hMa hMδ p hp => ?_⟩
  let m := upstreamSpeed n Ma
  let W := p.captureFluxPath - sonicFluxPath n m
  have hW : ‖W‖ < e := hs Ma hMa (hMδ.trans_le (add_le_add le_rfl (min_le_left _ _))) p hp
  have hmδ : m ∈ Icc m₀.val (m₀.val + min δ₀ δ₁) :=
    upstreamSpeed_mem_sonic_interval hMa.le (hMδ.le.trans (add_le_add le_rfl (min_le_right _ _)))
  have hmδ₀ : m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ₀) :=
    ⟨hmδ.1, hmδ.2.trans (add_le_add le_rfl (min_le_left _ _))⟩
  have hmδ₁ : m ∈ Icc m₀.val (m₀.val + δ₁) :=
    ⟨hmδ.1, hmδ.2.trans (add_le_add le_rfl (min_le_right _ _))⟩
  obtain ⟨hm, hSm⟩ := hI m hmδ₁
  obtain ⟨hbase, hn⟩ := hN m hmδ₀
  obtain ⟨hdomain, hrem⟩ := hn W (hW.trans_le (min_le_left _ _))
  have hpath : sonicFluxPath n m + W = p.captureFluxPath := by dsimp [W]; abel
  have hfull : fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m) (sonicFluxPath n m + W) = 0 := by
    rw [hpath] at hdomain ⊢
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
  obtain ⟨W', hd, _, _, _⟩ := exists_deriv_of_small_sonic_zero hκ hm hbase W hdomain
    (hp.captureDeviation_uniformContinuous hMa) hfull hsmall'
  refine ⟨hpath ▸ hdomain, fun V hV hz => ?_⟩
  apply exists_deriv_of_small_sonic_linearized_zero hκ hm hbase hdomain hd hsmall' V hV
  simpa only [hpath] using hz

end BGK

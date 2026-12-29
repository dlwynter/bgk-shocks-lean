module

public import BGK.SonicRoughBurgers

/-! # Uniform approximate Burgers control before amplitude normalization -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology ContDiff BoundedContinuousFunction
attribute [local irreducible] sonicSlaveSolverL fluxSonicPhysicalInverseL sonicFullSolverL sonicCenterSolverL

theorem exists_sonic_uniform_rough_burgers_bound (n : ℕ) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ, ∃ δ r K : ℝ, 0 < δ ∧ 0 < r ∧ 0 < K ∧
      ∀ m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ),
        sonicFluxPath n m ∈ FluxPathGaussianDomain n κ ∧
        ∀ W W' : FluxPath, ‖W‖ < r → FluxUniformContinuous W → FluxUniformContinuous W' →
          HasDerivAt (fun s => fluxTranslateL s W) W' 0 →
          sonicFluxPath n m + W ∈ FluxPathGaussianDomain n κ ∧
          (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m) (sonicFluxPath n m + W) = 0 →
            ‖W'.1 + weakBurgersSpeed (gasDimension n) m •
              (BoundedContinuousFunction.const ℝ (amplitude (gasDimension n) m ^ 2) - W.1 * W.1)‖ ≤
              K * (‖W‖ * ‖W.2‖ + ‖W‖ * ‖W'‖)) := by
  let m₀ : SonicParameter := ⟨upstreamSpeed n 1, (upstreamSpeed_sonic n).1⟩
  obtain ⟨κ, hκ, δN, rN, C, hδN, hrN, hC, hN⟩ := exists_sonic_uniform_nonlinear_bounds n
  have hbase := (hN m₀.val ⟨le_rfl, by dsimp [m₀]; linarith⟩).1
  obtain ⟨δT, rT, T, hδT, hrT, hT, hTr⟩ := exists_uniform_sonicCenterTransportError_bounds n hκ hbase
  obtain ⟨δB, B, hδB, hB, hInv⟩ := exists_sonic_uniform_center_inverse n
  let E := |sonicEnergyCoefficient n m₀.val| + 1
  have hE : 0 < E := by dsimp [E]; positivity
  have hc : Continuous (fun s : SonicParameter => |sonicEnergyCoefficient n s.val|) := by
    unfold sonicEnergyCoefficient
    fun_prop
  have he : ∀ᶠ s : SonicParameter in 𝓝 m₀, |sonicEnergyCoefficient n s.val| ≤ E :=
    (hc.continuousAt.eventually (gt_mem_nhds (show |sonicEnergyCoefficient n m₀.val| < E by
      dsimp [E]; linarith))).mono (fun _ h => h.le)
  obtain ⟨δE, hδE, hEI⟩ := sonic_eventually_closed_interval m₀ _ he
  let K := 2 * E * B + B * T + B * C
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨κ, hκ, min δN (min δT (min δB δE)), min rN rT, K,
    lt_min hδN (lt_min hδT (lt_min hδB hδE)), lt_min hrN hrT, hK, fun m hm => ?_⟩
  have hmN : m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δN) :=
    ⟨hm.1, hm.2.trans (add_le_add le_rfl (min_le_left _ _))⟩
  have hmT : m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δT) :=
    ⟨hm.1, hm.2.trans (add_le_add le_rfl ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hmB : m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δB) :=
    ⟨hm.1, hm.2.trans (add_le_add le_rfl ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))⟩
  have hmE : m ∈ Icc m₀.val (m₀.val + δE) :=
    ⟨hm.1, hm.2.trans (add_le_add le_rfl ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))⟩
  obtain ⟨hm', hBN, hBE⟩ := hInv m hmB
  obtain ⟨hA, hNm⟩ := hN m hmN
  refine ⟨hA, fun W W' hW hu hu' hd => ?_⟩
  have hWn : ‖W‖ < rN := hW.trans_le (min_le_left _ _)
  obtain ⟨hAW, hNW⟩ := hNm W hWn
  have hα : ‖W.1‖ < rT := (norm_fst_le W).trans_lt (hW.trans_le (min_le_right _ _))
  have hdα (x : ℝ) : HasDerivAt W.1 (W'.1 x) x := (hasDerivAt_flux_of_orbit hd x).fst
  obtain ⟨_, htransport, _⟩ := (hTr m hmT).2 W.1 W'.1 hα hdα hu'.1
  have hNC : ‖fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m) W -
      fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m) (centerPathL W.1)‖ ≤
      C * ‖W‖ * ‖W.2‖ := by
    have hh := norm_sub_le_of_linear_fderiv_bound hC.le (norm_nonneg W) hWn
      (fun U hU => ⟨((hNm U hU).2 (shockCollisionFlux n m)).1.differentiableAt (by simp),
        ((hNm U hU).2 (shockCollisionFlux n m)).2.2⟩)
      (le_refl ‖W‖) (show ‖centerPathL W.1‖ ≤ ‖W‖ by rw [norm_centerPathL_apply]; exact norm_fst_le W)
    have heq : ‖W - centerPathL W.1‖ = ‖W.2‖ := by
      change ‖(W.1 - W.1, W.2 - 0)‖ = ‖W.2‖
      rw [sub_self, sub_zero, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg W.2)]
    simpa only [heq] using hh
  have hEn : ‖sonicCenterSolverL hm' (energyPathL n (W.1 * W.1)) -
      (weakDiffusion (gasDimension n) m)⁻¹ • (W.1 * W.1)‖ ≤ 2 * B * ‖W.1‖ * ‖W'.1‖ := by
    have hh := hBE 1 one_ne_zero (W.1 * W.1) (W'.1 * W.1 + W.1 * W'.1)
      (path_square_hasDerivAt W.1 W'.1 hdα)
    rw [sonicSlowCenterSolverL_one, abs_one, one_mul] at hh
    apply hh.trans
    calc
      _ ≤ B * (‖W'.1‖ * ‖W.1‖ + ‖W.1‖ * ‖W'.1‖) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) hB.le
      _ = _ := by ring
  refine ⟨hAW, fun hz => ?_⟩
  exact sonic_zero_burgers_error_bound hκ hm' W W' hB.le hC.le hT.le hE.le
    (hEI m hmE).2 (by simpa only [sonicSlowCenterSolverL_one] using hBN 1)
    (hNW _).2.2 hNC htransport hEn
    (sonic_zero_center_derivative_equation hκ hm' hA W W' hAW hu hd hz)

end BGK

module

public import BGK.SonicSlaveSmooth
public import BGK.ChosenSlaveSmooth

/-! # The unique actual BGK slave as a smooth map on the center ball -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set Metric
open scoped Topology ContDiff BoundedContinuousFunction NNReal

attribute [local irreducible] sonicSlaveSolverL fluxSonicPhysicalInverseL

def fluxCenterScaleL (a : ℝ) : FluxPath →L[ℝ] FluxPath :=
  (a • ContinuousLinearMap.id ℝ ScalarPath).prodMap (ContinuousLinearMap.id ℝ NoncenterPath)

@[simp] theorem fluxCenterScaleL_apply (a : ℝ) (W : FluxPath) :
    fluxCenterScaleL a W = (a • W.1, W.2) := rfl

theorem fluxCenterScaleL_norm_le {a : ℝ} (ha : |a| ≤ 1) : ‖fluxCenterScaleL a‖ ≤ 1 := by
  apply (fluxCenterScaleL a).opNorm_le_bound zero_le_one
  intro W
  rw [fluxCenterScaleL_apply, one_mul]
  change max ‖a • W.1‖ ‖W.2‖ ≤ max ‖W.1‖ ‖W.2‖
  rw [norm_smul, Real.norm_eq_abs]
  have hh : |a| * ‖W.1‖ ≤ ‖W.1‖ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ha (norm_nonneg W.1)
  exact max_le (hh.trans (le_max_left _ _)) (le_max_right _ _)

/-- For every fixed center bound, the actual unique BGK slave is a single
smooth map throughout the open center ball, with a uniform Lipschitz bound
on the closed ball. The source and target are the actual bounded path spaces. -/
theorem exists_uniform_BGK_slave_map (n : ℕ) {M : ℝ} (hM : 0 < M) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ, ∃ δ R : ℝ, 0 < δ ∧ 0 < R ∧
      ∀ m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ), ∃ hm : 0 < m,
        sonicFluxPath n m ∈ FluxPathGaussianDomain n κ ∧
        ∃ σ : ScalarPath → NoncenterPath,
          LipschitzOnWith 1 σ (closedBall 0 M) ∧
          (∀ w, ‖w‖ < M → ContDiffAt ℝ ∞ σ w) ∧
          ∀ w : ScalarPath, ‖w‖ ≤ M →
            ‖σ w‖ ≤ R * amplitude (gasDimension n) m ^ 2 ∧
            sonicFluxPath n m + (amplitude (gasDimension n) m • w, σ w) ∈ FluxPathGaussianDomain n κ ∧
            sonicSlaveSolverL (n := n) hm (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)
              (sonicFluxPath n m + (amplitude (gasDimension n) m • w, σ w))) = 0 ∧
            ∀ Z : NoncenterPath, ‖Z‖ ≤ R * amplitude (gasDimension n) m ^ 2 →
              sonicSlaveSolverL (n := n) hm (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)
                (sonicFluxPath n m + (amplitude (gasDimension n) m • w, Z))) = 0 → Z = σ w := by
  obtain ⟨κ, hκ, δ, R, hδ, hR, hs⟩ := exists_uniform_BGK_slave_with_linearization n hM
  refine ⟨κ, hκ, δ, R, hδ, hR, fun m hm => ?_⟩
  obtain ⟨hm', hA, hsolve⟩ := hs m hm
  let a := amplitude (gasDimension n) m
  let S := sonicSlaveSolverL (n := n) hm'
  let N := fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)
  let b := a ^ 2 • sonicForcingPath n m
  let G := fun u : ScalarPath × NoncenterPath => S (b + N (fluxCenterScaleL a u))
  have ha : |a| ≤ 1 := by
    rw [abs_of_nonneg (sonicAmplitude_nonneg_of_ge n hm.1)]
    have hy := downstream_volume_pos (gasDimension_ge_one n) hm'
    dsimp only [a, amplitude]
    linarith
  have hG : ∀ w Z, ‖w‖ ≤ M → ‖Z‖ ≤ R * a ^ 2 →
      ContDiffAt ℝ ∞ G (w, Z) ∧ ‖fderiv ℝ G (w, Z)‖ ≤ 1 / 2 := by
    intro w Z hw hZ
    obtain ⟨hdom, hsmall⟩ := (hsolve w hw).1 Z hZ
    have hN : ContDiffAt ℝ ∞ N (fluxCenterScaleL a (w, Z)) :=
      contDiffAt_fluxPathNonlinearRemainder hκ (shockCollisionFlux n m) (sonicFluxPath n m) _ hdom
    have hc : ContDiffAt ℝ ∞ G (w, Z) := S.contDiff.contDiffAt.comp (w, Z)
      (contDiffAt_const.add (hN.comp (w, Z) (fluxCenterScaleL a).contDiff.contDiffAt))
    have hd : HasFDerivAt G (S.comp ((fderiv ℝ N (fluxCenterScaleL a (w, Z))).comp (fluxCenterScaleL a))) (w, Z) :=
      S.hasFDerivAt.comp (w, Z)
        (((hN.differentiableAt (by simp)).hasFDerivAt.comp (w, Z) (fluxCenterScaleL a).hasFDerivAt).const_add b)
    refine ⟨hc, ?_⟩
    rw [hd.fderiv, ← ContinuousLinearMap.comp_assoc]
    calc
      _ ≤ ‖S.comp (fderiv ℝ N (fluxCenterScaleL a (w, Z)))‖ * ‖fluxCenterScaleL a‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖S‖ * ‖fderiv ℝ N (fluxCenterScaleL a (w, Z))‖) * 1 :=
        mul_le_mul (ContinuousLinearMap.opNorm_comp_le _ _) (fluxCenterScaleL_norm_le ha)
          (norm_nonneg (fluxCenterScaleL a))
          (mul_nonneg (norm_nonneg S) (norm_nonneg (fderiv ℝ N (fluxCenterScaleL a (w, Z)))))
      _ ≤ 1 / 2 := by simpa only [mul_one, S, N, a, fluxCenterScaleL_apply] using hsmall
  have hfixed : ∀ w, ‖w‖ ≤ M → ∃! Z : NoncenterPath, ‖Z‖ ≤ R * a ^ 2 ∧ Z = -G (w, Z) := by
    intro w hw
    obtain ⟨hpartial, Z, hZ, huniq⟩ := hsolve w hw
    refine ⟨Z, ⟨hZ.1, (sonicSlave_equation_iff hκ hm' hA _).mp hZ.2.2⟩, fun Y hY => ?_⟩
    exact huniq Y ⟨hY.1, (hpartial Y hY.1).1, (sonicSlave_equation_iff hκ hm' hA _).mpr hY.2⟩
  obtain ⟨σ, hσ, hLip, hSmooth⟩ := exists_smooth_chosen_slave G hG hfixed
  refine ⟨hm', hA, σ, hLip, hSmooth, fun w hw => ?_⟩
  have hsol := hσ w hw
  refine ⟨hsol.1, ((hsolve w hw).1 (σ w) hsol.1).1,
    (sonicSlave_equation_iff hκ hm' hA _).mpr hsol.2, fun Z hZ hEq => ?_⟩
  exact (hfixed w hw).unique ⟨hZ, (sonicSlave_equation_iff hκ hm' hA _).mp hEq⟩ hsol

end BGK

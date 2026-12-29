module

public import BGK.SonicReducedEquation

/-! # Uniform spatial slow error in the actual center-energy inverse -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

attribute [local irreducible] fluxSonicPhysicalInverseL
local instance (n : ℕ) : NormedAddCommGroup (CollisionMomentPaths n →L[ℝ] ScalarPath) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)

def energyFluxBCF (q : ScalarPath) : ℝ →ᵇ FluxState :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => (0, (0, q z)))
    (continuous_const.prodMk (continuous_const.prodMk q.continuous)) ‖q‖ (fun z => by
      simpa only [Prod.norm_def, norm_zero, max_self, max_eq_right (norm_nonneg (q z))] using q.norm_coe_le_norm z)

@[simp] theorem energyFluxBCF_apply (q : ScalarPath) (z : ℝ) : energyFluxBCF q z = (0, (0, q z)) := rfl

theorem energyFluxBCF_norm_le (q : ScalarPath) : ‖energyFluxBCF q‖ ≤ ‖q‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg q)).mpr
  intro z
  simpa only [energyFluxBCF_apply, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg (q z))] using q.norm_coe_le_norm z

theorem sonicSlowCenterSolverL_energy_apply {n : ℕ} {m a : ℝ} (hm : 0 < m) (ha : a ≠ 0)
    (q : ScalarPath) (z : ℝ) :
    sonicSlowCenterSolverL (n := n) hm a (energyPathL n q) z =
      (fluxRealOperatorL (fluxSonicInverseConvolution (n := n) hm).constant (energyFluxBCF q z) +
        ∫ t, fluxRealOperatorL ((fluxSonicInverseConvolution (n := n) hm).density t)
          (energyFluxBCF q (z - a * t))).1 := by
  change (fluxEvaluationL (a⁻¹ * z) (fluxSonicPhysicalInverseL (n := n) hm
    (longitudinalMomentPathL n (collisionScaleL n a (energyPathL n q))))).1 = _
  rw [fluxSonicPhysicalInverseL_convolution]
  have he (x : ℝ) : fluxEvaluationL x (longitudinalMomentPathL n (collisionScaleL n a (energyPathL n q))) =
      energyFluxBCF q (a * x) := by
    simp [fluxEvaluationL, longitudinalMomentPathL, collisionScaleL, energyPathL, collisionEnergyVector, energyFluxBCF_apply]
  simp only [he, ← mul_assoc a a⁻¹ z, mul_inv_cancel₀ ha, one_mul]
  congr 2
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    dsimp only
    rw [mul_sub, ← mul_assoc a a⁻¹ z, mul_inv_cancel₀ ha, one_mul]

theorem sonicSlowCenterSolverL_energy_error {n : ℕ} {m a : ℝ} (hm : 0 < m) (ha : a ≠ 0)
    (q q' : ScalarPath) (hd : ∀ x, HasDerivAt q (q' x) x) :
    ‖sonicSlowCenterSolverL (n := n) hm a (energyPathL n q) -
      (weakDiffusion (gasDimension n) m)⁻¹ • q‖ ≤
        |a| * (‖fluxRealOperatorL‖ * (fluxSonicInverseConvolution (n := n) hm).weightedNorm 1) * ‖q'‖ := by
  have hN := (fluxSonicInverseConvolution (n := n) hm).weightedNorm_nonneg 1
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro z
  have hd' (x : ℝ) : HasDerivAt (energyFluxBCF q) (energyFluxBCF q' x) x :=
    (hasDerivAt_const x (0 : ℝ)).prodMk ((hasDerivAt_const x (0 : ℝ)).prodMk (hd x))
  have hs := fluxSonicPhysicalInverse_slow_error (n := n) hm (energyFluxBCF q) (energyFluxBCF q') hd' a z
  have he : (fluxRealOperatorL ((fluxSonicMatrixEquiv (n := n) hm 0).symm : FluxOperator)
      (energyFluxBCF q z)).1 = (weakDiffusion (gasDimension n) m)⁻¹ * q z := by
    have hmE := fluxSonicPhysicalInverse_mass_energy (n := n) hm
    rw [fluxSonicPhysicalInverse_mass hm] at hmE
    have hv : energyFluxBCF q z = q z • ((0, (0, 1)) : FluxState) := by simp
    rw [hv, map_smul]
    change q z * _ = _
    rw [hmE, mul_comm]
  change ‖sonicSlowCenterSolverL (n := n) hm a (energyPathL n q) z -
    (weakDiffusion (gasDimension n) m)⁻¹ * q z‖ ≤ _
  rw [sonicSlowCenterSolverL_energy_apply hm ha, ← he]
  exact ((norm_fst_le _).trans hs).trans
    (mul_le_mul_of_nonneg_left (energyFluxBCF_norm_le q') (by positivity))

/-- A common scalar inverse bound and spatial first-moment error on a genuine
sonic interval. The supplied inverse is the original constructed inverse. -/
theorem exists_sonic_uniform_center_inverse (n : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ), ∃ hm : 0 < m,
        (∀ a : ℝ, ‖sonicSlowCenterSolverL (n := n) hm a‖ ≤ C) ∧
        ∀ a : ℝ, a ≠ 0 → ∀ q q' : ScalarPath, (∀ x, HasDerivAt q (q' x) x) →
          ‖sonicSlowCenterSolverL (n := n) hm a (energyPathL n q) -
            (weakDiffusion (gasDimension n) m)⁻¹ • q‖ ≤ |a| * C * ‖q'‖ := by
  obtain ⟨δ, C₀, hδ, hC₀, hb⟩ := exists_sonic_uniform_inverse_interval n
  let k := ‖fluxRealPartPathL‖ * ‖complexifyFluxPathL‖
  let C := (k + ‖fluxRealOperatorL‖ + 1) * C₀
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨δ, C, hδ, hC, fun m hm => ?_⟩
  obtain ⟨hm', _, hW⟩ := hb m hm
  have hkC : k * (fluxSonicInverseConvolution (n := n) hm').weightedNorm 1 ≤ C := by
    have hh := mul_le_mul_of_nonneg_left hW hk
    dsimp only [C]
    nlinarith [norm_nonneg fluxRealOperatorL]
  have hRC : ‖fluxRealOperatorL‖ * (fluxSonicInverseConvolution (n := n) hm').weightedNorm 1 ≤ C := by
    have hh := mul_le_mul_of_nonneg_left hW (norm_nonneg fluxRealOperatorL)
    dsimp only [C]
    nlinarith
  refine ⟨hm', fun a => (sonicSlowCenterSolverL_norm_le hm' a).trans
    ((sonicCenterSolverL_norm_bound hm').trans hkC), fun a ha q q' hd => ?_⟩
  exact (sonicSlowCenterSolverL_energy_error hm' ha q q' hd).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRC (abs_nonneg a)) (norm_nonneg q'))

end BGK

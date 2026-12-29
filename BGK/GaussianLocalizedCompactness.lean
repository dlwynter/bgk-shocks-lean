module

public import BGK.LocalizedOperatorCompactness
public import BGK.GaussianFactorization

/-! # Concrete localized compactness of actual Gaussian transport moments -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter MeasureTheory Topology
open scoped BoundedContinuousFunction

/-- Compactness is proved for the full Gaussian source space, before
composition with any state-dependent BGK tangent source. -/
theorem isCompactOperator_localized_gaussianMoment {n : ℕ}
    (κ : ℝ) (w : Velocity n → ℝ) (hw : Continuous w)
    (hi : Integrable (fun ξ => w ξ * Real.exp (-κ * squaredSpeed ξ)) (velocityMeasure n))
    (χ : ScalarPath) (hχ : HasCompactSupport χ) :
    IsCompactOperator ((ContinuousLinearMap.mul ℝ ScalarPath χ).comp
      ((gaussianMomentL κ w hw hi).comp (gaussianTransportL n))) := by
  let T := (gaussianMomentL κ w hw hi).comp (gaussianTransportL n)
  let L := (ContinuousLinearMap.mul ℝ ScalarPath χ).comp T
  apply isCompactOperator_of_supported_equicontinuous L (tsupport χ) hχ
  · intro F x hx
    change χ x * T F x = 0
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  · intro x
    let M := gaussianTransportMomentModulus κ w
    have hM := gaussianTransportMomentModulus_tendsto_zero κ w hw hi
    have hshift : Tendsto (fun y : ℝ => x - y) (𝓝 x) (𝓝 0) := by
      simpa only [sub_self, id_eq] using (tendsto_const_nhds (x := x)).sub (tendsto_id (x := 𝓝 x))
    have hχdiff : Tendsto (fun y => |χ x - χ y|) (𝓝 x) (𝓝 0) := by
      simpa only [sub_self, abs_zero] using
        ((tendsto_const_nhds (x := χ x)).sub (χ.continuous.tendsto x)).abs
    have hb : Tendsto (fun y => ‖χ‖ * M (x - y) + |χ x - χ y| * ‖T‖) (𝓝 x) (𝓝 0) := by
      simpa only [M, Function.comp_def, mul_zero, zero_mul, add_zero] using
        ((hM.comp hshift).const_mul ‖χ‖).add (hχdiff.mul_const ‖T‖)
    apply Metric.equicontinuousAt_of_continuity_modulus _ hb
    apply Eventually.of_forall
    intro y F
    have hdiff : |T F x - T F y| ≤ M (x - y) :=
      (gaussianTransportMoment_sub_le_modulus κ w hw hi F x y).trans
        ((mul_le_mul_of_nonneg_right F.property (gaussianTransportMomentModulus_nonneg κ w (x - y))).trans_eq (one_mul _))
    have hFy : |T F y| ≤ ‖T‖ := ((T F).norm_coe_le_norm y).trans
      ((T.le_opNorm F).trans ((mul_le_mul_of_nonneg_left F.property (norm_nonneg T)).trans_eq (mul_one _)))
    change |χ x * T F x - χ y * T F y| ≤ _
    calc
      _ = |χ x * (T F x - T F y) + (χ x - χ y) * T F y| := by congr 1; ring
      _ ≤ |χ x| * |T F x - T F y| + |χ x - χ y| * |T F y| := by
        simpa only [abs_mul] using abs_add_le (χ x * (T F x - T F y)) ((χ x - χ y) * T F y)
      _ ≤ ‖χ‖ * M (x - y) + |χ x - χ y| * ‖T‖ :=
        add_le_add (mul_le_mul (χ.norm_coe_le_norm x) hdiff (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hFy (abs_nonneg _))

/-- Every polynomial velocity moment of characteristic transport is
compact after localization in the output spatial variable. -/
theorem isCompactOperator_localized_gaussianVelocityMoment {n : ℕ} {κ : ℝ}
    (hκ : 0 < κ) (r : ℕ) (i : MomentIndex n) (χ : ScalarPath) (hχ : HasCompactSupport χ) :
    IsCompactOperator ((ContinuousLinearMap.mul ℝ ScalarPath χ).comp
      ((gaussianVelocityMomentL κ hκ r i).comp (gaussianTransportL n))) :=
  isCompactOperator_localized_gaussianMoment κ (fun ξ => (ξ 0) ^ r * momentWeight i ξ)
    (((continuous_apply 0).pow r).mul (continuous_momentWeight i))
    (velocityPower_momentWeight_gaussian_integrable hκ r i) χ hχ

/-- In particular both transported terms of the actual BGK moment
linearization are locally compact, on the entire Gaussian source space. -/
theorem isCompactOperator_localized_gaussianBGK_transport {n : ℕ} {κ : ℝ}
    (hκ : 0 < κ) (i : MomentIndex n) (χ : ScalarPath) (hχ : HasCompactSupport χ) :
    IsCompactOperator ((ContinuousLinearMap.mul ℝ ScalarPath χ).comp
      ((gaussianConservativeFluxL κ hκ i + gaussianConservativeMomentL κ hκ i).comp
        (gaussianTransportL n))) := by
  have h0 := isCompactOperator_localized_gaussianVelocityMoment hκ 0 i χ hχ
  have h1 := isCompactOperator_localized_gaussianVelocityMoment hκ 1 i χ hχ
  have he0 : gaussianVelocityMomentL κ hκ 0 i = gaussianConservativeMomentL κ hκ i := by
    apply ContinuousLinearMap.ext
    intro F
    apply BoundedContinuousFunction.ext
    intro x
    rw [gaussianVelocityMomentL_apply, gaussianConservativeMomentL_apply]
    simp only [pow_zero, one_mul, kineticMoment]
  have he1 : gaussianVelocityMomentL κ hκ 1 i = gaussianConservativeFluxL κ hκ i := by
    apply ContinuousLinearMap.ext
    intro F
    apply BoundedContinuousFunction.ext
    intro x
    rw [gaussianVelocityMomentL_apply, gaussianConservativeFluxL_apply]
    simp only [pow_one, kineticFlux]
  rw [he0] at h0
  rw [he1] at h1
  rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  exact h1.add h0

end BGK

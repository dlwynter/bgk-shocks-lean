module

public import BGK.ConservativeCoefficientLimits
public import BGK.ConservativeCutoffOperators

/-! # Compact tail-freezing errors for the actual conservative BGK source -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

theorem norm_fluxEvaluationL_le (U : FluxPath) (x : ℝ) : ‖fluxEvaluationL x U‖ ≤ ‖U‖ := by
  change max ‖U.1 x‖ (max ‖U.2.1 x‖ ‖U.2.2 x‖) ≤ ‖U‖
  exact max_le ((U.1.norm_coe_le_norm x).trans (norm_fst_le U))
    (max_le ((U.2.1.norm_coe_le_norm x).trans ((norm_fst_le U.2).trans (norm_snd_le U)))
      ((U.2.2.norm_coe_le_norm x).trans ((norm_snd_le U.2).trans (norm_snd_le U))))

def frozenConservativeSourceError {n : ℕ} (κ : ℝ) (hκ : 0 < κ)
    (U : FluxPath) (b : ConservativeState) (χ : ScalarPath) : FluxPath →L[ℝ] GaussianSourceSpace n :=
  (gaussianSpatialMultiplyL n χ).comp
    (fderiv ℝ (conservativePathSource κ hκ) U -
      fderiv ℝ (conservativePathSource κ hκ) (constantFluxPathL b))

theorem frozenConservativeSourceError_bound {n : ℕ} {κ : ℝ} (hκ : 0 < κ) {U : FluxPath}
    (hU : U.1 ∈ PositiveScalarPaths)
    (hA : conservativeFluxPath (gasDimension n) U ∈ FluxPathGaussianDomain n κ)
    {b : ConservativeState} (hρ : 0 < b.1)
    (hB : conservativeFluxPath (gasDimension n) (constantFluxPathL b) ∈ FluxPathGaussianDomain n κ)
    (χ : ScalarPath) (W : FluxPath) (x : ℝ) (ξ : Velocity n) :
    |frozenConservativeSourceError κ hκ U b χ W (x, ξ)| ≤
      (|χ x| * ‖conservativeSourceCoefficient (n := n) κ hκ (fluxEvaluationL x U) -
        conservativeSourceCoefficient (n := n) κ hκ b‖) * ‖W‖ := by
  have hBρ : (constantFluxPathL b).1 ∈ PositiveScalarPaths :=
    ⟨b.1, hρ, fun _ => by simp only [constantFluxPathL_apply, constantFluxPath]; exact le_rfl⟩
  let C := conservativeSourceCoefficient (n := n) κ hκ (fluxEvaluationL x U) -
    conservativeSourceCoefficient (n := n) κ hκ b
  have hb : |C (fluxEvaluationL x W) (0, ξ)| ≤ ‖C‖ * ‖W‖ :=
    ((C (fluxEvaluationL x W)).norm_coe_le_norm (0, ξ)).trans
      ((C.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_fluxEvaluationL_le W x) (norm_nonneg _)))
  change |χ x * (fderiv ℝ (conservativePathSource κ hκ) U W (x, ξ) -
    fderiv ℝ (conservativePathSource κ hκ) (constantFluxPathL b) W (x, ξ))| ≤ _
  rw [fderiv_conservativePathSource_coefficient hκ hU hA,
    fderiv_conservativePathSource_coefficient hκ hBρ hB, fluxEvaluationL_constantFluxPathL, abs_mul]
  change |χ x| * |C (fluxEvaluationL x W) (0, ξ)| ≤ (|χ x| * ‖C‖) * ‖W‖
  exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans_eq (mul_assoc _ _ _).symm

/-- The source coefficient is frozen only on a tail whose endpoint agrees
with the freezing state; on the other tail the cutoff vanishes. All Gaussian
norm domination and uniform output tails follow from the actual derivative. -/
theorem isCompactOperator_gaussianTransport_frozen_source {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {U : FluxPath} (hU : U.1 ∈ PositiveScalarPaths)
    (hA : conservativeFluxPath (gasDimension n) U ∈ FluxPathGaussianDomain n κ)
    {bm bp b : ConservativeState}
    (hl : Tendsto (fun x => fluxEvaluationL x U) atBot (𝓝 bm))
    (hr : Tendsto (fun x => fluxEvaluationL x U) atTop (𝓝 bp))
    (hρ : 0 < b.1)
    (hB : conservativeFluxPath (gasDimension n) (constantFluxPathL b) ∈ FluxPathGaussianDomain n κ)
    (χ : ScalarPath) {cm cp : ℝ} (hχm : Tendsto χ atBot (𝓝 cm)) (hχp : Tendsto χ atTop (𝓝 cp))
    (hm : cm = 0 ∨ bm = b) (hp : cp = 0 ∨ bp = b)
    (w : Velocity n → ℝ) (hw : Continuous w)
    (hi : Integrable (fun ξ => w ξ * Real.exp (-κ * squaredSpeed ξ)) (velocityMeasure n)) :
    IsCompactOperator (((gaussianMomentL κ w hw hi).comp (gaussianTransportL n)).comp
      (frozenConservativeSourceError κ hκ U b χ)) := by
  let C : ℝ →ᵇ (ConservativeState →L[ℝ] GaussianSourceSpace n) := conservativeSourceCoefficientPath hκ hU hA hl hr
  let D : ScalarPath := C.comp (fun A => dist A (conservativeSourceCoefficient (n := n) κ hκ b))
    (LipschitzWith.dist_left (conservativeSourceCoefficient (n := n) κ hκ b))
  let e : ScalarPath := χ.normComp * D
  have he (x : ℝ) : e x = |χ x| * ‖conservativeSourceCoefficient (n := n) κ hκ (fluxEvaluationL x U) -
      conservativeSourceCoefficient (n := n) κ hκ b‖ := by
    change ‖χ x‖ * dist (conservativeSourceCoefficient (n := n) κ hκ (fluxEvaluationL x U))
      (conservativeSourceCoefficient (n := n) κ hκ b) = _
    rw [Real.norm_eq_abs, dist_eq_norm (conservativeSourceCoefficient (n := n) κ hκ (fluxEvaluationL x U))
      (conservativeSourceCoefficient (n := n) κ hκ b)]
  have hCl := conservativeSourceCoefficient_tendsto hκ hU hA hl
  have hCr := conservativeSourceCoefficient_tendsto hκ hU hA hr
  have hel : Tendsto e atBot (𝓝 0) := by
    have ht := hχm.norm.mul (((LipschitzWith.dist_left (conservativeSourceCoefficient (n := n) κ hκ b)).continuous.tendsto
      (conservativeSourceCoefficient (n := n) κ hκ bm)).comp hCl)
    have hz : ‖cm‖ * dist (conservativeSourceCoefficient (n := n) κ hκ bm) (conservativeSourceCoefficient (n := n) κ hκ b) = 0 := by
      rcases hm with h | h <;> simp only [h, norm_zero, zero_mul, dist_self, mul_zero]
    rw [hz] at ht
    change Tendsto (fun x => e x) atBot (𝓝 0)
    exact ht
  have her : Tendsto e atTop (𝓝 0) := by
    have ht := hχp.norm.mul (((LipschitzWith.dist_left (conservativeSourceCoefficient (n := n) κ hκ b)).continuous.tendsto
      (conservativeSourceCoefficient (n := n) κ hκ bp)).comp hCr)
    have hz : ‖cp‖ * dist (conservativeSourceCoefficient (n := n) κ hκ bp) (conservativeSourceCoefficient (n := n) κ hκ b) = 0 := by
      rcases hp with h | h <;> simp only [h, norm_zero, zero_mul, dist_self, mul_zero]
    rw [hz] at ht
    change Tendsto (fun x => e x) atTop (𝓝 0)
    exact ht
  apply isCompactOperator_gaussianTransport_of_source_envelope κ w hw hi _ e hel her
  intro W x ξ
  rw [he]
  exact frozenConservativeSourceError_bound hκ hU hA hρ hB χ W x ξ

/-- Concrete left and right freezing errors throughout the full actual
physical continuation domain, using the existing reference-path partition. -/
theorem continuationFrozenSource_transport_compact {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {z : ℝ × ConservativeDeviation} (hz : z ∈ ConservativeContinuationDomain n)
    (hA : conservativeChartPath n z ∈ FluxPathGaussianDomain n κ)
    (w : Velocity n → ℝ) (hw : Continuous w)
    (hi : Integrable (fun ξ => w ξ * Real.exp (-κ * squaredSpeed ξ)) (velocityMeasure n)) :
    IsCompactOperator (((gaussianMomentL κ w hw hi).comp (gaussianTransportL n)).comp
      (frozenConservativeSourceError κ hκ
        (splitConservativePathL (conservativeStatePathBCF n z))
        (conservativePhysicalState (upstreamPhysicalState n z.1)) (1 - referenceWeightBCF))) ∧
    IsCompactOperator (((gaussianMomentL κ w hw hi).comp (gaussianTransportL n)).comp
      (frozenConservativeSourceError κ hκ
        (splitConservativePathL (conservativeStatePathBCF n z))
        (conservativePhysicalState (downstreamPhysicalState n z.1)) referenceWeightBCF)) := by
  have hU := conservativeStatePath_density_floor hz
  have hl := (conservativeStatePath_limits n z).1
  have hr := (conservativeStatePath_limits n z).2
  have hχl : Tendsto referenceWeightBCF atBot (𝓝 0) := referenceWeight_limits.1
  have hχr : Tendsto referenceWeightBCF atTop (𝓝 1) := referenceWeight_limits.2
  have hχml : Tendsto (1 - referenceWeightBCF : ScalarPath) atBot (𝓝 1) := by
    change Tendsto (fun x => 1 - referenceWeightBCF x) atBot (𝓝 1)
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hχl
  have hχmr : Tendsto (1 - referenceWeightBCF : ScalarPath) atTop (𝓝 0) := by
    change Tendsto (fun x => 1 - referenceWeightBCF x) atTop (𝓝 0)
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hχr
  exact ⟨isCompactOperator_gaussianTransport_frozen_source hκ hU hA hl hr
      (conservativePath_limit_density_pos hU hl) (constantConservativeGaussian_of_limit hU hA hl)
      (1 - referenceWeightBCF) hχml hχmr (Or.inr rfl) (Or.inl rfl) w hw hi,
    isCompactOperator_gaussianTransport_frozen_source hκ hU hA hl hr
      (conservativePath_limit_density_pos hU hr) (constantConservativeGaussian_of_limit hU hA hr)
      referenceWeightBCF hχl hχr (Or.inl rfl) (Or.inr rfl) w hw hi⟩

end BGK

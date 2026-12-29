module

public import BGK.NonsonicFluxCoordinates
public import BGK.LongitudinalGaussian

/-! # Longitudinal invariance at actual nonsonic physical states -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

theorem naturalGaussianIntegral_longitudinal {n : ℕ} {η : NaturalState n}
    (hη : ∀ j : Fin (n + 1), j ≠ 0 → η.2.1 j = 0) (f : ℝ → ℂ)
    {a : CollisionCoefficients n} (ha : a ∈ longitudinalCoefficients n) :
    (fun i => ∫ ξ, (naturalMaxwellian η ξ : ℂ) *
      ((collisionWeight i ξ : ℂ) * f (ξ 0) * collisionPolynomial a ξ) ∂velocityMeasure n) ∈
        longitudinalCoefficients n := by
  intro j hj
  let g := fun ξ : Velocity n => (naturalMaxwellian η ξ : ℂ) *
      ((ξ j : ℂ) * f (ξ 0) * collisionPolynomial a ξ)
  have hg (ξ : Velocity n) : g (velocityReflection j ξ) = -g ξ := by
    dsimp only [g]
    rw [naturalMaxwellian_velocityReflection (hη j hj),
      collisionPolynomial_velocityReflection (ha j hj)]
    simp only [velocityReflection_apply, ite_true, ite_eq_right (Ne.symm hj), Complex.ofReal_neg]
    ring
  have hh := (velocityReflection_measurePreserving j).integral_comp' g
  simp_rw [hg, integral_neg] at hh
  change (∫ ξ, g ξ ∂velocityMeasure n) = 0
  linear_combination (-1 / 2 : ℂ) * hh

theorem fluxNaturalState_transverse (n : ℕ) (b : FluxState)
    {j : Fin (n + 1)} (hj : j ≠ 0) : (fluxNaturalState n b).2.1 j = 0 := by
  simp [fluxNaturalState, fluxPhysicalState, physicalToNatural, normalMean, hj]

theorem physicalKineticSymbol_longitudinal {n : ℕ} (b : FluxState) (k : ℝ)
    {a : CollisionCoefficients n} (ha : a ∈ longitudinalCoefficients n) :
    kineticSymbol (fluxNaturalState n b) k a ∈ longitudinalCoefficients n :=
  naturalGaussianIntegral_longitudinal (fun _ hj => fluxNaturalState_transverse n b hj)
    (kineticSymbolMultiplier k) ha

theorem physicalVelocityMomentSymbol_longitudinal {n : ℕ} (b : FluxState) (p : ℕ)
    {a : CollisionCoefficients n} (ha : a ∈ longitudinalCoefficients n) :
    velocityMomentSymbol (fluxNaturalState n b) p a ∈ longitudinalCoefficients n :=
  naturalGaussianIntegral_longitudinal (fun _ hj => fluxNaturalState_transverse n b hj)
    (fun v => (v : ℂ) ^ p) ha

theorem nonsonicSymbol_apply {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hj : b.2.1 ≠ 0)
    (hY : fluxEnergyY n b ≠ 0) (hc : 0 < (fluxNaturalState n b).2.2)
    (k : ℝ) (a : CollisionCoefficients n) :
    sonicSymbolCLM (fluxNaturalState n b) hc k a = kineticSymbol (fluxNaturalState n b) k a := by
  change sonicSymbolL (fluxNaturalState n b) hc k a = _
  rw [sonicSymbolL_apply, nonsonicFluxKernelProjection_eq_zero hy hp hj hY hc]
  simp only [LinearMap.zero_apply, sub_zero]
  have hz : centerSymbol (fluxNaturalState n b) k 0 = 0 :=
    (centerSymbolL (fluxNaturalState n b) hc k).map_zero
  rw [hz, add_zero]

theorem nonsonicSymbol_longitudinal {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hj : b.2.1 ≠ 0)
    (hY : fluxEnergyY n b ≠ 0) (hc : 0 < (fluxNaturalState n b).2.2)
    (k : ℝ) {a : CollisionCoefficients n} (ha : a ∈ longitudinalCoefficients n) :
    sonicSymbolL (fluxNaturalState n b) hc k a ∈ longitudinalCoefficients n := by
  change sonicSymbolCLM (fluxNaturalState n b) hc k a ∈ _
  rw [nonsonicSymbol_apply hy hp hj hY hc]
  exact physicalKineticSymbol_longitudinal b k ha

theorem nonsonicSymbolInverse_longitudinal {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hj : b.2.1 ≠ 0)
    (hY : fluxEnergyY n b ≠ 0) (hc : 0 < (fluxNaturalState n b).2.2)
    (k : ℝ) {a : CollisionCoefficients n} (ha : a ∈ longitudinalCoefficients n) :
    sonicSymbolInverseCLM (fluxNaturalState n b) hc k a ∈ longitudinalCoefficients n := by
  let L := sonicSymbolL (fluxNaturalState n b) hc k
  let Lr : longitudinalCoefficients n →ₗ[ℂ] longitudinalCoefficients n :=
    L.restrict (fun _ ha => nonsonicSymbol_longitudinal hy hp hj hY hc k ha)
  have hinj : Function.Injective Lr := by
    intro u v h
    apply Subtype.ext
    exact (sonicSymbolL_bijective _ hc k).1 (congrArg Subtype.val h)
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨a, ha⟩
  have hval : sonicSymbolCLM (fluxNaturalState n b) hc k v = a := congrArg Subtype.val hv
  rw [← hval, sonicSymbolInverse_left]
  exact v.property

def physicalFluxChartDecode {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hY : fluxEnergyY n b ≠ 0) :
    CollisionCoefficients n →L[ℂ] ComplexFluxState :=
  (physicalFluxChartEquiv hy hp hY).symm.toContinuousLinearMap.comp
    ((longitudinalOutputEquiv n).symm.toContinuousLinearMap.comp
      (longitudinalExtractL n).toContinuousLinearMap)

theorem physicalFluxChartDecode_chart {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hY : fluxEnergyY n b ≠ 0)
    (w : ComplexFluxState) : physicalFluxChartDecode hy hp hY (physicalFluxChartL n b w) = w := by
  have he : (longitudinalOutputEquiv n).symm (longitudinalExtractL n (physicalFluxChartL n b w)) =
      physicalFluxChartEquiv hy hp hY w := by
    apply Subtype.ext
    exact longitudinalEmbedL_extract (physicalFluxChartL_longitudinal hy hp w)
  change (physicalFluxChartEquiv hy hp hY).symm ((longitudinalOutputEquiv n).symm
    (longitudinalExtractL n (physicalFluxChartL n b w))) = w
  rw [he, ContinuousLinearEquiv.symm_apply_apply]

theorem physicalFluxChart_chartDecode {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hY : fluxEnergyY n b ≠ 0)
    {a : CollisionCoefficients n} (ha : a ∈ longitudinalCoefficients n) :
    physicalFluxChartL n b (physicalFluxChartDecode hy hp hY a) = a := by
  have he : (longitudinalOutputEquiv n).symm (longitudinalExtractL n a) = ⟨a, ha⟩ := by
    apply Subtype.ext
    exact longitudinalEmbedL_extract ha
  change ((physicalFluxChartEquiv hy hp hY) ((physicalFluxChartEquiv hy hp hY).symm
    ((longitudinalOutputEquiv n).symm (longitudinalExtractL n a)))).val = a
  rw [he, ContinuousLinearEquiv.apply_symm_apply]

end BGK

module

public import BGK.SonicFluxCoordinates

/-! # Longitudinal invariance of the actual Gaussian collision operators

Reflection of a single transverse velocity proves cancellation in the
actual integrals. No transverse restriction on the full operator is assumed.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

def velocityReflection {n : ℕ} (j : Fin (n + 1)) : Velocity n ≃ᵐ Velocity n :=
  MeasurableEquiv.piCongrRight fun i => if i = j then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ

@[simp] theorem velocityReflection_apply {n : ℕ} (j : Fin (n + 1)) (ξ : Velocity n) (i : Fin (n + 1)) :
    velocityReflection j ξ i = if i = j then -ξ i else ξ i := by
  change (if i = j then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ) (ξ i) = _
  split_ifs <;> rfl

theorem velocityReflection_measurePreserving {n : ℕ} (j : Fin (n + 1)) :
    MeasurePreserving (velocityReflection j) (velocityMeasure n) (velocityMeasure n) := by
  apply measurePreserving_pi
  intro i
  by_cases hi : i = j
  · simp only [hi, ite_true]
    exact Measure.measurePreserving_neg (volume : Measure ℝ)
  · simp only [ite_eq_right hi]
    exact MeasurePreserving.id (volume : Measure ℝ)

@[simp] theorem squaredSpeed_velocityReflection {n : ℕ} (j : Fin (n + 1)) (ξ : Velocity n) :
    squaredSpeed (velocityReflection j ξ) = squaredSpeed ξ := by
  unfold squaredSpeed
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = j <;> simp [hi]

theorem naturalMaxwellian_velocityReflection {n : ℕ} {η : NaturalState n}
    {j : Fin (n + 1)} (hj : η.2.1 j = 0) (ξ : Velocity n) :
    naturalMaxwellian η (velocityReflection j ξ) = naturalMaxwellian η ξ := by
  unfold naturalMaxwellian naturalPhase
  rw [squaredSpeed_velocityReflection]
  congr 3
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = j
  · subst i; simp [hj]
  · simp [hi]

theorem collisionPolynomial_velocityReflection {n : ℕ} {a : CollisionCoefficients n}
    {j : Fin (n + 1)} (hj : a (some (some j)) = 0) (ξ : Velocity n) :
    collisionPolynomial a (velocityReflection j ξ) = collisionPolynomial a ξ := by
  rw [collisionPolynomial_expansion, collisionPolynomial_expansion, squaredSpeed_velocityReflection]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = j
  · subst i; simp [hj]
  · simp [hi]

/-- All longitudinal Gaussian moment multipliers preserve the longitudinal
coefficient space, including arbitrary normal-frequency multipliers. -/
theorem sonicGaussianIntegral_longitudinal {n : ℕ} (m : ℝ) (f : ℝ → ℂ)
    {a : CollisionCoefficients n} (ha : a ∈ longitudinalCoefficients n) :
    (fun i => ∫ ξ, (naturalMaxwellian (sonicNaturalState n m) ξ : ℂ) *
      ((collisionWeight i ξ : ℂ) * f (ξ 0) * collisionPolynomial a ξ) ∂velocityMeasure n) ∈
        longitudinalCoefficients n := by
  intro j hj
  let g := fun ξ : Velocity n => (naturalMaxwellian (sonicNaturalState n m) ξ : ℂ) *
      ((ξ j : ℂ) * f (ξ 0) * collisionPolynomial a ξ)
  have hη : (sonicNaturalState n m).2.1 j = 0 := by
    simp [sonicNaturalState, fluxNaturalState, fluxPhysicalState, physicalToNatural, normalMean, hj]
  have hg (ξ : Velocity n) : g (velocityReflection j ξ) = -g ξ := by
    dsimp only [g]
    rw [naturalMaxwellian_velocityReflection hη, collisionPolynomial_velocityReflection (ha j hj)]
    simp only [velocityReflection_apply, ite_true, ite_eq_right (Ne.symm hj), Complex.ofReal_neg]
    ring
  have hh := (velocityReflection_measurePreserving j).integral_comp' g
  simp_rw [hg, integral_neg] at hh
  change (∫ ξ, g ξ ∂velocityMeasure n) = 0
  linear_combination (-1 / 2 : ℂ) * hh

theorem kineticSymbol_longitudinal {n : ℕ} (m k : ℝ) {a : CollisionCoefficients n}
    (ha : a ∈ longitudinalCoefficients n) :
    kineticSymbol (sonicNaturalState n m) k a ∈ longitudinalCoefficients n :=
  sonicGaussianIntegral_longitudinal m (kineticSymbolMultiplier k) ha

theorem centerSymbol_longitudinal {n : ℕ} (m k : ℝ) {a : CollisionCoefficients n}
    (ha : a ∈ longitudinalCoefficients n) :
    centerSymbol (sonicNaturalState n m) k a ∈ longitudinalCoefficients n := by
  have hh := sonicGaussianIntegral_longitudinal m
    (fun v => -(1 + (v : ℂ)) * kineticSymbolMultiplier k v) ha
  convert hh using 1
  funext i
  unfold centerSymbol centerSymbolIntegrand kineticSymbolIntegrand
  apply integral_congr_ae
  exact Eventually.of_forall fun ξ => by dsimp only; ring

theorem velocityMomentSymbol_longitudinal {n : ℕ} (m : ℝ) (p : ℕ) {a : CollisionCoefficients n}
    (ha : a ∈ longitudinalCoefficients n) :
    velocityMomentSymbol (sonicNaturalState n m) p a ∈ longitudinalCoefficients n :=
  sonicGaussianIntegral_longitudinal m (fun v => (v : ℂ) ^ p) ha

theorem fluxKernelProjection_longitudinal {n : ℕ} {m : ℝ} (hm : 0 < m)
    (a : CollisionCoefficients n) :
    fluxKernelProjection (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm) a ∈
      longitudinalCoefficients n := by
  rw [fluxKernelProjection_sonic_formula hm]
  exact (longitudinalCoefficients n).smul_mem _ (sonicChart_columns_longitudinal hm).1

theorem sonicSymbol_longitudinal {n : ℕ} {m : ℝ} (hm : 0 < m) (k : ℝ)
    {a : CollisionCoefficients n} (ha : a ∈ longitudinalCoefficients n) :
    sonicSymbolL (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm) k a ∈
      longitudinalCoefficients n := by
  rw [sonicSymbolL_apply]
  exact (longitudinalCoefficients n).add_mem
    (kineticSymbol_longitudinal m k ((longitudinalCoefficients n).sub_mem ha (fluxKernelProjection_longitudinal hm a)))
    (centerSymbol_longitudinal m k (fluxKernelProjection_longitudinal hm a))

/-- The existing full inverse preserves the longitudinal subspace. -/
theorem sonicSymbolInverse_longitudinal {n : ℕ} {m : ℝ} (hm : 0 < m) (k : ℝ)
    {a : CollisionCoefficients n} (ha : a ∈ longitudinalCoefficients n) :
    sonicSymbolInverseCLM (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm) k a ∈
      longitudinalCoefficients n := by
  let L := sonicSymbolL (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm) k
  let Lr : longitudinalCoefficients n →ₗ[ℂ] longitudinalCoefficients n :=
    L.restrict (fun _ ha => sonicSymbol_longitudinal hm k ha)
  have hinj : Function.Injective Lr := by
    intro b c h
    apply Subtype.ext
    exact (sonicSymbolL_bijective _ (sonicNaturalState_temperature_pos hm) k).1 (congrArg Subtype.val h)
  obtain ⟨b, hb⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨a, ha⟩
  have hval : sonicSymbolCLM (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm) k b = a :=
    congrArg Subtype.val hb
  rw [← hval, sonicSymbolInverse_left]
  exact b.property

end BGK

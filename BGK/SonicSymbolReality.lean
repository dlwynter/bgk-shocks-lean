module

public import BGK.SonicSymbolInverse

/-! # Reality symmetry of the sonic factor and its inverse

The flux-kernel projection uses the actual flux range as its complement.
It therefore commutes with conjugation. Both the factor and its inverse
obey the Fourier symmetry required of real convolution operators.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology ComplexConjugate

theorem characteristicResolvent_conj (t : ℝ) :
    characteristicResolvent (-t) = conj (characteristicResolvent t) := by
  simp [characteristicResolvent]

theorem kineticSymbolMultiplier_conj (k v : ℝ) :
    kineticSymbolMultiplier (-k) v = conj (kineticSymbolMultiplier k v) := by
  simp only [kineticSymbolMultiplier, neg_mul, characteristicResolvent_conj,
    map_sub, map_mul, map_add, map_one, Complex.conj_ofReal]

theorem kineticSymbol_conj {n : ℕ} (η : NaturalState n) (k : ℝ) (a : CollisionCoefficients n) :
    kineticSymbol η (-k) (collisionConj a) = collisionConj (kineticSymbol η k a) := by
  funext i
  change (∫ ξ, kineticSymbolIntegrand η (-k) (collisionConj a) i ξ ∂velocityMeasure n) =
    conj (∫ ξ, kineticSymbolIntegrand η k a i ξ ∂velocityMeasure n)
  rw [← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall fun ξ => by
    dsimp only
    simp only [kineticSymbolIntegrand, collisionPolynomial_conj, kineticSymbolMultiplier_conj,
      map_mul, Complex.conj_ofReal]

theorem centerSymbol_conj {n : ℕ} (η : NaturalState n) (k : ℝ) (a : CollisionCoefficients n) :
    centerSymbol η (-k) (collisionConj a) = collisionConj (centerSymbol η k a) := by
  funext i
  change (∫ ξ, centerSymbolIntegrand η (-k) (collisionConj a) i ξ ∂velocityMeasure n) =
    conj (∫ ξ, centerSymbolIntegrand η k a i ξ ∂velocityMeasure n)
  rw [← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall fun ξ => by
    dsimp only
    simp only [centerSymbolIntegrand, kineticSymbolIntegrand, collisionPolynomial_conj,
      kineticSymbolMultiplier_conj, map_mul, map_neg, map_add, map_one, Complex.conj_ofReal]

theorem sonicSymbol_conj {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (k : ℝ) (a : CollisionCoefficients n) :
    sonicSymbolL η hc (-k) (collisionConj a) = collisionConj (sonicSymbolL η hc k a) := by
  rw [sonicSymbolL_apply, sonicSymbolL_apply, fluxKernelProjection_conj,
    ← collisionConj_sub, kineticSymbol_conj, centerSymbol_conj, collisionConj_add]

theorem sonicSymbolInverse_conj {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (k : ℝ) (a : CollisionCoefficients n) :
    sonicSymbolInverseCLM η hc (-k) (collisionConj a) = collisionConj (sonicSymbolInverseCLM η hc k a) := by
  apply (sonicSymbolEquiv η hc (-k)).injective
  change sonicSymbolCLM η hc (-k) (sonicSymbolInverseCLM η hc (-k) (collisionConj a)) =
    sonicSymbolL η hc (-k) (collisionConj (sonicSymbolInverseCLM η hc k a))
  rw [sonicSymbolInverse_right, sonicSymbol_conj]
  change collisionConj a = collisionConj (sonicSymbolCLM η hc k (sonicSymbolInverseCLM η hc k a))
  rw [sonicSymbolInverse_right]

end BGK

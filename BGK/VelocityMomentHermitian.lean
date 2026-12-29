module

public import BGK.VelocityMomentSymbol

/-! # Hermitian symmetry of the velocity moment matrices -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology ComplexConjugate

theorem collisionPair_zero_right {n : ℕ} (a : CollisionCoefficients n) : collisionPair a 0 = 0 := by
  simp [collisionPair]

theorem collisionPair_sub_right {n : ℕ} (a b c : CollisionCoefficients n) :
    collisionPair a (b - c) = collisionPair a b - collisionPair a c := by
  simp only [collisionPair, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem collisionPair_self_eq_zero {n : ℕ} {a : CollisionCoefficients n}
    (ha : collisionPair a a = 0) : a = 0 := by
  have hr := congrArg Complex.re ha
  have hs : ∑ i, Complex.normSq (a i) = 0 := by
    simpa only [collisionPair, ← Complex.normSq_eq_conj_mul_self, Complex.re_sum,
      Complex.ofReal_re, Complex.zero_re] using hr
  funext i
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (a j))).mp hs i (Finset.mem_univ i))

def collisionConj {n : ℕ} (a : CollisionCoefficients n) : CollisionCoefficients n := fun i => conj (a i)

theorem collisionConj_add {n : ℕ} (a b : CollisionCoefficients n) :
    collisionConj (a + b) = collisionConj a + collisionConj b := by
  ext i
  exact map_add _ _ _

theorem collisionConj_sub {n : ℕ} (a b : CollisionCoefficients n) :
    collisionConj (a - b) = collisionConj a - collisionConj b := by
  ext i
  exact map_sub _ _ _

theorem collisionConj_zero {n : ℕ} : collisionConj (0 : CollisionCoefficients n) = 0 := by
  ext i
  exact map_zero _

theorem collisionPolynomial_conj {n : ℕ} (a : CollisionCoefficients n) (ξ : Velocity n) :
    collisionPolynomial (collisionConj a) ξ = conj (collisionPolynomial a ξ) := by
  simp only [collisionPolynomial, collisionConj, map_sum, map_mul, Complex.conj_ofReal]

theorem velocityMomentSymbol_conj {n : ℕ} (η : NaturalState n) (r : ℕ) (a : CollisionCoefficients n) :
    velocityMomentSymbol η r (collisionConj a) = collisionConj (velocityMomentSymbol η r a) := by
  funext i
  change (∫ ξ, velocityMomentIntegrand η r (collisionConj a) i ξ ∂velocityMeasure n) =
    conj (∫ ξ, velocityMomentIntegrand η r a i ξ ∂velocityMeasure n)
  rw [← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall fun ξ => by
    dsimp only
    simp only [velocityMomentIntegrand, collisionPolynomial_conj,
      map_mul, map_pow, Complex.conj_ofReal]

theorem velocityMoment_cross_integral {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (r : ℕ) (a b : CollisionCoefficients n) :
    collisionPair a (velocityMomentSymbol η r b) =
      ∫ ξ, (naturalMaxwellian η ξ : ℂ) * (ξ 0 : ℂ) ^ r *
        conj (collisionPolynomial a ξ) * collisionPolynomial b ξ ∂velocityMeasure n := by
  unfold collisionPair velocityMomentSymbol
  simp only [← integral_const_mul]
  rw [← integral_finsetSum Finset.univ (fun i _ => (velocityMoment_integrable hc r b i).const_mul (conj (a i)))]
  apply integral_congr_ae
  exact Eventually.of_forall fun ξ => by
    dsimp only
    have he : ∑ i, conj (a i) * (collisionWeight i ξ : ℂ) = conj (collisionPolynomial a ξ) := by
      simp only [collisionPolynomial, map_sum, map_mul, Complex.conj_ofReal]
    rw [← he]
    unfold velocityMomentIntegrand
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem velocityMoment_hermitian {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (r : ℕ) (a b : CollisionCoefficients n) :
    collisionPair a (velocityMomentSymbol η r b) =
      conj (collisionPair b (velocityMomentSymbol η r a)) := by
  rw [velocityMoment_cross_integral hc, velocityMoment_cross_integral hc, ← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall fun ξ => by
    dsimp only
    simp only [map_mul, map_pow, Complex.conj_ofReal, starRingEnd_self_apply]
    ring

theorem velocityMoment_pair_kernel {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (r : ℕ) {a : CollisionCoefficients n} (ha : velocityMomentSymbol η r a = 0)
    (b : CollisionCoefficients n) : collisionPair a (velocityMomentSymbol η r b) = 0 := by
  rw [velocityMoment_hermitian hc, ha, collisionPair_zero_right, map_zero]

end BGK

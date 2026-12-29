module

public import BGK.NaturalMomentMap

/-!
# Spatial differentiation of the natural-coordinate BGK moment map

Bounded continuous spatial derivatives pass through both integrals.
The resulting chain rule does not assume differentiability of translation
orbits in the supremum norm.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction ContDiff

theorem hasDerivAt_gaussianTransportL {n : ℕ} (F G : GaussianSourceSpace n)
    (hD : ∀ x ξ, HasDerivAt (fun y => F (y, ξ)) (G (x, ξ)) x) (x : ℝ) (ξ : Velocity n) :
    HasDerivAt (fun y => gaussianTransportL n F (y, ξ)) (gaussianTransportL n G (x, ξ)) x := by
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := univ) (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun y s => Real.exp (-s) * F (y - ξ 0 * s, ξ))
    (F' := fun y s => Real.exp (-s) * G (y - ξ 0 * s, ξ))
    (bound := fun s => Real.exp (-s) * ‖G‖) Filter.univ_mem
    (Eventually.of_forall fun y => (transportAverage_integrable (ξ 0) y
      (gaussianSource_continuous_spatial F ξ) (fun z => gaussianSource_abs_le F (z, ξ))).aestronglyMeasurable)
    (transportAverage_integrable (ξ 0) x (gaussianSource_continuous_spatial F ξ)
      (fun z => gaussianSource_abs_le F (z, ξ)))
    (transportAverage_integrable (ξ 0) x (gaussianSource_continuous_spatial G ξ)
      (fun z => gaussianSource_abs_le G (z, ξ))).aestronglyMeasurable
    (Eventually.of_forall fun s y _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (gaussianSource_abs_le G _) (Real.exp_pos _).le)
    ((integrableOn_exp_neg_Ioi 0).mul_const ‖G‖)
    (Eventually.of_forall fun s y _ => by
      simpa only [mul_one, Function.comp_def, id_eq] using ((hD (y - ξ 0 * s) ξ).comp y
        ((hasDerivAt_id y).sub_const (ξ 0 * s))).const_mul (Real.exp (-s)))).2
  exact h

theorem hasDerivAt_gaussianMomentL {n : ℕ} (κ : ℝ) (w : Velocity n → ℝ) (hw : Continuous w)
    (hi : Integrable (fun ξ => w ξ * Real.exp (-κ * squaredSpeed ξ)) (velocityMeasure n))
    (F G : GaussianSourceSpace n) (hD : ∀ x ξ, HasDerivAt (fun y => F (y, ξ)) (G (x, ξ)) x)
    (x : ℝ) : HasDerivAt (gaussianMomentL κ w hw hi F) (gaussianMomentL κ w hw hi G x) x := by
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := univ) (μ := velocityMeasure n)
    (F := fun y ξ => w ξ * Real.exp (-κ * squaredSpeed ξ) * F (y, ξ))
    (F' := fun y ξ => w ξ * Real.exp (-κ * squaredSpeed ξ) * G (y, ξ))
    (bound := fun ξ => (|w ξ| * Real.exp (-κ * squaredSpeed ξ)) * ‖G‖) Filter.univ_mem
    (Eventually.of_forall fun y => (gaussianMoment_integrable κ w hw hi F y).aestronglyMeasurable)
    (gaussianMoment_integrable κ w hw hi F x) (gaussianMoment_integrable κ w hw hi G x).aestronglyMeasurable
    (Eventually.of_forall fun ξ y _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (gaussianSource_abs_le G _) (by positivity))
    ((gaussian_abs_weight_integrable hi).mul_const ‖G‖)
    (Eventually.of_forall fun ξ y _ => (hD y ξ).const_mul _)).2
  exact h

theorem hasDerivAt_gaussianBGKMomentL {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (i : MomentIndex n)
    (F G : GaussianSourceSpace n) (hD : ∀ x ξ, HasDerivAt (fun y => F (y, ξ)) (G (x, ξ)) x)
    (x : ℝ) : HasDerivAt (gaussianBGKMomentL κ hκ i F) (gaussianBGKMomentL κ hκ i G x) x := by
  have hT := hasDerivAt_gaussianTransportL F G hD
  exact ((hasDerivAt_gaussianMomentL κ (fun ξ => ξ 0 * momentWeight i ξ)
    ((continuous_apply 0).mul (continuous_momentWeight i)) (fluxWeight_gaussian_integrable i hκ)
    (gaussianTransportL n F) (gaussianTransportL n G) hT x).add
    (hasDerivAt_gaussianMomentL κ (momentWeight i) (continuous_momentWeight i)
      (momentWeight_gaussian_integrable i hκ) (gaussianTransportL n F) (gaussianTransportL n G) hT x)).sub
    (hasDerivAt_gaussianMomentL κ (momentWeight i) (continuous_momentWeight i)
      (momentWeight_gaussian_integrable i hκ) F G hD x)

theorem hasDerivAt_naturalSource_spatial {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {A : NaturalPath n} (hA : NaturalPathValid κ A) (A' : NaturalPath n)
    (hD : ∀ x, HasDerivAt A (A' x) x) (x : ℝ) (ξ : Velocity n) :
    HasDerivAt (fun y => naturalSource κ hκ A (y, ξ))
      (naturalSourceJet κ hκ 1 A (Fin.snoc 0 A') (x, ξ)) x := by
  have hd := ((hasFDerivAt_naturalMaxwellian (A x) ξ).comp_hasDerivAt x (hD x)).mul_const
    (Real.exp (κ * squaredSpeed ξ))
  convert hd using 1
  · funext y
    exact naturalSource_apply hκ hA y ξ
  · rw [naturalSourceJet_apply hκ hA]
    simp only [weightedNaturalDifferential, naturalDifferential, Fin.prod_univ_one]
    rfl

/-- The chain rule as an identity of actual spatial derivatives. In
particular bounded continuous `A'` gives a bounded continuous output
derivative, with its quantitative bound below. -/
theorem hasDerivAt_naturalMomentMap_spatial {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (i : MomentIndex n)
    {A : NaturalPath n} (hA : NaturalPathValid κ A) (A' : NaturalPath n)
    (hD : ∀ x, HasDerivAt A (A' x) x) (x : ℝ) :
    HasDerivAt (naturalMomentMap κ hκ i A) (naturalMomentDerivative κ hκ i A A' x) x :=
  hasDerivAt_gaussianBGKMomentL hκ i (naturalSource κ hκ A)
    (naturalSourceJet κ hκ 1 A (Fin.snoc 0 A')) (hasDerivAt_naturalSource_spatial hκ hA A' hD) x

theorem naturalMomentMap_spatial_derivative_bound {n : ℕ} {κ H : ℝ} (hκ : 0 < κ) (i : MomentIndex n)
    {A : NaturalPath n} (hA : NaturalPathValid κ A) (hAH : ‖A‖ ≤ H) (A' : NaturalPath n) :
    ‖naturalMomentDerivative κ hκ i A A'‖ ≤
      gaussianBGKMomentBound κ i * naturalDerivativeBound n κ H 1 * ‖A'‖ :=
  (naturalMomentDerivative κ hκ i A).le_of_opNorm_le (naturalMomentDerivative_norm_le hκ i hA hAH) A'

theorem hasDerivAt_naturalSourceJet_one_spatial {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {A : NaturalPath n} (hA : NaturalPathValid κ A) (A' h h' : NaturalPath n)
    (hDA : ∀ x, HasDerivAt A (A' x) x) (hDh : ∀ x, HasDerivAt h (h' x) x) (x : ℝ) (ξ : Velocity n) :
    HasDerivAt (fun y => naturalSourceJet κ hκ 1 A (Fin.snoc 0 h) (y, ξ))
      ((naturalSourceJet κ hκ 2 A (Fin.cons A' (Fin.snoc 0 h)) +
        naturalSourceJet κ hκ 1 A (Fin.snoc 0 h')) (x, ξ)) x := by
  have hd := (((hasFDerivAt_naturalMaxwellian (A x) ξ).comp_hasDerivAt x (hDA x)).mul
    ((naturalPhaseL ξ).hasFDerivAt.comp_hasDerivAt x (hDh x))).mul_const (Real.exp (κ * squaredSpeed ξ))
  convert hd using 1
  · funext y
    rw [naturalSourceJet_apply hκ hA]
    simp only [weightedNaturalDifferential, naturalDifferential, Fin.prod_univ_one]
    rfl
  · change naturalSourceJet κ hκ 2 A (Fin.cons A' (Fin.snoc 0 h)) (x, ξ) +
      naturalSourceJet κ hκ 1 A (Fin.snoc 0 h') (x, ξ) = _
    rw [naturalSourceJet_apply hκ hA, naturalSourceJet_apply hκ hA]
    simp only [weightedNaturalDifferential, naturalDifferential, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    change (naturalMaxwellian (A x) ξ * (naturalPhase (A' x) ξ * naturalPhase (h x) ξ)) *
      Real.exp (κ * squaredSpeed ξ) + (naturalMaxwellian (A x) ξ * naturalPhase (h' x) ξ) *
      Real.exp (κ * squaredSpeed ξ) =
      ((naturalMaxwellian (A x) ξ * naturalPhase (A' x) ξ) * naturalPhase (h x) ξ +
        naturalMaxwellian (A x) ξ * naturalPhase (h' x) ξ) * Real.exp (κ * squaredSpeed ξ)
    ring

theorem hasDerivAt_naturalMomentDerivative_spatial {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (i : MomentIndex n)
    {A : NaturalPath n} (hA : NaturalPathValid κ A) (A' h h' : NaturalPath n)
    (hDA : ∀ x, HasDerivAt A (A' x) x) (hDh : ∀ x, HasDerivAt h (h' x) x) (x : ℝ) :
    HasDerivAt (naturalMomentDerivative κ hκ i A h)
      ((naturalMomentJet κ hκ i 2 A (Fin.cons A' (Fin.snoc 0 h)) +
        naturalMomentDerivative κ hκ i A h') x) x := by
  have hd := hasDerivAt_gaussianBGKMomentL hκ i
    (naturalSourceJet κ hκ 1 A (Fin.snoc 0 h))
    (naturalSourceJet κ hκ 2 A (Fin.cons A' (Fin.snoc 0 h)) + naturalSourceJet κ hκ 1 A (Fin.snoc 0 h'))
    (hasDerivAt_naturalSourceJet_one_spatial hκ hA A' h h' hDA hDh) x
  rw [map_add] at hd
  exact hd

end BGK

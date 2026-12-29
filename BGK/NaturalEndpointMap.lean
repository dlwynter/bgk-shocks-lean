module

public import BGK.NaturalMomentMap

/-! # Translation covariance and endpoint limits of the actual moment map -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction ContDiff

theorem tendsto_gaussianMomentL {n : ℕ} (κ : ℝ) (w : Velocity n → ℝ) (hw : Continuous w)
    (hi : Integrable (fun ξ => w ξ * Real.exp (-κ * squaredSpeed ξ)) (velocityMeasure n))
    (F : GaussianSourceSpace n) {g : Velocity n → ℝ} {l : Filter ℝ} [l.IsCountablyGenerated]
    (hlim : ∀ ξ, Tendsto (fun x => F (x, ξ)) l (𝓝 (g ξ))) :
    Tendsto (gaussianMomentL κ w hw hi F) l
      (𝓝 (∫ ξ, w ξ * Real.exp (-κ * squaredSpeed ξ) * g ξ ∂velocityMeasure n)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun ξ => (|w ξ| * Real.exp (-κ * squaredSpeed ξ)) * ‖F‖)
  · exact Eventually.of_forall fun x => (gaussianMoment_integrable κ w hw hi F x).aestronglyMeasurable
  · exact Eventually.of_forall fun x => Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (gaussianSource_abs_le F _) (by positivity)
  · exact (gaussian_abs_weight_integrable hi).mul_const ‖F‖
  · exact Eventually.of_forall fun ξ => tendsto_const_nhds.mul (hlim ξ)

theorem tendsto_gaussianBGKMomentL {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (i : MomentIndex n)
    (F : GaussianSourceSpace n) {g : Velocity n → ℝ} {l : Filter ℝ} [l.IsCountablyGenerated]
    (hlim : ∀ ξ, Tendsto (fun x => F (x, ξ)) l (𝓝 (g ξ)))
    (hTlim : ∀ ξ, Tendsto (fun x => gaussianTransportL n F (x, ξ)) l (𝓝 (g ξ))) :
    Tendsto (gaussianBGKMomentL κ hκ i F) l
      (𝓝 (kineticFlux i (fun ξ => Real.exp (-κ * squaredSpeed ξ) * g ξ))) := by
  have hJ := tendsto_gaussianMomentL κ (fun ξ => ξ 0 * momentWeight i ξ)
    ((continuous_apply 0).mul (continuous_momentWeight i)) (fluxWeight_gaussian_integrable i hκ)
    (gaussianTransportL n F) hTlim
  have hM := tendsto_gaussianMomentL κ (momentWeight i) (continuous_momentWeight i)
    (momentWeight_gaussian_integrable i hκ) (gaussianTransportL n F) hTlim
  have hS := tendsto_gaussianMomentL κ (momentWeight i) (continuous_momentWeight i)
    (momentWeight_gaussian_integrable i hκ) F hlim
  have hh := (hJ.add hM).sub hS
  change Tendsto (fun x => gaussianConservativeFluxL κ hκ i (gaussianTransportL n F) x +
    gaussianConservativeMomentL κ hκ i (gaussianTransportL n F) x -
    gaussianConservativeMomentL κ hκ i F x) l _
  simpa only [add_sub_cancel_right, kineticFlux, mul_assoc, gaussianConservativeFluxL, gaussianConservativeMomentL] using hh

theorem naturalSource_tendsto {n : ℕ} {κ : ℝ} (hκ : 0 < κ) {A : NaturalPath n}
    (hA : NaturalPathValid κ A) {a : NaturalState n} {l : Filter ℝ}
    (hlim : Tendsto A l (𝓝 a)) (ξ : Velocity n) :
    Tendsto (fun x => naturalSource κ hκ A (x, ξ)) l
      (𝓝 (naturalMaxwellian a ξ * Real.exp (κ * squaredSpeed ξ))) := by
  simp_rw [naturalSource_apply hκ hA]
  exact ((contDiff_naturalMaxwellian ξ).continuous.continuousAt.tendsto.comp hlim).mul_const _

theorem naturalMomentMap_tendsto {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (i : MomentIndex n)
    {A : NaturalPath n} (hA : NaturalPathValid κ A) {a : NaturalState n} {l : Filter ℝ}
    [l.IsCountablyGenerated] (hlim : Tendsto A l (𝓝 a))
    (hTlim : ∀ ξ, Tendsto (fun x => gaussianTransportL n (naturalSource κ hκ A) (x, ξ)) l
      (𝓝 (naturalMaxwellian a ξ * Real.exp (κ * squaredSpeed ξ)))) :
    Tendsto (naturalMomentMap κ hκ i A) l (𝓝 (kineticFlux i (naturalMaxwellian a))) := by
  have hh := tendsto_gaussianBGKMomentL hκ i (naturalSource κ hκ A) (naturalSource_tendsto hκ hA hlim) hTlim
  have he : (fun ξ => Real.exp (-κ * squaredSpeed ξ) *
      (naturalMaxwellian a ξ * Real.exp (κ * squaredSpeed ξ))) = naturalMaxwellian a := by
    funext ξ
    rw [mul_left_comm, ← Real.exp_add]
    simp only [neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
  rw [he] at hh
  exact hh

theorem naturalMomentMap_tendsto_atTop {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (i : MomentIndex n)
    {A : NaturalPath n} (hA : NaturalPathValid κ A) {a : NaturalState n}
    (hlim : Tendsto A atTop (𝓝 a)) :
    Tendsto (naturalMomentMap κ hκ i A) atTop (𝓝 (kineticFlux i (naturalMaxwellian a))) := by
  apply naturalMomentMap_tendsto hκ i hA hlim
  intro ξ
  exact tendsto_transportAverage_atTop (ξ 0)
    (gaussianSource_continuous_spatial (naturalSource κ hκ A) ξ)
    (fun x => gaussianSource_abs_le (naturalSource κ hκ A) (x, ξ)) (naturalSource_tendsto hκ hA hlim ξ)

theorem naturalMomentMap_tendsto_atBot {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (i : MomentIndex n)
    {A : NaturalPath n} (hA : NaturalPathValid κ A) {a : NaturalState n}
    (hlim : Tendsto A atBot (𝓝 a)) :
    Tendsto (naturalMomentMap κ hκ i A) atBot (𝓝 (kineticFlux i (naturalMaxwellian a))) := by
  apply naturalMomentMap_tendsto hκ i hA hlim
  intro ξ
  exact tendsto_transportAverage_atBot (ξ 0)
    (gaussianSource_continuous_spatial (naturalSource κ hκ A) ξ)
    (fun x => gaussianSource_abs_le (naturalSource κ hκ A) (x, ξ)) (naturalSource_tendsto hκ hA hlim ξ)

theorem naturalMomentOperator_zero_limits {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (i : MomentIndex n)
    {A : NaturalPath n} (hA : NaturalPathValid κ A) {aMinus aPlus : NaturalState n} {J : ℝ}
    (hleft : Tendsto A atBot (𝓝 aMinus)) (hright : Tendsto A atTop (𝓝 aPlus))
    (hJleft : kineticFlux i (naturalMaxwellian aMinus) = J)
    (hJright : kineticFlux i (naturalMaxwellian aPlus) = J) :
    Tendsto (naturalMomentOperator κ hκ i J A) atBot (𝓝 0) ∧
      Tendsto (naturalMomentOperator κ hκ i J A) atTop (𝓝 0) := by
  constructor
  · change Tendsto (fun x => naturalMomentMap κ hκ i A x - J) atBot (𝓝 0)
    simpa only [hJleft, sub_self] using (naturalMomentMap_tendsto_atBot hκ i hA hleft).sub_const J
  · change Tendsto (fun x => naturalMomentMap κ hκ i A x - J) atTop (𝓝 0)
    simpa only [hJright, sub_self] using (naturalMomentMap_tendsto_atTop hκ i hA hright).sub_const J

theorem naturalSourceJet_one_zero_limit {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {A : NaturalPath n} (hA : NaturalPathValid κ A) (h : NaturalPath n) {l : Filter ℝ}
    (hlim : Tendsto h l (𝓝 0)) (ξ : Velocity n) :
    Tendsto (fun x => naturalSourceJet κ hκ 1 A (Fin.snoc 0 h) (x, ξ)) l (𝓝 0) := by
  apply squeeze_zero_norm (a := fun x => naturalDerivativeBound n κ ‖A‖ 1 * ‖h x‖)
  · intro x
    rw [naturalSourceJet_apply hκ hA, Real.norm_eq_abs, weightedNaturalDifferential,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    have hb := naturalDifferential_gaussian_bound hκ (A.norm_coe_le_norm x) (hA x) 1
      (fun j => (Fin.snoc 0 h : Fin 1 → NaturalPath n) j x) ξ
    have he : (Fin.snoc 0 h : Fin 1 → NaturalPath n) 0 = h := rfl
    simpa only [Fin.prod_univ_one, he] using hb
  · simpa only [norm_zero, mul_zero] using hlim.norm.const_mul (naturalDerivativeBound n κ ‖A‖ 1)

theorem naturalMomentDerivative_zero_limit {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (i : MomentIndex n)
    {A : NaturalPath n} (hA : NaturalPathValid κ A) (h : NaturalPath n) {l : Filter ℝ}
    [l.IsCountablyGenerated] (hlim : Tendsto h l (𝓝 0))
    (hTlim : ∀ ξ, Tendsto
      (fun x => gaussianTransportL n (naturalSourceJet κ hκ 1 A (Fin.snoc 0 h)) (x, ξ)) l (𝓝 0)) :
    Tendsto (naturalMomentDerivative κ hκ i A h) l (𝓝 0) := by
  have hh := tendsto_gaussianBGKMomentL hκ i (naturalSourceJet κ hκ 1 A (Fin.snoc 0 h))
    (naturalSourceJet_one_zero_limit hκ hA h hlim) hTlim
  change Tendsto (gaussianBGKMomentL κ hκ i (naturalSourceJet κ hκ 1 A (Fin.snoc 0 h))) l (𝓝 0)
  simpa only [mul_zero, kineticFlux, integral_zero] using hh

/-- The derivative preserves decay at both ends, without requiring an
endpoint limit of the background path `A`. -/
theorem naturalMomentDerivative_zero_limits {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (i : MomentIndex n)
    {A : NaturalPath n} (hA : NaturalPathValid κ A) (h : NaturalPath n)
    (hleft : Tendsto h atBot (𝓝 0)) (hright : Tendsto h atTop (𝓝 0)) :
    Tendsto (naturalMomentDerivative κ hκ i A h) atBot (𝓝 0) ∧
      Tendsto (naturalMomentDerivative κ hκ i A h) atTop (𝓝 0) := by
  let F := naturalSourceJet κ hκ 1 A (Fin.snoc 0 h)
  constructor
  · apply naturalMomentDerivative_zero_limit hκ i hA h hleft
    intro ξ
    exact tendsto_transportAverage_atBot (ξ 0) (gaussianSource_continuous_spatial F ξ)
      (fun x => gaussianSource_abs_le F (x, ξ)) (naturalSourceJet_one_zero_limit hκ hA h hleft ξ)
  · apply naturalMomentDerivative_zero_limit hκ i hA h hright
    intro ξ
    exact tendsto_transportAverage_atTop (ξ 0) (gaussianSource_continuous_spatial F ξ)
      (fun x => gaussianSource_abs_le F (x, ξ)) (naturalSourceJet_one_zero_limit hκ hA h hright ξ)

def naturalPathTranslate {n : ℕ} (A : NaturalPath n) (s : ℝ) : NaturalPath n :=
  A.compContinuous ⟨fun x => x + s, continuous_id.add_const s⟩

theorem naturalPathTranslate_valid {n : ℕ} {κ : ℝ} {A : NaturalPath n}
    (hA : NaturalPathValid κ A) (s : ℝ) : NaturalPathValid κ (naturalPathTranslate A s) :=
  fun x => hA (x + s)

theorem naturalReconstruct_translate {n : ℕ} (A : NaturalPath n) (s x : ℝ) (ξ : Velocity n) :
    naturalReconstruct (naturalPathTranslate A s) x ξ = naturalReconstruct A (x + s) ξ :=
  transportAverage_translate (ξ 0) s x (fun y => naturalMaxwellian (A y) ξ)

theorem naturalMomentOperator_translate {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (i : MomentIndex n) (J : ℝ)
    {A : NaturalPath n} (hA : NaturalPathValid κ A) (s x : ℝ) :
    naturalMomentOperator κ hκ i J (naturalPathTranslate A s) x =
      naturalMomentOperator κ hκ i J A (x + s) := by
  change naturalMomentMap κ hκ i (naturalPathTranslate A s) x - J = naturalMomentMap κ hκ i A (x + s) - J
  rw [naturalMomentMap_apply hκ i (naturalPathTranslate_valid hA s), naturalMomentMap_apply hκ i hA,
    funext (naturalReconstruct_translate A s x)]
  rfl

end BGK

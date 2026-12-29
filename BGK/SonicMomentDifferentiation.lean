module

public import BGK.FluxSymbolIdentification
public import BGK.GaussianFactorization

/-! # Differentiating the Gaussian moment columns needed at the sonic state

The moment derivative is obtained from the already proved Gaussian-source
Fréchet derivative and bounded velocity-moment operator.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

def constantNaturalPathL (n : ℕ) : NaturalState n →L[ℝ] NaturalPath n :=
  LinearMap.mkContinuous
    { toFun := BoundedContinuousFunction.const ℝ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun a => by simp)

def naturalVelocityMoment {n : ℕ} (r : ℕ) (i : MomentIndex n) (η : NaturalState n) : ℝ :=
  ∫ ξ, (ξ 0) ^ r * momentWeight i ξ * naturalMaxwellian η ξ ∂velocityMeasure n

theorem hasDerivAt_naturalVelocityMoment {n : ℕ} {γ : ℝ → NaturalState n}
    {γ' : NaturalState n} {t : ℝ} (hγ : HasDerivAt γ γ' t) (hc : 0 < (γ t).2.2)
    (r : ℕ) (i : MomentIndex n) :
    HasDerivAt (fun s => naturalVelocityMoment r i (γ s))
      (∫ ξ, (ξ 0) ^ r * momentWeight i ξ *
        (naturalMaxwellian (γ t) ξ * naturalPhase γ' ξ) ∂velocityMeasure n) t := by
  let κ := (γ t).2.2 / 4
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hA : constantNaturalPathL n (γ t) ∈ NaturalPathInterior κ :=
    ⟨κ, hκ, fun _ => by change 2 * κ + κ ≤ (γ t).2.2; dsimp [κ]; linarith⟩
  let A := constantNaturalPathL n (γ t)
  let v := constantNaturalPathL n γ'
  let ev := BoundedContinuousFunction.evalCLM ℝ (0 : ℝ) (β := ℝ)
  let M := (ev.comp (gaussianVelocityMomentL κ hκ r i))
  have hS : HasFDerivAt (naturalSource κ hκ)
      (continuousMultilinearCurryFin1 ℝ (NaturalPath n) (GaussianSourceSpace n)
        (naturalSourceJet κ hκ 1 A)) A :=
    (hasFTaylorSeriesUpToOn_naturalSource hκ).hasFDerivAt (by simp)
      ((isOpen_naturalPathInterior κ).mem_nhds hA)
  have hd := (M.hasFDerivAt.comp A hS).comp_hasDerivAt t
    ((constantNaturalPathL n).hasFDerivAt.comp_hasDerivAt t hγ)
  have hval : M (naturalSourceJet κ hκ 1 A (Fin.snoc 0 v)) =
      ∫ ξ, (ξ 0) ^ r * momentWeight i ξ *
        (naturalMaxwellian (γ t) ξ * naturalPhase γ' ξ) ∂velocityMeasure n := by
    change gaussianVelocityMomentL κ hκ r i (naturalSourceJet κ hκ 1 A (Fin.snoc 0 v)) 0 = _
    rw [gaussianVelocityMomentL_apply]
    apply integral_congr_ae
    exact Eventually.of_forall fun ξ => by
      dsimp only
      rw [gaussianProfile_naturalSourceJet_one hκ (naturalPathInterior_valid hA)]
      rfl
  change HasDerivAt (fun s => M (naturalSource κ hκ (constantNaturalPathL n (γ s))))
    (M (naturalSourceJet κ hκ 1 A (Fin.snoc 0 v))) t at hd
  rw [hval] at hd
  apply hd.congr_of_eventuallyEq
  have hnear : ∀ᶠ s in 𝓝 t, constantNaturalPathL n (γ s) ∈ NaturalPathInterior κ :=
    ((constantNaturalPathL n).continuous.continuousAt.comp hγ.continuousAt).preimage_mem_nhds
      ((isOpen_naturalPathInterior κ).mem_nhds hA)
  filter_upwards [hnear] with s hs
  change naturalVelocityMoment r i (γ s) =
    gaussianVelocityMomentL κ hκ r i (naturalSource κ hκ (constantNaturalPathL n (γ s))) 0
  rw [gaussianVelocityMomentL_apply]
  apply integral_congr_ae
  exact Eventually.of_forall fun ξ => by
    dsimp only
    rw [gaussianProfile_naturalSource hκ (naturalPathInterior_valid hs)]
    rfl

theorem velocityMomentSymbol_naturalDirection {n : ℕ} (η h : NaturalState n)
    (r : ℕ) (i : CollisionIndex n) :
    velocityMomentSymbol η r (naturalDirectionCoefficients h) i =
      (∫ ξ, (ξ 0) ^ r * momentWeight (collisionMomentIndex i) ξ *
        (naturalMaxwellian η ξ * naturalPhase h ξ) ∂velocityMeasure n : ℝ) := by
  unfold velocityMomentSymbol
  calc
    _ = ∫ ξ, (((ξ 0) ^ r * momentWeight (collisionMomentIndex i) ξ *
        (naturalMaxwellian η ξ * naturalPhase h ξ) : ℝ) : ℂ) ∂velocityMeasure n := by
      apply integral_congr_ae
      exact Eventually.of_forall fun ξ => by
        dsimp only
        simp only [velocityMomentIntegrand, collisionPolynomial_naturalDirection,
          collisionWeight, Complex.ofReal_mul, Complex.ofReal_pow]
        ring
    _ = _ := integral_ofReal

def fluxVelocityMoment (n r : ℕ) (i : CollisionIndex n) (b : FluxState) : ℝ :=
  ∫ ξ, (ξ 0) ^ r * collisionWeight i ξ *
    fluxChartMaxwellian n b.1 b.2.1 b.2.2 ξ ∂velocityMeasure n

theorem fluxVelocityMoment_eq_natural {n r : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (i : CollisionIndex n) :
    fluxVelocityMoment n r i b = naturalVelocityMoment r (collisionMomentIndex i) (fluxNaturalState n b) := by
  unfold fluxVelocityMoment naturalVelocityMoment
  apply integral_congr_ae
  exact Eventually.of_forall fun ξ => by
    dsimp only
    rw [fluxNaturalState, fluxPhysicalState,
      naturalMaxwellian_physicalToNatural (one_div_pos.mpr hy) (fluxChartTemperature_pos hy hp)]
    rfl

theorem hasDerivAt_fluxVelocityMoment {n r : ℕ} {γ : ℝ → FluxState} {γ' : FluxState} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) (hy : 0 < (γ t).1)
    (hp : (γ t).2.1 ^ 2 * (γ t).1 < (γ t).2.2) (i : CollisionIndex n) :
    HasDerivAt (fun s => fluxVelocityMoment n r i (γ s))
      (∫ ξ, (ξ 0) ^ r * collisionWeight i ξ *
        (naturalMaxwellian (fluxNaturalState n (γ t)) ξ *
          naturalPhase (fderiv ℝ (fluxNaturalState n) (γ t) γ') ξ) ∂velocityMeasure n) t := by
  have hn := ((contDiffAt_fluxNaturalState n hy (fluxChartTemperature_pos hy hp)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t hγ
  have hc : 0 < (fluxNaturalState n (γ t)).2.2 := by
    change 0 < 1 / (2 * fluxChartTemperature (γ t).1 (γ t).2.1 (γ t).2.2)
    positivity [fluxChartTemperature_pos hy hp]
  have hd := hasDerivAt_naturalVelocityMoment hn hc r (collisionMomentIndex i)
  apply hd.congr_of_eventuallyEq
  have hpos : ∀ᶠ s in 𝓝 t, 0 < (γ s).1 := hγ.continuousAt.fst.eventually (lt_mem_nhds hy)
  have hpressure : ∀ᶠ s in 𝓝 t, (γ s).2.1 ^ 2 * (γ s).1 < (γ s).2.2 :=
    ((hγ.continuousAt.snd.fst.pow 2).mul hγ.continuousAt.fst).eventually_lt hγ.continuousAt.snd.snd hp
  filter_upwards [hpos, hpressure] with s hs hsp
  exact fluxVelocityMoment_eq_natural hs hsp i

end BGK

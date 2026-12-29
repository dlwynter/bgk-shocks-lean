module

public import BGK.NonsonicFluxKernel
public import BGK.SonicFluxCoordinates

/-! # Actual nonsonic flux-chart coordinates, including transverse exclusion -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter MeasureTheory
open scoped Topology ComplexConjugate

def fluxEnergyJ (n : ℕ) (b : FluxState) : ℝ :=
  ((gasDimension n + 2) * b.2.2 * b.1 - 3 * (gasDimension n + 1) * b.2.1 ^ 2 * b.1 ^ 2) / 2

theorem fluxChartDirection_J_flux {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) :
    velocityMomentSymbol (fluxNaturalState n b) 1 (fluxChartDirection n b (0, (1, 0))) =
      Pi.single none 1 + (fluxEnergyJ n b : ℂ) • Pi.single (some none) 1 := by
  have hγ : HasDerivAt (fun s : ℝ => (b.1, (s, b.2.2))) (0, (1, 0)) b.2.1 :=
    (hasDerivAt_const b.2.1 b.1).prodMk ((hasDerivAt_id b.2.1).prodMk (hasDerivAt_const b.2.1 b.2.2))
  funext i
  have hm := hasDerivAt_fluxVelocityMoment (n := n) (r := 1) hγ hy hp i
  have hnear : (fun s => fluxVelocityMoment n 1 i (b.1, (s, b.2.2))) =ᶠ[𝓝 b.2.1]
      (fun s => fluxChartCollisionFlux n b.1 s b.2.2 i) := by
    have hpres := ((continuous_id.pow 2).mul continuous_const).continuousAt.eventually_lt
      continuous_const.continuousAt hp
    filter_upwards [hpres] with s hs
    exact fluxVelocityMoment_one (b := (b.1, (s, b.2.2))) hy hs i
  let C : CollisionIndex n → ℝ := fun i =>
    (if i = none then 1 else 0) + (if i = some none then fluxEnergyJ n b else 0)
  have hE : HasDerivAt (fun s => fluxChartCollisionFlux n b.1 s b.2.2 i) (C i) b.2.1 := by
    cases i with
    | none => convert! (hasDerivAt_id b.2.1) using 1 <;> simp [C, fluxChartCollisionFlux] <;> rfl
    | some i => cases i with
      | none =>
        simp only [C, reduceCtorEq, ite_false, ite_true, zero_add]
        unfold fluxChartCollisionFlux fluxChartEnergyFlux fluxEnergyJ
        convert ((hasDerivAt_id b.2.1).div_const 2).mul
          ((hasDerivAt_const b.2.1 ((gasDimension n + 2) * b.2.2 * b.1)).sub
            ((((hasDerivAt_id b.2.1).pow 2).const_mul (gasDimension n + 1)).mul_const (b.1 ^ 2))) using 1
          <;> (try funext s) <;> dsimp <;> ring
      | some j => simpa [C, fluxChartCollisionFlux] using
          hasDerivAt_const b.2.1 (if j = 0 then b.2.2 else (0 : ℝ))
  have he := hm.unique (hE.congr_of_eventuallyEq hnear)
  change velocityMomentSymbol (fluxNaturalState n b) 1
    (naturalDirectionCoefficients (fderiv ℝ (fluxNaturalState n) b (0, (1, 0)))) i = _
  rw [velocityMomentSymbol_naturalDirection]
  change (∫ ξ, (ξ 0) ^ 1 * momentWeight (collisionMomentIndex i) ξ *
    (naturalMaxwellian (fluxNaturalState n b) ξ *
      naturalPhase (fderiv ℝ (fluxNaturalState n) b (0, (1, 0))) ξ) ∂velocityMeasure n) = C i at he
  rw [he]
  by_cases hi : i = none <;> by_cases hE : i = some none <;> simp [C, Pi.single_apply, hi, hE]

def physicalFluxChartL (n : ℕ) (b : FluxState) : ComplexFluxState →ₗ[ℂ] CollisionCoefficients n where
  toFun w := w.1 • fluxChartDirection n b (1, (0, 0)) +
    w.2.1 • fluxChartDirection n b (0, (1, 0)) + w.2.2 • fluxChartDirection n b (0, (0, 1))
  map_add' := by intros; simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' := by intros; simp only [Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul]; rfl

theorem physicalFluxChartL_longitudinal {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (w : ComplexFluxState) :
    physicalFluxChartL n b w ∈ longitudinalCoefficients n := by
  have hc (v : FluxState) : fluxChartDirection n b v ∈ longitudinalCoefficients n := by
    intro j hj
    change ((fderiv ℝ (fluxNaturalState n) b v).2.1 j : ℂ) = 0
    rw [fderiv_fluxNaturalState_transverse hy (fluxChartTemperature_pos hy hp) hj, Complex.ofReal_zero]
  exact (longitudinalCoefficients n).add_mem
    ((longitudinalCoefficients n).add_mem ((longitudinalCoefficients n).smul_mem _ (hc _))
      ((longitudinalCoefficients n).smul_mem _ (hc _))) ((longitudinalCoefficients n).smul_mem _ (hc _))

theorem physicalFluxChartL_real (n : ℕ) (b w : FluxState) :
    physicalFluxChartL n b ((w.1 : ℂ), ((w.2.1 : ℂ), (w.2.2 : ℂ))) = fluxChartDirection n b w := by
  let L := (naturalDirectionCoefficientsL n).comp (fderiv ℝ (fluxNaturalState n) b).toLinearMap
  have hw : w = w.1 • (1, (0, 0)) + w.2.1 • (0, (1, 0)) + w.2.2 • (0, (0, 1)) := by
    ext <;> simp
  change _ = L w
  conv_rhs => rw [hw, map_add, map_add, map_smul, map_smul, map_smul]
  change _ = w.1 • fluxChartDirection n b (1, (0, 0)) +
    w.2.1 • fluxChartDirection n b (0, (1, 0)) + w.2.2 • fluxChartDirection n b (0, (0, 1))
  simp only [physicalFluxChartL, LinearMap.coe_mk, AddHom.coe_mk, Complex.coe_smul]

theorem physicalFluxChartL_flux {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (w : ComplexFluxState) :
    longitudinalExtractL n (velocityMomentSymbol (fluxNaturalState n b) 1 (physicalFluxChartL n b w)) =
      (w.2.1, (w.2.2, w.1 * (fluxEnergyY n b : ℂ) +
        w.2.1 * (fluxEnergyJ n b : ℂ) + w.2.2 * (fluxEnergyP n b : ℂ))) := by
  have hlin : velocityMomentSymbol (fluxNaturalState n b) 1 (physicalFluxChartL n b w) =
      w.1 • velocityMomentSymbol (fluxNaturalState n b) 1 (fluxChartDirection n b (1, (0, 0))) +
      w.2.1 • velocityMomentSymbol (fluxNaturalState n b) 1 (fluxChartDirection n b (0, (1, 0))) +
      w.2.2 • velocityMomentSymbol (fluxNaturalState n b) 1 (fluxChartDirection n b (0, (0, 1))) := by
    change (velocityMomentSymbolL _ (fluxNaturalState_c_pos hy hp) 1)
      (w.1 • fluxChartDirection n b (1, (0, 0)) + w.2.1 • fluxChartDirection n b (0, (1, 0)) +
        w.2.2 • fluxChartDirection n b (0, (0, 1))) = _
    simp only [map_add, map_smul]
    rfl
  rw [hlin, fluxChartDirection_Y_flux hy hp, fluxChartDirection_J_flux hy hp,
    fluxChartDirection_P_flux hy hp]
  simp [longitudinalExtractL, Pi.single_apply]

theorem physicalFluxChartL_injective {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hY : fluxEnergyY n b ≠ 0) :
    Function.Injective (physicalFluxChartL n b) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  have he := physicalFluxChartL_flux (n := n) hy hp w
  rw [hw] at he
  have hz : velocityMomentSymbol (fluxNaturalState n b) 1 0 = 0 :=
    (velocityMomentSymbolL _ (fluxNaturalState_c_pos hy hp) 1).map_zero
  rw [hz, map_zero] at he
  have hj : w.2.1 = 0 := (congrArg Prod.fst he).symm
  have hp' : w.2.2 = 0 := (congrArg (fun a : ComplexFluxState => a.2.1) he).symm
  have hy' : w.1 = 0 := by
    have hh := congrArg (fun a : ComplexFluxState => a.2.2) he
    simp only [hj, hp', zero_mul, add_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_right (Complex.ofReal_ne_zero.mpr hY)
  exact Prod.ext hy' (Prod.ext hj hp')

theorem physicalFluxChartL_surjective_longitudinal {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hY : fluxEnergyY n b ≠ 0)
    {a : CollisionCoefficients n} (ha : a ∈ longitudinalCoefficients n) :
    ∃ w : ComplexFluxState, physicalFluxChartL n b w = a := by
  let A := (longitudinalExtractL n).comp (physicalFluxChartL n b)
  have hinj : Function.Injective A := by
    intro w v h
    exact physicalFluxChartL_injective hy hp hY (longitudinalExtractL_inj
      (physicalFluxChartL_longitudinal hy hp w) (physicalFluxChartL_longitudinal hy hp v) h)
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.mp hinj) (longitudinalExtractL n a)
  exact ⟨w, longitudinalExtractL_inj (physicalFluxChartL_longitudinal hy hp w) ha hw⟩

def physicalFluxChartEquiv {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hY : fluxEnergyY n b ≠ 0) :
    ComplexFluxState ≃L[ℂ] longitudinalCoefficients n :=
  (LinearEquiv.ofBijective ((physicalFluxChartL n b).codRestrict (longitudinalCoefficients n)
    (physicalFluxChartL_longitudinal hy hp))
    ⟨fun _ _ h => physicalFluxChartL_injective hy hp hY (congrArg Subtype.val h),
      fun a => by
        obtain ⟨w, hw⟩ := physicalFluxChartL_surjective_longitudinal hy hp hY a.property
        exact ⟨w, Subtype.ext hw⟩⟩).toContinuousLinearEquiv

end BGK

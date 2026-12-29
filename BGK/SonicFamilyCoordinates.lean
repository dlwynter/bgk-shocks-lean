module

public import BGK.FluxSonicRealKernel

/-! # Continuous coordinates along the actual sonic family

Parameters range only over positive masses on the sonic family. No
constant-rank assertion in an open set of arbitrary Gaussian states is used.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology ComplexConjugate

abbrev SonicParameter := {m : ℝ // 0 < m}

theorem continuous_sonicFluxState (n : ℕ) :
    Continuous (fun m : SonicParameter => sonicFluxState n m.val) := by
  have hd : gasDimension n + 1 ≠ 0 := by have := gasDimension_ge_one n; linarith
  unfold sonicFluxState sonicVolume downstreamVolume momentumFlux
  have hv : Continuous (fun m : SonicParameter => m.val) := continuous_subtype_val
  exact ((continuous_const.add (((hv.pow 2).add continuous_const |>.add continuous_const).div
    (continuous_const.mul (hv.pow 2)) (fun m => mul_ne_zero hd (pow_ne_zero _ m.property.ne')))).div_const 2).prodMk
    (hv.prodMk ((hv.pow 2).add continuous_const))

theorem continuous_sonicNaturalState (n : ℕ) :
    Continuous (fun m : SonicParameter => sonicNaturalState n m.val) := by
  apply continuous_iff_continuousAt.mpr
  intro m
  obtain ⟨hy, hp⟩ := sonicVolume_physical (gasDimension_ge_one n) m.property
  exact (contDiffAt_fluxNaturalState n hy (fluxChartTemperature_pos hy hp)).continuousAt.comp
    (continuous_sonicFluxState n).continuousAt

theorem continuous_sonicChartDerivative (n : ℕ) :
    Continuous (fun m : SonicParameter => fderiv ℝ (fluxNaturalState n) (sonicFluxState n m.val)) := by
  apply continuous_iff_continuousAt.mpr
  intro m
  obtain ⟨hy, hp⟩ := sonicVolume_physical (gasDimension_ge_one n) m.property
  exact ((contDiffAt_fluxNaturalState n hy (fluxChartTemperature_pos hy hp)).continuousAt_fderiv
    (by simp)).comp (continuous_sonicFluxState n).continuousAt

theorem continuous_sonicChartCoefficients (n : ℕ) (w : FluxState) :
    Continuous (fun m : SonicParameter => naturalDirectionCoefficients
      (fderiv ℝ (fluxNaturalState n) (sonicFluxState n m.val) w)) :=
  (naturalDirectionCoefficientsL n).toContinuousLinearMap.continuous.comp
    ((continuous_sonicChartDerivative n).clm_apply continuous_const)

theorem continuous_sonicCenterCoefficients (n : ℕ) :
    Continuous (fun m : SonicParameter => sonicCenterCoefficients n m.val) :=
  continuous_sonicChartCoefficients n (1, (0, 0))

theorem continuous_sonicMassFluxCoefficients (n : ℕ) :
    Continuous (fun m : SonicParameter => sonicMassFluxCoefficients n m.val) :=
  continuous_sonicChartCoefficients n (0, (1, 0))

theorem continuous_sonicPressureCoefficients (n : ℕ) :
    Continuous (fun m : SonicParameter => sonicPressureCoefficients n m.val) :=
  continuous_sonicChartCoefficients n (0, (0, 1))

/-- Finite collision columns control the operator-norm topology. -/
theorem continuous_collisionOperator_of_columns {X : Type*} [TopologicalSpace X]
    {n : ℕ} (F : X → CollisionOperator n)
    (hc : ∀ j i, Continuous (fun x => F x (Pi.single j 1) i)) : Continuous F := by
  have he : F = fun x => collisionOperatorFromColumns (fun j i => F x (Pi.single j 1) i) := by
    funext x
    exact ((collisionOperatorFromColumns (n := n)).apply_symm_apply (F x)).symm
  rw [he]
  exact collisionOperatorFromColumns.continuous.comp (continuous_pi fun j => continuous_pi fun i => hc j i)

theorem continuous_collisionPair {X : Type*} [TopologicalSpace X] {n : ℕ}
    {a b : X → CollisionCoefficients n} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => collisionPair (a x) (b x)) := by
  unfold collisionPair
  apply continuous_finsetSum
  intro i _
  exact (Complex.continuous_conj.comp ((continuous_apply i).comp ha)).mul ((continuous_apply i).comp hb)

theorem continuous_sonicProjection_apply (n : ℕ) {a : SonicParameter → CollisionCoefficients n}
    (ha : Continuous a) :
    Continuous (fun m : SonicParameter => fluxKernelProjection (sonicNaturalState n m.val)
      (sonicNaturalState_temperature_pos m.property) (a m)) := by
  have he : (fun m : SonicParameter => fluxKernelProjection (sonicNaturalState n m.val)
      (sonicNaturalState_temperature_pos m.property) (a m)) =
      fun m => (collisionPair (sonicCenterCoefficients n m.val) (a m) /
        collisionPair (sonicCenterCoefficients n m.val) (sonicCenterCoefficients n m.val)) •
          sonicCenterCoefficients n m.val := by
    funext m
    exact fluxKernelProjection_sonic_formula m.property (a m)
  rw [he]
  exact ((continuous_collisionPair (continuous_sonicCenterCoefficients n) ha).div
    (continuous_collisionPair (continuous_sonicCenterCoefficients n) (continuous_sonicCenterCoefficients n))
    (fun m => sonicCenterCoefficients_pair_self_ne_zero m.property)).smul (continuous_sonicCenterCoefficients n)

/-- Continuity of the existing orthogonal flux-kernel projection, in
operator norm, proved from its actual normalized kernel vector. -/
theorem continuous_sonicFluxKernelProjection (n : ℕ) :
    Continuous (fun m : SonicParameter =>
      (fluxKernelProjection (sonicNaturalState n m.val)
        (sonicNaturalState_temperature_pos m.property)).toContinuousLinearMap) := by
  apply continuous_collisionOperator_of_columns
  intro j i
  exact (continuous_apply i).comp (continuous_sonicProjection_apply n (a := fun _ => Pi.single j 1) continuous_const)

theorem continuous_sonicFluxChartCLM (n : ℕ) :
    Continuous (fun m : SonicParameter => (sonicFluxChartL n m.val).toContinuousLinearMap) := by
  let e0 : ComplexFluxState →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)
  let ej : ComplexFluxState →L[ℂ] ℂ := (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))
  let ep : ComplexFluxState →L[ℂ] ℂ := (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))
  have he : (fun m : SonicParameter => (sonicFluxChartL n m.val).toContinuousLinearMap) =
      fun m => e0.smulRight (sonicCenterCoefficients n m.val) +
        ej.smulRight (sonicMassFluxCoefficients n m.val) + ep.smulRight (sonicPressureCoefficients n m.val) := by
    funext m
    apply ContinuousLinearMap.ext
    intro w
    rfl
  rw [he]
  exact (((ContinuousLinearMap.smulRightL ℂ ComplexFluxState (CollisionCoefficients n) e0).continuous.comp
    (continuous_sonicCenterCoefficients n)).add
    ((ContinuousLinearMap.smulRightL ℂ ComplexFluxState (CollisionCoefficients n) ej).continuous.comp
      (continuous_sonicMassFluxCoefficients n))).add
    ((ContinuousLinearMap.smulRightL ℂ ComplexFluxState (CollisionCoefficients n) ep).continuous.comp
      (continuous_sonicPressureCoefficients n))

end BGK

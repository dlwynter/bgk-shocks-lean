module

public import BGK.SonicFamilyKernel

/-! # Parameter continuity of the corrected physical sonic coordinates -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

def sonicChartMatrixEquiv {n : ℕ} {m : ℝ} (hm : 0 < m) : ComplexFluxState ≃L[ℂ] ComplexFluxState :=
  (sonicFluxChartEquiv (n := n) hm).trans (longitudinalOutputEquiv n)

theorem continuous_sonicChartMatrix (n : ℕ) :
    Continuous (fun m : SonicParameter => (sonicChartMatrixEquiv (n := n) m.property : FluxOperator)) := by
  have he : (fun m : SonicParameter => (sonicChartMatrixEquiv (n := n) m.property : FluxOperator)) =
      fun m => (longitudinalExtractL n).toContinuousLinearMap.comp (sonicFluxChartL n m.val).toContinuousLinearMap := by
    funext m
    apply ContinuousLinearMap.ext
    intro w
    rfl
  rw [he]
  exact (continuous_sonicFluxChartCLM n).const_clm_comp _

theorem continuous_sonicChartMatrixInverse (n : ℕ) :
    Continuous (fun m : SonicParameter => ((sonicChartMatrixEquiv (n := n) m.property).symm : FluxOperator)) := by
  have he : (fun m : SonicParameter => ((sonicChartMatrixEquiv (n := n) m.property).symm : FluxOperator)) =
      fun m => Ring.inverse (sonicChartMatrixEquiv (n := n) m.property : FluxOperator) := by
    funext m
    exact (Ring.inverse_unit (sonicChartMatrixEquiv (n := n) m.property).toUnit).symm
  rw [he]
  apply continuous_iff_continuousAt.mpr
  intro m
  have hi : ContinuousAt (Ring.inverse : FluxOperator → FluxOperator)
      (sonicChartMatrixEquiv (n := n) m.property : FluxOperator) :=
    NormedRing.inverse_continuousAt (sonicChartMatrixEquiv (n := n) m.property).toUnit
  exact hi.comp (f := fun s : SonicParameter => (sonicChartMatrixEquiv (n := n) s.property : FluxOperator))
    (continuous_sonicChartMatrix n).continuousAt

theorem continuous_sonicFluxChartDecode (n : ℕ) :
    Continuous (fun m : SonicParameter => sonicFluxChartDecode (n := n) m.property) := by
  have he : (fun m : SonicParameter => sonicFluxChartDecode (n := n) m.property) =
      fun m => ((sonicChartMatrixEquiv (n := n) m.property).symm : FluxOperator).comp
        (longitudinalExtractL n).toContinuousLinearMap := by
    funext m
    apply ContinuousLinearMap.ext
    intro a
    rfl
  rw [he]
  exact (continuous_sonicChartMatrixInverse n).clm_comp_const _

theorem continuous_sonicChartCenterFunctional (n : ℕ) :
    Continuous (fun m : SonicParameter => (sonicChartCenterFunctional (n := n) m.property).toContinuousLinearMap) := by
  apply continuous_clm_apply.mpr
  intro a
  change Continuous (fun m : SonicParameter => collisionPair (sonicCenterCoefficients n m.val) a /
    collisionPair (sonicCenterCoefficients n m.val) (sonicCenterCoefficients n m.val))
  exact (continuous_collisionPair (continuous_sonicCenterCoefficients n) continuous_const).div
    (continuous_collisionPair (continuous_sonicCenterCoefficients n) (continuous_sonicCenterCoefficients n))
      (fun m => sonicCenterCoefficients_pair_self_ne_zero m.property)

theorem continuous_sonicChartCenterLeak (n : ℕ) :
    Continuous (fun m : SonicParameter => (sonicChartCenterLeak (n := n) m.property).toContinuousLinearMap) := by
  apply continuous_clm_apply.mpr
  intro w
  change Continuous (fun m : SonicParameter =>
    (sonicChartCenterFunctional (n := n) m.property).toContinuousLinearMap
      ((sonicFluxChartL n m.val).toContinuousLinearMap (0, w.2)))
  exact (continuous_sonicChartCenterFunctional n).clm_apply
    ((continuous_sonicFluxChartCLM n).clm_apply continuous_const)

theorem continuous_sonicChartLeakOperator (n : ℕ) :
    Continuous (fun m : SonicParameter => sonicChartLeakOperator (n := n) m.property) := by
  apply continuous_clm_apply.mpr
  intro w
  change Continuous (fun m : SonicParameter =>
    ((sonicChartCenterLeak (n := n) m.property).toContinuousLinearMap w, ((0 : ℂ), (0 : ℂ))))
  exact ((continuous_sonicChartCenterLeak n).clm_apply continuous_const).prodMk continuous_const

theorem continuous_sonicChartShear (n : ℕ) (z : ℂ) :
    Continuous (fun m : SonicParameter => (sonicChartShear (n := n) m.property z : FluxOperator)) := by
  have he : (fun m : SonicParameter => (sonicChartShear (n := n) m.property z : FluxOperator)) =
      fun m => 1 + z • sonicChartLeakOperator (n := n) m.property := by
    funext m
    exact sonicChartShear_operator m.property z
  rw [he]
  exact continuous_const.add ((continuous_sonicChartLeakOperator n).const_smul z)

end BGK

module

public import BGK.ReducedCharts

/-! # Arbitrarily small regular perturbations of the actual BGK equation -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter MeasureTheory
open scoped Topology ZeroAtInfty

attribute [local irreducible] borderedBGKMap borderedBGKDerivative

def BGKReducedChart.reducedMap {n : ℕ}
    {V : Submodule ℝ (ConservativeDeviation × ℝ)}
    {N : Set (ℝ × ConservativeDeviation)} (c : BGKReducedChart n V N)
    (P : (ConservativeDeviation × ℝ) →L[ℝ] V) : BGKReductionCoordinates V → V :=
  fun k => P (borderedBGKMap n (c.param k))

theorem BGKReducedChart.contDiffOn_reducedMap {n : ℕ}
    {V : Submodule ℝ (ConservativeDeviation × ℝ)}
    {N : Set (ℝ × ConservativeDeviation)} (c : BGKReducedChart n V N)
    (hND : N ⊆ ConservativeContinuationDomain n)
    (P : (ConservativeDeviation × ℝ) →L[ℝ] V) :
    ContDiffOn ℝ 2 (c.reducedMap P) c.domain := by
  have hc : ContDiffOn ℝ 2 (borderedBGKMap n) (ConservativeContinuationDomain n) :=
    (contDiffOn_borderedBGKMap n).of_le (by simp)
  have hp : ContDiff ℝ 2 P := ContinuousLinearMap.contDiff (𝕜 := ℝ)
    (E := ConservativeDeviation × ℝ) (F := V) (n := 2) P
  exact hp.comp_contDiffOn (hc.comp c.smooth (fun k hk => hND (c.mapsTo hk)))

/-- Sard is applied to an actual finite cover of the BGK quotient level.
The conclusion concerns the full original total BGK derivative at every
perturbed zero in the compact container. There is no assumed transversality
or invertibility along the branch. -/
theorem exists_small_regular_borderedBGK_value {n : ℕ}
    (V : Submodule ℝ (ConservativeDeviation × ℝ)) [FiniteDimensional ℝ V]
    {N C : Set (ℝ × ConservativeDeviation)} (hN : IsOpen N)
    (hND : N ⊆ ConservativeContinuationDomain n) (hC : IsCompact C) (hCN : C ⊆ N)
    (hlevel : ∀ z ∈ C, V.mkQL (borderedBGKMap n z) = 0)
    (hV : ∀ z ∈ N, (borderedBGKDerivative n z).range ⊔ V = ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ConservativeDeviation × ℝ, v ∈ V ∧ ‖v‖ < ε ∧
      ∀ z ∈ C, borderedBGKMap n z = v →
        Function.Surjective (fderiv ℝ (borderedBGKMap n) z) := by
  classical
  obtain ⟨s, hs⟩ := exists_finite_BGKReducedChart_cover V hN hND hC hCN hlevel hV
  let P := (Submodule.ClosedComplemented.of_finiteDimensional V).choose
  have hP : ∀ v : V, P v = v := (Submodule.ClosedComplemented.of_finiteDimensional V).choose_spec
  letI : MeasurableSpace V := borel V
  letI : BorelSpace V := ⟨rfl⟩
  obtain ⟨v, hv, hregular⟩ := exists_small_common_regular_value (F := V)
    (fun _ : s => BGKReductionCoordinates V)
    (fun c : s => c.val.reducedMap P) (fun c : s => c.val.domain)
    (fun c => c.val.open_domain) (fun c => c.val.contDiffOn_reducedMap hND P)
    (fun _ => by simp [BGKReductionCoordinates]) Measure.addHaar hε
  refine ⟨(v : ConservativeDeviation × ℝ), v.property, hv, fun z hz hG => ?_⟩
  obtain ⟨c, hcs, hzc⟩ := mem_iUnion₂.mp (hs hz)
  obtain ⟨k, hk, hkz⟩ := c.covers ⟨hzc, hlevel z hz⟩
  have hrv : c.reducedMap P k = v := by
    change P (borderedBGKMap n (c.param k)) = v
    rw [hkz, hG]
    exact hP v
  have hred := hregular ⟨c, hcs⟩ k hk hrv
  have hparam : HasFDerivAt c.param (fderiv ℝ c.param k) k :=
    ((c.smooth.contDiffAt (c.open_domain.mem_nhds hk)).differentiableAt (by norm_num)).hasFDerivAt
  have hlev : (fun u => V.mkQL (borderedBGKMap n (c.param u))) =ᶠ[𝓝 k] 0 := by
    filter_upwards [c.open_domain.mem_nhds hk] with u hu
    exact c.level u hu
  have hsurj := borderedBGK_surjective_of_regular_reduced_chart
    (hND (c.mapsTo hk)) hparam V (hV _ (c.mapsTo hk)) P hP hlev hred
  simpa only [hkz] using hsurj

end BGK

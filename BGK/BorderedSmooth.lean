module

public import BGK.ConservativeReferenceSmooth
public import BGK.ClosedEmbeddingCalculus

/-! # Smoothness of the actual bordered equation in the original C₀ spaces -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter
open scoped Topology ContDiff ZeroAtInfty BoundedContinuousFunction

def upstreamConservativeFlux (n : ℕ) (Ma : ℝ) : ConservativeState :=
  (upstreamSpeed n Ma, (momentumFlux (upstreamSpeed n Ma), energyFlux (gasDimension n) (upstreamSpeed n Ma)))

theorem contDiff_upstreamConservativeFlux (n : ℕ) : ContDiff ℝ ∞ (upstreamConservativeFlux n) := by
  unfold upstreamConservativeFlux upstreamSpeed momentumFlux energyFlux
  fun_prop

def gaussianContinuationMomentBCF (n : ℕ) (κ : ℝ) (hκ : 0 < κ)
    (z : ℝ × ConservativeDeviation) : ConservativePath :=
  assembleConservativePathL (longitudinalMomentPathL n
    (fullFluxPathMomentOperator κ hκ (fun _ => 0) (conservativeChartPath n z))) -
      weightedConstantPathL 1 (upstreamConservativeFlux n z.1)

theorem gaussianContinuationMomentBCF_apply (n : ℕ) {κ : ℝ} (hκ : 0 < κ)
    (z : ℝ × ConservativeDeviation) (x : ℝ) :
    gaussianContinuationMomentBCF n κ hκ z x =
      fluxEvaluationL x (longitudinalMomentPathL n
        (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n (upstreamSpeed n z.1))
          (conservativeChartPath n z))) := by
  rw [fullFluxPathMomentOperator_flux_shift hκ]
  change _ = _
  simp only [gaussianContinuationMomentBCF, sub_apply, assembleConservativePathL_apply,
    weightedConstantPathL_apply, one_apply, one_smul, map_sub]
  rfl

theorem contDiffAt_gaussianContinuationMomentBCF {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {z : ℝ × ConservativeDeviation} (hz : z ∈ ConservativeContinuationDomain n)
    (hA : conservativeChartPath n z ∈ FluxPathGaussianDomain n κ) :
    ContDiffAt ℝ ∞ (gaussianContinuationMomentBCF n κ hκ) z := by
  apply ContDiffAt.sub
  · exact assembleConservativePathL.contDiff.contDiffAt.comp z
      ((longitudinalMomentPathL n).contDiff.contDiffAt.comp z
        ((contDiffAt_fullFluxPathMomentOperator hκ (fun _ => 0) hA).comp z
          (contDiffAt_conservativeChartPath hz)))
  · exact (weightedConstantPathL 1).contDiff.contDiffAt.comp z
      ((contDiff_upstreamConservativeFlux n).contDiffAt.comp z contDiffAt_fst)

theorem borderedMoment_embedded_eq {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {z : ℝ × ConservativeDeviation} (hz : z ∈ ConservativeContinuationDomain n)
    (hA : conservativeChartPath n z ∈ FluxPathGaussianDomain n κ) :
    conservativeC0Embedding (borderedBGKMap n z).1 = gaussianContinuationMomentBCF n κ hκ z := by
  rw [borderedBGKMap, dif_pos hz]
  apply BoundedContinuousFunction.ext
  intro x
  change continuationMomentValue hz x = _
  rw [gaussianContinuationMomentBCF_apply]
  have hA' := (continuationFluxPath_eq_chart hz).symm ▸ hA
  rw [continuationMomentValue_eq_flux hz hκ hA', continuationFluxPath_eq_chart hz]

theorem contDiffAt_borderedMoment_embedded {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) :
    ContDiffAt ℝ ∞ (fun w => conservativeC0Embedding (borderedBGKMap n w).1) z := by
  obtain ⟨κ, hκ, hA⟩ := exists_continuationGaussianBand hz
  rw [continuationFluxPath_eq_chart hz] at hA
  have he : (fun w => conservativeC0Embedding (borderedBGKMap n w).1) =ᶠ[𝓝 z]
      gaussianContinuationMomentBCF n κ hκ := by
    have hband := (contDiffAt_conservativeChartPath hz).continuousAt.eventually
      ((isOpen_fluxPathGaussianDomain n κ).mem_nhds hA)
    filter_upwards [(isOpen_conservativeContinuationDomain n).mem_nhds hz, hband] with w hw hwb
    exact borderedMoment_embedded_eq hκ hw hwb
  exact (contDiffAt_gaussianContinuationMomentBCF hκ hz hA).congr_of_eventuallyEq he

theorem contDiffOn_borderedMoment (n : ℕ) :
    ContDiffOn ℝ ∞ (fun z => (borderedBGKMap n z).1) (ConservativeContinuationDomain n) := by
  apply contDiffOn_infty_of_isometric_comp conservativeC0Embedding (isOpen_conservativeContinuationDomain n)
  exact fun z hz => (contDiffAt_borderedMoment_embedded hz).contDiffWithinAt

def continuationPhase (n : ℕ) (z : ℝ × ConservativeDeviation) : ℝ :=
  1 / (conservativeStatePathBCF n z 0).1 - sonicVolume (gasDimension n) (upstreamSpeed n z.1)

theorem borderedBGKMap_phase_eq {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) : (borderedBGKMap n z).2 = continuationPhase n z := by
  rw [borderedBGKMap, dif_pos hz]
  have he := congrArg Prod.fst (continuationSourcePath_conservativeState hz 0)
  change (continuationSourcePath hz).rho 0 = (conservativeStatePathBCF n z 0).1 at he
  simp only [continuationPhase, he]

theorem contDiffAt_continuationPhase {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) : ContDiffAt ℝ ∞ (continuationPhase n) z := by
  have hpath := contDiffAt_conservativeStatePathBCF n hz.1
  have hm := (upstream_supersonic n hz.1).1
  have hd := gasDimension_ge_one n
  have hn : (gasDimension n + 1) * upstreamSpeed n z.1 ^ 2 ≠ 0 := by positivity
  have he : ContDiffAt ℝ ∞ (fun w => (conservativeStatePathBCF n w 0).1) z :=
    ((BoundedContinuousFunction.evalCLM ℝ (0 : ℝ) : ConservativePath →L[ℝ] ConservativeState).contDiff.contDiffAt.comp z hpath).fst
  unfold continuationPhase sonicVolume downstreamVolume upstreamSpeed
  have hρ := (hz.2 0).1.ne'
  fun_prop (disch := first | exact hn | exact hρ)

theorem contDiffOn_borderedBGKMap (n : ℕ) :
    ContDiffOn ℝ ∞ (borderedBGKMap n) (ConservativeContinuationDomain n) := by
  have hp : ContDiffOn ℝ ∞ (fun z => (borderedBGKMap n z).2) (ConservativeContinuationDomain n) := by
    intro z hz
    have he : (fun w => (borderedBGKMap n w).2) =ᶠ[𝓝 z] continuationPhase n := by
      filter_upwards [(isOpen_conservativeContinuationDomain n).mem_nhds hz] with w hw
      exact borderedBGKMap_phase_eq hw
    exact ((contDiffAt_continuationPhase hz).congr_of_eventuallyEq he).contDiffWithinAt
  exact (contDiffOn_borderedMoment n).prodMk hp

theorem contDiffAt_borderedBGKMap {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) : ContDiffAt ℝ ∞ (borderedBGKMap n) z :=
  (contDiffOn_borderedBGKMap n).contDiffAt ((isOpen_conservativeContinuationDomain n).mem_nhds hz)

/-- The actual derivative on continuous C₀ deviations, with the original phase row. -/
def borderedBGKDerivative (n : ℕ) (z : ℝ × ConservativeDeviation) :
    ConservativeDeviation →L[ℝ] (ConservativeDeviation × ℝ) :=
  fderiv ℝ (fun w : ConservativeDeviation => borderedBGKMap n (z.1, w)) z.2

theorem hasFDerivAt_borderedBGK_fiber {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) :
    HasFDerivAt (fun w : ConservativeDeviation => borderedBGKMap n (z.1, w))
      (borderedBGKDerivative n z) z.2 := by
  have hc := ContDiffAt.comp (g := borderedBGKMap n)
    (f := fun w : ConservativeDeviation => (z.1, w)) z.2
    (contDiffAt_borderedBGKMap (n := n) (z := z) hz)
    (contDiffAt_const.prodMk contDiffAt_id)
  exact (hc.differentiableAt (by simp)).hasFDerivAt

def conservativeFiberInjection : ConservativeDeviation →L[ℝ] (ℝ × ConservativeDeviation) :=
  (0 : ConservativeDeviation →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ConservativeDeviation)

theorem borderedBGKDerivative_eq_total {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) :
    borderedBGKDerivative n z = (fderiv ℝ (borderedBGKMap n) z).comp conservativeFiberInjection := by
  have hg := (contDiffAt_borderedBGKMap (n := n) (z := z) hz).differentiableAt (by simp)
  have hp : HasFDerivAt (fun w : ConservativeDeviation => (z.1, w)) conservativeFiberInjection z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  have hc := HasFDerivAt.comp (g := borderedBGKMap n)
    (f := fun w : ConservativeDeviation => (z.1, w)) z.2 hg.hasFDerivAt hp
  exact (hasFDerivAt_borderedBGK_fiber (n := n) (z := z) hz).unique hc

theorem contDiffOn_borderedBGKDerivative (n : ℕ) :
    ContDiffOn ℝ ∞ (borderedBGKDerivative n) (ConservativeContinuationDomain n) := by
  intro z hz
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (borderedBGKMap n)) z :=
    (contDiffAt_borderedBGKMap (n := n) (z := z) hz).fderiv_right (by simp)
  have he : borderedBGKDerivative n =ᶠ[𝓝 z]
      (fun w => (fderiv ℝ (borderedBGKMap n) w).comp conservativeFiberInjection) := by
    filter_upwards [(isOpen_conservativeContinuationDomain n).mem_nhds hz] with w hw
    exact borderedBGKDerivative_eq_total hw
  exact ((hd.clm_comp contDiffAt_const).congr_of_eventuallyEq he).contDiffWithinAt

theorem continuousOn_borderedBGKDerivative (n : ℕ) :
    ContinuousOn (borderedBGKDerivative n) (ConservativeContinuationDomain n) :=
  (contDiffOn_borderedBGKDerivative n).continuousOn

end BGK

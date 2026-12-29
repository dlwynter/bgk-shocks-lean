module

public import BGK.ConservativeMomentDifferential
public import BGK.BorderedSmooth

/-! # Transport representation of the actual bordered C₀ derivative -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter
open scoped Topology ContDiff ZeroAtInfty BoundedContinuousFunction

def conservativeTransportDerivativeBCF {n : ℕ} (κ : ℝ) (hκ : 0 < κ) (U : FluxPath) :
    ConservativePath →L[ℝ] ConservativePath :=
  assembleConservativePathL.comp ((gaussianLongitudinalTransportL (n := n) κ hκ).comp
    ((fderiv ℝ (conservativePathSource (n := n) κ hκ) U).comp splitConservativePathL))

theorem contDiffAt_fullConservativePathMomentOperator {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) {U : FluxPath} (hU : U.1 ∈ PositiveScalarPaths)
    (hA : conservativeFluxPath (gasDimension n) U ∈ FluxPathGaussianDomain n κ) :
    ContDiffAt ℝ ∞ (fullConservativePathMomentOperator κ hκ J) U :=
  (contDiffAt_fullFluxPathMomentOperator hκ J hA).comp U
    (contDiffAt_conservativeFluxPath (gasDimension n) hU)

theorem borderedBGKDerivative_moment_embedded {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {z : ℝ × ConservativeDeviation} (hz : z ∈ ConservativeContinuationDomain n)
    (hA : conservativeChartPath n z ∈ FluxPathGaussianDomain n κ)
    (w : ConservativeDeviation) :
    conservativeC0Embedding ((borderedBGKDerivative n z w).1) =
      assembleConservativePathL (longitudinalMomentPathL n
        (fderiv ℝ (fullConservativePathMomentOperator κ hκ (fun _ => 0))
          (splitConservativePathL (conservativeStatePathBCF n z))
          (splitConservativePathL w.toBCF))) := by
  let U := splitConservativePathL (conservativeStatePathBCF n z)
  have hU := conservativeStatePath_density_floor hz
  have hG : conservativeFluxPath (gasDimension n) U ∈ FluxPathGaussianDomain n κ := hA
  have hstate : HasFDerivAt (fun v : ConservativeDeviation =>
      splitConservativePathL (conservativeReferenceBCF n z.1 + conservativeC0Embedding v))
      (splitConservativePathL.comp conservativeC0Embedding.toContinuousLinearMap) z.2 :=
    splitConservativePathL.hasFDerivAt.comp z.2
      (conservativeC0Embedding.toContinuousLinearMap.hasFDerivAt.const_add _)
  have hm := ((contDiffAt_fullConservativePathMomentOperator hκ (fun _ => 0) hU hG).differentiableAt
    (by simp)).hasFDerivAt.comp z.2 hstate
  have hright := (assembleConservativePathL.hasFDerivAt.comp z.2
    ((longitudinalMomentPathL n).hasFDerivAt.comp z.2 hm)).sub_const
      (weightedConstantPathL 1 (upstreamConservativeFlux n z.1))
  have hleft := conservativeC0Embedding.toContinuousLinearMap.hasFDerivAt.comp z.2
    (hasFDerivAt_borderedBGK_fiber hz).fst
  have he : (fun v : ConservativeDeviation => conservativeC0Embedding (borderedBGKMap n (z.1, v)).1) =ᶠ[𝓝 z.2]
      (fun v => gaussianContinuationMomentBCF n κ hκ (z.1, v)) := by
    have hb := (contDiffAt_conservativeChartPath_fiber hz).continuousAt.eventually
      ((isOpen_fluxPathGaussianDomain n κ).mem_nhds hA)
    have hd : ∀ᶠ v : ConservativeDeviation in 𝓝 z.2, (z.1, v) ∈ ConservativeContinuationDomain n :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually
        ((isOpen_conservativeContinuationDomain n).mem_nhds hz)
    filter_upwards [hd, hb] with v hv hvb
    exact borderedMoment_embedded_eq hκ hv hvb
  have hright' : HasFDerivAt (fun v : ConservativeDeviation => gaussianContinuationMomentBCF n κ hκ (z.1, v))
      (assembleConservativePathL.comp ((longitudinalMomentPathL n).comp
        ((fderiv ℝ (fullConservativePathMomentOperator κ hκ (fun _ => 0)) U).comp
          (splitConservativePathL.comp conservativeC0Embedding.toContinuousLinearMap)))) z.2 := hright
  exact congrArg (fun L : ConservativeDeviation →L[ℝ] ConservativePath => L w)
    (hleft.unique (hright'.congr_of_eventuallyEq he))

/-- The actual bordered moment row, embedded in BCF, is `K_U - Id` on
every original continuous C₀ direction. This is an operator identity. -/
theorem borderedBGKDerivative_moment_transport_sub_id {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {z : ℝ × ConservativeDeviation} (hz : z ∈ ConservativeContinuationDomain n)
    (hA : conservativeChartPath n z ∈ FluxPathGaussianDomain n κ) :
    conservativeC0Embedding.toContinuousLinearMap.comp
      ((ContinuousLinearMap.fst ℝ ConservativeDeviation ℝ).comp (borderedBGKDerivative n z)) =
        (conservativeTransportDerivativeBCF (n := n) κ hκ
          (splitConservativePathL (conservativeStatePathBCF n z))).comp
            conservativeC0Embedding.toContinuousLinearMap - conservativeC0Embedding.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro w
  change conservativeC0Embedding ((borderedBGKDerivative n z w).1) = _
  rw [borderedBGKDerivative_moment_embedded hκ hz hA w]
  have he := congrArg (fun L : FluxPath →L[ℝ] FluxPath => L (splitConservativePathL w.toBCF))
    (conservativeMomentDerivative_transport_sub_id hκ (fun _ => 0)
      (conservativeStatePath_density_floor hz) hA)
  change assembleConservativePathL ((longitudinalMomentPathL n).comp _ _ ) = _
  rw [he, ContinuousLinearMap.sub_apply, map_sub]
  rfl

theorem isCompactOperator_pair {E F G : Type*} [Zero E] [TopologicalSpace E]
    [TopologicalSpace F] [TopologicalSpace G] {f : E → F} {g : E → G}
    (hf : IsCompactOperator f) (hg : IsCompactOperator g) :
    IsCompactOperator (fun x => (f x, g x)) := by
  obtain ⟨K, hK, hfK⟩ := hf
  obtain ⟨L, hL, hgL⟩ := hg
  exact ⟨K ×ˢ L, hK.prod hL, Filter.inter_mem hfK hgL⟩

def scalarMultiplyFluxPathL (χ : ScalarPath) : FluxPath →L[ℝ] FluxPath :=
  ((ContinuousLinearMap.mul ℝ ScalarPath χ).comp (ContinuousLinearMap.fst ℝ ScalarPath (ScalarPath × ScalarPath))).prod
    ((((ContinuousLinearMap.mul ℝ ScalarPath χ).comp (ContinuousLinearMap.fst ℝ ScalarPath ScalarPath)).comp
        (ContinuousLinearMap.snd ℝ ScalarPath (ScalarPath × ScalarPath))).prod
      (((ContinuousLinearMap.mul ℝ ScalarPath χ).comp (ContinuousLinearMap.snd ℝ ScalarPath ScalarPath)).comp
        (ContinuousLinearMap.snd ℝ ScalarPath (ScalarPath × ScalarPath))))

def scalarMultiplyConservativePathL (χ : ScalarPath) : ConservativePath →L[ℝ] ConservativePath :=
  assembleConservativePathL.comp ((scalarMultiplyFluxPathL χ).comp splitConservativePathL)

@[simp] theorem scalarMultiplyConservativePathL_apply (χ : ScalarPath) (U : ConservativePath) (x : ℝ) :
    scalarMultiplyConservativePathL χ U x = χ x • U x := rfl

theorem isCompactOperator_localized_gaussianLongitudinalTransport {n : ℕ} {κ : ℝ}
    (hκ : 0 < κ) (χ : ScalarPath) (hχ : HasCompactSupport χ) :
    IsCompactOperator ((scalarMultiplyFluxPathL χ).comp (gaussianLongitudinalTransportL (n := n) κ hκ)) :=
  isCompactOperator_pair (isCompactOperator_localized_gaussianBGK_transport hκ .mass χ hχ)
    (isCompactOperator_pair (isCompactOperator_localized_gaussianBGK_transport hκ (.momentum 0) χ hχ)
      (isCompactOperator_localized_gaussianBGK_transport hκ .energy χ hχ))

/-- Local compactness for the actual state-dependent conservative BGK
transport derivative, on the full bounded continuous input space. -/
theorem isCompactOperator_localized_conservativeTransportDerivative {n : ℕ} {κ : ℝ}
    (hκ : 0 < κ) (U : FluxPath) (χ : ScalarPath) (hχ : HasCompactSupport χ) :
    IsCompactOperator ((scalarMultiplyConservativePathL χ).comp
      (conservativeTransportDerivativeBCF (n := n) κ hκ U)) := by
  have hc := ((isCompactOperator_localized_gaussianLongitudinalTransport (n := n) hκ χ hχ).comp_clm
    ((fderiv ℝ (conservativePathSource (n := n) κ hκ) U).comp splitConservativePathL)).clm_comp
      assembleConservativePathL
  exact hc

end BGK

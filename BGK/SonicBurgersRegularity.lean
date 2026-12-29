module

public import BGK.SonicBurgersRemainder
public import BGK.BurgersRegularity
public import BGK.ClosedEmbeddingCalculus

/-! # The actual BGK Burgers remainder has a bounded C₀ derivative

The scalar remainder is defined through a total C₀ extension. On its actual
open physical domain it agrees locally with the checked bounded-path map.
Closed isometric calculus transfers its derivative, including its norm bound.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set Metric
open scoped Topology BoundedContinuousFunction ZeroAtInfty

def scalarC0Embedding : DecayingFunction →ₗᵢ[ℝ] ScalarPath where
  toFun := ZeroAtInftyContinuousMap.toBCF
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  norm_map' := fun _ => rfl

/-- The same explicit amplitude threshold used for the constructed scalar
shock also makes its derivative an isomorphism. -/
theorem small_burgers_derivative_isomorphism {c A a : ℝ}
    (hc : 0 < c) (hA : 0 < A) (ha : 0 < a)
    (hsmall : a ≤ burgersAmplitudeThreshold c A)
    {F : PhaseC1 → DecayingFunction} {v : PhaseC1}
    (hv : ‖v‖ ≤ 2 * burgersInverseBound c * A * a)
    (hF : DifferentiableAt ℝ F v) (hDF : ‖fderiv ℝ F v‖ ≤ A * a) :
    ∃ e : PhaseC1 ≃L[ℝ] DecayingFunction,
      HasFDerivAt (burgersReducedMap c F) e.toContinuousLinearMap v := by
  have hK : 0 < burgersInverseBound c := burgersInverseBound_pos hc
  have hden : 0 < 2 * burgersInverseBound c * A * (4 * c * burgersInverseBound c + 1) := by positivity
  have hs : a * (2 * burgersInverseBound c * A * (4 * c * burgersInverseBound c + 1)) ≤ 1 :=
    (le_div_iff₀ hden).mp hsmall
  apply burgersReduced_derivative_isomorphism hc hF.hasFDerivAt hv hDF
  nlinarith

namespace BGKSlaveMapData
variable {n : ℕ} {κ m M R : ℝ} {hκ : 0 < κ} {hm : 0 < m}

theorem burgersRemainder_embedded_eventuallyEq (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : 0 < amplitude (gasDimension n) m) {c : ℝ} (hc : 0 < c)
    (hends : ∀ w : ScalarPath, ‖w‖ ≤ M → Tendsto w atBot (𝓝 1) → Tendsto w atTop (𝓝 (-1)) →
      NoncenterZeroEnds (D.normalized w))
    (hD : ∀ w : ScalarPath, ‖w‖ < M → ∀ u : ScalarPath, PathZeroEnds u →
      NoncenterZeroEnds (fderiv ℝ D.normalized w u))
    {v : PhaseC1} (hv : ‖(burgersPathJet c v).1‖ < M) :
    (fun u => scalarC0Embedding (D.burgersRemainder c u)) =ᶠ[𝓝 v] D.rawBurgersRemainder c := by
  have hmem : ∀ᶠ u in 𝓝 v, ‖(burgersPathJet c u).1‖ < M :=
    ((burgersPathJet_hasFDerivAt c v).continuousAt.fst.norm).eventually (gt_mem_nhds hv)
  filter_upwards [hmem] with u hu
  exact D.burgersRemainder_toBCF ha hc hends hD hu

/-- Differentiability in the original scalar C₀ norm, with no assumed
C₀-valued derivative. Its range follows from closedness of C₀. -/
theorem burgersRemainder_differentiableAt (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : 0 < amplitude (gasDimension n) m) {c : ℝ} (hc : 0 < c)
    (hends : ∀ w : ScalarPath, ‖w‖ ≤ M → Tendsto w atBot (𝓝 1) → Tendsto w atTop (𝓝 (-1)) →
      NoncenterZeroEnds (D.normalized w))
    (hD : ∀ w : ScalarPath, ‖w‖ < M → ∀ u : ScalarPath, PathZeroEnds u →
      NoncenterZeroEnds (fderiv ℝ D.normalized w u))
    {v : PhaseC1} (hv : ‖(burgersPathJet c v).1‖ < M) :
    DifferentiableAt ℝ (D.burgersRemainder c) v := by
  apply differentiableAt_of_isometric_comp scalarC0Embedding
  exact ((D.rawBurgersRemainder_hasFDerivAt c hv).congr_of_eventuallyEq
    (D.burgersRemainder_embedded_eventuallyEq ha hc hends hD hv)).differentiableAt

theorem burgersRemainder_fderiv_embedded (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : 0 < amplitude (gasDimension n) m) {c : ℝ} (hc : 0 < c)
    (hends : ∀ w : ScalarPath, ‖w‖ ≤ M → Tendsto w atBot (𝓝 1) → Tendsto w atTop (𝓝 (-1)) →
      NoncenterZeroEnds (D.normalized w))
    (hD : ∀ w : ScalarPath, ‖w‖ < M → ∀ u : ScalarPath, PathZeroEnds u →
      NoncenterZeroEnds (fderiv ℝ D.normalized w u))
    {v : PhaseC1} (hv : ‖(burgersPathJet c v).1‖ < M) :
    scalarC0Embedding.toContinuousLinearMap.comp (fderiv ℝ (D.burgersRemainder c) v) =
      (fderiv ℝ D.scalarRemainder (burgersPathJet c v)).comp phasePathL := by
  have h := (D.rawBurgersRemainder_hasFDerivAt c hv).congr_of_eventuallyEq
    (D.burgersRemainder_embedded_eventuallyEq ha hc hends hD hv)
  exact (isometric_comp_fderiv scalarC0Embedding h.differentiableAt).trans h.fderiv

/-- The proved full scalar remainder bound transfers without loss except
for the sum of the value and slope norms in PhaseC1. -/
theorem burgersRemainder_fderiv_norm_le (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : 0 < amplitude (gasDimension n) m) {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    (hends : ∀ w : ScalarPath, ‖w‖ ≤ M → Tendsto w atBot (𝓝 1) → Tendsto w atTop (𝓝 (-1)) →
      NoncenterZeroEnds (D.normalized w))
    (hD : ∀ w : ScalarPath, ‖w‖ < M → ∀ u : ScalarPath, PathZeroEnds u →
      NoncenterZeroEnds (fderiv ℝ D.normalized w u))
    {v : PhaseC1} (hv : ‖(burgersPathJet c v).1‖ < M)
    (hbound : ∀ u u' : ScalarPath, (∀ x, HasDerivAt u (u' x) x) → UniformContinuous u' →
      ‖fderiv ℝ D.scalarRemainder (burgersPathJet c v) (u, u')‖ ≤
        A * amplitude (gasDimension n) m * (‖u‖ + ‖u'‖)) :
    ‖fderiv ℝ (D.burgersRemainder c) v‖ ≤ (2 * A) * amplitude (gasDimension n) m := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have he := congrArg (fun L : PhaseC1 →L[ℝ] ScalarPath => L u)
    (D.burgersRemainder_fderiv_embedded ha hc hends hD hv)
  have hh := hbound (phasePathL u).1 (phasePathL u).2
    (phasePathL_hasDerivAt u) (phasePathL_zero_ends u).2.uniformContinuous
  calc
    _ = ‖scalarC0Embedding (fderiv ℝ (D.burgersRemainder c) v u)‖ := (scalarC0Embedding.norm_map _).symm
    _ = ‖fderiv ℝ D.scalarRemainder (burgersPathJet c v) (phasePathL u)‖ := congrArg norm he
    _ ≤ A * amplitude (gasDimension n) m * (‖u‖ + ‖u‖) :=
      hh.trans (mul_le_mul_of_nonneg_left (add_le_add u.norm_value_le u.norm_slope_le)
        (mul_nonneg hA ha.le))
    _ = (2 * A) * amplitude (gasDimension n) m * ‖u‖ := by ring

end BGKSlaveMapData
end BGK

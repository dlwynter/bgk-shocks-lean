module

public import BGK.BurgersPathLift

/-! # The actual scalar remainder in the complete Burgers correction space -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set Metric
open scoped Topology BoundedContinuousFunction ZeroAtInfty

attribute [local irreducible] sonicSlowCenterSolverL sonicCenterSolverL fluxSonicPhysicalInverseL

/-- A total C0 extension. On every path proved to vanish at both ends this
is exactly that path. The zero branch is used only outside the certified domain. -/
def pathToC0 (f : ScalarPath) : DecayingFunction := by
  classical
  exact if hf : PathZeroEnds f then ⟨f.toContinuousMap, pathZeroEnds_iff_cocompact.mp hf⟩ else 0

theorem pathToC0_toBCF {f : ScalarPath} (hf : PathZeroEnds f) : (pathToC0 f).toBCF = f := by
  rw [pathToC0, dif_pos hf]
  rfl

namespace BGKSlaveMapData
variable {n : ℕ} {κ m M R : ℝ} {hκ : 0 < κ} {hm : 0 < m}

def rawBurgersRemainder (D : BGKSlaveMapData n κ hκ m hm M R) (c : ℝ) (v : PhaseC1) : ScalarPath :=
  D.scalarRemainder (burgersPathJet c v)

def burgersRemainder (D : BGKSlaveMapData n κ hκ m hm M R) (c : ℝ) (v : PhaseC1) : DecayingFunction :=
  pathToC0 (D.rawBurgersRemainder c v)

theorem burgersRemainder_toBCF (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : 0 < amplitude (gasDimension n) m) {c : ℝ} (hc : 0 < c)
    (hends : ∀ w : ScalarPath, ‖w‖ ≤ M → Tendsto w atBot (𝓝 1) → Tendsto w atTop (𝓝 (-1)) →
      NoncenterZeroEnds (D.normalized w))
    (hD : ∀ w : ScalarPath, ‖w‖ < M → ∀ v : ScalarPath, PathZeroEnds v →
      NoncenterZeroEnds (fderiv ℝ D.normalized w v))
    {v : PhaseC1} (hv : ‖(burgersPathJet c v).1‖ < M) :
    (D.burgersRemainder c v).toBCF = D.rawBurgersRemainder c v :=
  pathToC0_toBCF (D.scalarRemainder_zero_ends ha hends hD hv _
    (burgersPathJet_slope_zero_ends hc v) (burgersPathJet_limits hc v).1 (burgersPathJet_limits hc v).2)

theorem rawBurgersRemainder_hasFDerivAt (D : BGKSlaveMapData n κ hκ m hm M R)
    (c : ℝ) {v : PhaseC1} (hv : ‖(burgersPathJet c v).1‖ < M) :
    HasFDerivAt (D.rawBurgersRemainder c)
      ((fderiv ℝ D.scalarRemainder (burgersPathJet c v)).comp phasePathL) v :=
  (D.scalarRemainder_differentiableAt hv).hasFDerivAt.comp v (burgersPathJet_hasFDerivAt c v)

/-- The pinned mathlib mean-value theorem converts the proved total C1
derivative bound into the precise Lipschitz estimate for the contraction. -/
theorem burgersRemainder_bounds (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : 0 < amplitude (gasDimension n) m) {c A r : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    (hvalue : 1 + r < M) (hslope : 2 * |c| + r ≤ M)
    (hends : ∀ w : ScalarPath, ‖w‖ ≤ M → Tendsto w atBot (𝓝 1) → Tendsto w atTop (𝓝 (-1)) →
      NoncenterZeroEnds (D.normalized w))
    (hD : ∀ w : ScalarPath, ‖w‖ < M → ∀ v : ScalarPath, PathZeroEnds v →
      NoncenterZeroEnds (fderiv ℝ D.normalized w v))
    (hR : ∀ w w' : ScalarPath, ‖w‖ < M → ‖w'‖ ≤ M →
      (∀ x, HasDerivAt w (w' x) x) → UniformContinuous w' →
      ‖D.scalarRemainder (w, w')‖ ≤ A * amplitude (gasDimension n) m ∧
      ∀ v v' : ScalarPath, (∀ x, HasDerivAt v (v' x) x) → UniformContinuous v' →
        ‖fderiv ℝ D.scalarRemainder (w, w') (v, v')‖ ≤
          A * amplitude (gasDimension n) m * (‖v‖ + ‖v'‖)) :
    (∀ v : PhaseC1, ‖v‖ ≤ r → ‖D.burgersRemainder c v‖ ≤ A * amplitude (gasDimension n) m) ∧
    (∀ v u : PhaseC1, ‖v‖ ≤ r → ‖u‖ ≤ r →
      ‖D.burgersRemainder c v - D.burgersRemainder c u‖ ≤
        (2 * A) * amplitude (gasDimension n) m * ‖v - u‖) := by
  let a := amplitude (gasDimension n) m
  have hmem (v : PhaseC1) (hv : ‖v‖ ≤ r) : ‖(burgersPathJet c v).1‖ < M ∧ ‖(burgersPathJet c v).2‖ ≤ M :=
    ⟨(burgersPathJet_norms c v).1.trans_lt ((add_le_add le_rfl hv).trans_lt hvalue),
      (burgersPathJet_norms c v).2.trans ((add_le_add le_rfl hv).trans hslope)⟩
  have he (v : PhaseC1) (hv : ‖v‖ ≤ r) := D.burgersRemainder_toBCF ha hc hends hD (hmem v hv).1
  have hraw (v : PhaseC1) (hv : ‖v‖ ≤ r) := hR _ _ (hmem v hv).1 (hmem v hv).2
    (burgersPathJet_hasDerivAt c v) (burgersPathJet_slope_zero_ends hc v).uniformContinuous
  have hdiff (v : PhaseC1) (hv : ‖v‖ ≤ r) := D.rawBurgersRemainder_hasFDerivAt c (hmem v hv).1
  have hbound (v : PhaseC1) (hv : ‖v‖ ≤ r) : ‖fderiv ℝ (D.rawBurgersRemainder c) v‖ ≤ (2 * A) * a := by
    rw [(hdiff v hv).fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    have hh := (hraw v hv).2 (phasePathL u).1 (phasePathL u).2
      (phasePathL_hasDerivAt u) (phasePathL_zero_ends u).2.uniformContinuous
    calc
      _ ≤ A * a * (‖(phasePathL u).1‖ + ‖(phasePathL u).2‖) := hh
      _ ≤ A * a * (‖u‖ + ‖u‖) := mul_le_mul_of_nonneg_left
        (add_le_add u.norm_value_le u.norm_slope_le) (mul_nonneg hA ha.le)
      _ = (2 * A) * a * ‖u‖ := by ring
  constructor
  · intro v hv
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, he v hv]
    exact (hraw v hv).1
  · intro v u hv hu
    have hv' : v ∈ closedBall (0 : PhaseC1) r := by simpa only [mem_closedBall, dist_zero_right] using hv
    have hu' : u ∈ closedBall (0 : PhaseC1) r := by simpa only [mem_closedBall, dist_zero_right] using hu
    have hh := (convex_closedBall (0 : PhaseC1) r).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (hdiff x (by simpa only [mem_closedBall, dist_zero_right] using hx)).differentiableAt)
      (fun x hx => hbound x (by simpa only [mem_closedBall, dist_zero_right] using hx)) hu' hv'
    change ‖(D.burgersRemainder c v).toBCF - (D.burgersRemainder c u).toBCF‖ ≤ _
    rw [he v hv, he u hu]
    exact hh

end BGKSlaveMapData
end BGK

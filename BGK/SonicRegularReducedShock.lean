module

public import BGK.SonicBurgersRegularity
public import BGK.SonicFluxShockExistence

/-! # An actual weak BGK shock with an invertible reduced scalar derivative

This strengthens the existing constructive weak-shock result. It does not
assert that the full bordered C₀ derivative has yet been inverted.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set Metric
open scoped Topology BoundedContinuousFunction ZeroAtInfty
attribute [local irreducible] sonicSlowCenterSolverL sonicCenterSolverL fluxSonicPhysicalInverseL
namespace BGKSlaveMapData
variable {n : ℕ} {κ m M R : ℝ} {hκ : 0 < κ} {hm : 0 < m}

theorem exists_regularReduced_fluxShockData_of_scalar_bounds (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : 0 < amplitude (gasDimension n) m) {A : ℝ} (hA : 0 < A)
    (hsmall : amplitude (gasDimension n) m ≤ burgersAmplitudeThreshold (weakBurgersSpeed (gasDimension n) m) (2 * A))
    (hvalue : 1 + 2 * burgersInverseBound (weakBurgersSpeed (gasDimension n) m) * (2 * A) * amplitude (gasDimension n) m < M)
    (hslope : 2 * |weakBurgersSpeed (gasDimension n) m| +
      2 * burgersInverseBound (weakBurgersSpeed (gasDimension n) m) * (2 * A) * amplitude (gasDimension n) m ≤ M)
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
    ∃ v : PhaseC1,
      ‖v‖ ≤ 2 * burgersInverseBound (weakBurgersSpeed (gasDimension n) m) * (2 * A) * amplitude (gasDimension n) m ∧
      ∃ q : FluxShockData n κ hκ m,
        q.path = D.reconstructedFluxPath (burgersPathJet (weakBurgersSpeed (gasDimension n) m) v).1 ∧
        ∃ e : PhaseC1 ≃L[ℝ] DecayingFunction,
          HasFDerivAt (burgersReducedMap (weakBurgersSpeed (gasDimension n) m)
            (D.burgersRemainder (weakBurgersSpeed (gasDimension n) m))) e.toContinuousLinearMap v := by
  let c := weakBurgersSpeed (gasDimension n) m
  let a := amplitude (gasDimension n) m
  have hc : 0 < c := weakBurgersSpeed_pos (gasDimension_ge_one n) hm
  obtain ⟨hsize, hlip⟩ := D.burgersRemainder_bounds ha hc hA.le hvalue hslope hends hD hR
  obtain ⟨v, hv, _, hleft, hright, hsolve⟩ := exists_small_burgers_shock hc (by positivity : 0 < 2 * A) ha
    hsmall (D.burgersRemainder c) (fun v hv => (hsize v hv).trans (by nlinarith)) hlip
  have hw : ‖(burgersPathJet c v).1‖ < M := (burgersPathJet_norms c v).1.trans_lt
    ((add_le_add le_rfl hv).trans_lt hvalue)
  have hE := D.burgersRemainder_toBCF ha hc hends hD hw
  have heq : fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)
      (D.reconstructedFluxPath (burgersPathJet c v).1) = 0 := by
    apply (D.full_equation_iff_scalarRemainder ha.ne' hw (burgersPathJet c v).2
      (burgersPathJet_hasDerivAt c v) (burgersPathJet_slope_zero_ends hc v).uniformContinuous).mpr
    intro z
    have hd := (burgersPathJet_hasDerivAt c v z).unique (hsolve z)
    have hEz := congrArg (fun q : ScalarPath => q z) hE
    change D.burgersRemainder c v z = D.scalarRemainder (burgersPathJet c v) z at hEz
    change (burgersPathJet c v).2 z = -c * (1 - (burgersPathJet c v).1 z ^ 2) - D.burgersRemainder c v z at hd
    change (burgersPathJet c v).2 z + c * (1 - (burgersPathJet c v).1 z ^ 2) + D.scalarRemainder (burgersPathJet c v) z = 0
    linarith
  have hlr := D.reconstructedFluxPath_limits ha hends hw.le (burgersPathJet_limits hc v).1 (burgersPathJet_limits hc v).2
  have hw' : ‖(burgersPathJet c v).2‖ ≤ M := (burgersPathJet_norms c v).2.trans
    ((add_le_add le_rfl hv).trans hslope)
  have hbound := (hR _ _ hw hw' (burgersPathJet_hasDerivAt c v)
    (burgersPathJet_slope_zero_ends hc v).uniformContinuous).2
  have hdiff := D.burgersRemainder_differentiableAt ha hc hends hD hw
  have hnorm := D.burgersRemainder_fderiv_norm_le ha hc hA.le hends hD hw hbound
  obtain ⟨e, he⟩ := small_burgers_derivative_isomorphism hc (by positivity : 0 < 2 * A)
    ha hsmall hv hdiff hnorm
  exact ⟨v, hv, ⟨_, D.reconstructedFluxPath_physical hw.le, heq, hlr.1, hlr.2⟩, rfl, e, he⟩

end BGKSlaveMapData
/-- For every dimension, an actual weak BGK shock on a nontrivial sonic
interval has a checked isomorphism for its actual reduced C₀-valued scalar
map. All Gaussian, slave, endpoint, smallness and derivative inputs are proved.
The transfer to the full phase-bordered C₀ derivative remains a separate step. -/
theorem exists_uniform_BGK_regularReduced_shock (n : ℕ) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ, ∃ δ M R : ℝ, 0 < δ ∧
      ∀ m ∈ Ioc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ), ∃ hm : 0 < m,
        ∃ D : BGKSlaveMapData n κ hκ m hm M R, ∃ v : PhaseC1,
          ∃ q : FluxShockData n κ hκ m,
            q.path = D.reconstructedFluxPath (burgersPathJet (weakBurgersSpeed (gasDimension n) m) v).1 ∧
            ∃ e : PhaseC1 ≃L[ℝ] DecayingFunction,
              HasFDerivAt (burgersReducedMap (weakBurgersSpeed (gasDimension n) m)
                (D.burgersRemainder (weakBurgersSpeed (gasDimension n) m))) e.toContinuousLinearMap v := by
  let m₀ : SonicParameter := ⟨upstreamSpeed n 1, (upstreamSpeed_sonic n).1⟩
  let c := fun s : SonicParameter => weakBurgersSpeed (gasDimension n) s.val
  have hc (s : SonicParameter) : 0 < c s := weakBurgersSpeed_pos (gasDimension_ge_one n) s.property
  have hcc : Continuous c := (continuous_weakBurgersSpeed (gasDimension_ge_one n)).comp continuous_subtype_val
  let C := c m₀ + 1
  have hC : 0 < C := by dsimp only [C]; linarith [hc m₀]
  let M := 2 * C + 3
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨κ, hκ, δ₀, R, K₁, K₂, A, hδ₀, _, _, _, hA, hred⟩ := exists_uniform_BGK_scalarRemainder n hM
  have hK : Continuous (fun s : SonicParameter => burgersInverseBound (c s)) := by
    unfold burgersInverseBound
    exact (continuous_const.div hcc (fun s => (hc s).ne')).add continuous_const
  have hth : Continuous (fun s : SonicParameter => burgersAmplitudeThreshold (c s) (2 * A)) := by
    unfold burgersAmplitudeThreshold
    apply continuous_const.div
    · fun_prop
    · intro s
      have hk := burgersInverseBound_pos (hc s)
      have hc' := hc s
      positivity
  have ha₀ : amplitude (gasDimension n) m₀.val = 0 :=
    amplitude_at_sonic (gasDimension_ge_one n) m₀.property (upstreamSpeed_sonic n).2
  have hsmall : ∀ᶠ s : SonicParameter in 𝓝 m₀,
      amplitude (gasDimension n) s.val < burgersAmplitudeThreshold (c s) (2 * A) :=
    (continuous_sonicAmplitude n).continuousAt.eventually_lt hth.continuousAt
      (by rw [ha₀]; exact burgersAmplitudeThreshold_pos (hc m₀) (by positivity))
  have hrad : Tendsto (fun s : SonicParameter =>
      2 * burgersInverseBound (c s) * (2 * A) * amplitude (gasDimension n) s.val) (𝓝 m₀) (𝓝 0) := by
    have ht := (((hK.const_mul (2 : ℝ)).mul_const (2 * A)).mul (continuous_sonicAmplitude n)).continuousAt.tendsto (x := m₀)
    simpa only [Pi.mul_apply, Pi.mul_def, ha₀, mul_zero] using ht
  have hceil : ∀ᶠ s : SonicParameter in 𝓝 m₀, c s < C :=
    hcc.continuousAt.eventually (gt_mem_nhds (by dsimp [C]; linarith))
  obtain ⟨δ₁, hδ₁, hI⟩ := sonic_eventually_closed_interval m₀ _
    (hceil.and (hsmall.and (hrad.eventually (gt_mem_nhds zero_lt_one))))
  refine ⟨κ, hκ, min δ₀ δ₁, M, R, lt_min hδ₀ hδ₁, fun m hm => ?_⟩
  have hm₀ : m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ₀) :=
    ⟨hm.1.le, hm.2.trans (add_le_add le_rfl (min_le_left _ _))⟩
  have hm₁ : m ∈ Icc m₀.val (m₀.val + δ₁) :=
    ⟨hm.1.le, hm.2.trans (add_le_add le_rfl (min_le_right _ _))⟩
  obtain ⟨hm', D, _, _, hends, hDends, hR⟩ := hred m hm₀
  obtain ⟨hm'', hcm, hsmallm, hrm⟩ := hI m hm₁
  have ham := sonicAmplitude_pos_of_gt n hm.1
  have hcm' : weakBurgersSpeed (gasDimension n) m < C := hcm
  have hrm' : 2 * burgersInverseBound (weakBurgersSpeed (gasDimension n) m) * (2 * A) *
      amplitude (gasDimension n) m < 1 := hrm
  have hvalue : 1 + 2 * burgersInverseBound (weakBurgersSpeed (gasDimension n) m) * (2 * A) *
      amplitude (gasDimension n) m < M := by
    dsimp only [M]
    linarith
  have hslope : 2 * |weakBurgersSpeed (gasDimension n) m| +
      2 * burgersInverseBound (weakBurgersSpeed (gasDimension n) m) * (2 * A) *
      amplitude (gasDimension n) m ≤ M := by
    rw [abs_of_pos (weakBurgersSpeed_pos (gasDimension_ge_one n) hm')]
    dsimp only [M]
    linarith
  obtain ⟨v, _, q, hq, e, he⟩ := D.exists_regularReduced_fluxShockData_of_scalar_bounds
    ham hA hsmallm.le hvalue hslope hends hDends (hR ham)
  exact ⟨hm', D, v, q, hq, e, he⟩
end BGK

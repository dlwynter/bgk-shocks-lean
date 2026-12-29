module

public import BGK.SonicSlaveSpatial
public import BGK.PathZeroEnds
public import BGK.ConvolutionPathRegularity

/-! # Endpoint limits of the actual physical equation and its inverse -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

attribute [local irreducible] sonicSlaveSolverL fluxSonicPhysicalInverseL

def NoncenterZeroEnds (Z : NoncenterPath) : Prop := PathZeroEnds Z.1 ∧ PathZeroEnds Z.2

theorem isClosed_noncenterZeroEnds : IsClosed {Z : NoncenterPath | NoncenterZeroEnds Z} :=
  (isClosed_pathZeroEnds.preimage continuous_fst).inter
    (isClosed_pathZeroEnds.preimage continuous_snd)

@[simp] theorem noncenterZeroEnds_zero : NoncenterZeroEnds 0 := ⟨pathZeroEnds_zero, pathZeroEnds_zero⟩

theorem NoncenterZeroEnds.sub {U V : NoncenterPath} (hU : NoncenterZeroEnds U)
    (hV : NoncenterZeroEnds V) : NoncenterZeroEnds (U - V) := ⟨hU.1.sub hV.1, hU.2.sub hV.2⟩

theorem NoncenterZeroEnds.smul {U : NoncenterPath} (hU : NoncenterZeroEnds U) (c : ℝ) :
    NoncenterZeroEnds (c • U) := ⟨hU.1.smul c, hU.2.smul c⟩

/-- Strict uniform physical margins pass to a finite endpoint limit. -/
theorem fluxPath_limit_physical {A : FluxPath} (hA : A ∈ FluxPathDomain)
    {l : Filter ℝ} [l.NeBot] {b : FluxState}
    (hlim : Tendsto (fun x => fluxEvaluationL x A) l (𝓝 b)) :
    0 < b.1 ∧ b.2.1 ^ 2 * b.1 < b.2.2 := by
  obtain ⟨c, hc, hAc⟩ := hA.1
  obtain ⟨d, hd, hAd⟩ := hA.2
  have hy : 0 < b.1 := hc.trans_le (ge_of_tendsto' hlim.fst_nhds hAc)
  have hTlim := (hlim.snd_nhds.snd_nhds.mul hlim.fst_nhds).sub
    ((hlim.snd_nhds.fst_nhds.pow 2).mul (hlim.fst_nhds.pow 2))
  have hT : 0 < b.2.2 * b.1 - b.2.1 ^ 2 * b.1 ^ 2 :=
    hd.trans_le (ge_of_tendsto' hTlim hAd)
  refine ⟨hy, ?_⟩
  have hp : 0 < (b.2.2 - b.2.1 ^ 2 * b.1) * b.1 := by nlinarith
  exact sub_pos.mp ((mul_pos_iff_of_pos_right hy).mp hp)

theorem fluxNaturalPath_tendsto {n : ℕ} {A : FluxPath} (hA : A ∈ FluxPathDomain)
    {l : Filter ℝ} [l.NeBot] {b : FluxState}
    (hlim : Tendsto (fun x => fluxEvaluationL x A) l (𝓝 b)) :
    Tendsto (fluxNaturalPath n A) l (𝓝 (fluxNaturalState n b)) := by
  obtain ⟨hy, hp⟩ := fluxPath_limit_physical hA hlim
  have hh := (contDiffAt_fluxNaturalState n hy (fluxChartTemperature_pos hy hp)).continuousAt.tendsto.comp hlim
  simpa only [Function.comp_def, ← fluxNaturalPath_eq_state hA] using hh

theorem kineticFlux_fluxNaturalState {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (i : CollisionIndex n) :
    kineticFlux (collisionMomentIndex i) (naturalMaxwellian (fluxNaturalState n b)) =
      fluxChartCollisionFlux n b.1 b.2.1 b.2.2 i := by
  have he : naturalMaxwellian (fluxNaturalState n b) = fluxChartMaxwellian n b.1 b.2.1 b.2.2 := by
    funext ξ
    exact naturalMaxwellian_physicalToNatural (one_div_pos.mpr hy)
      (fluxChartTemperature_pos hy hp) _ ξ
  rw [he]
  exact kineticFlux_fluxChartMaxwellian hy hp i

theorem fullFluxPathMomentOperator_tendsto_atTop {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) {A : FluxPath} (hA : A ∈ FluxPathGaussianDomain n κ)
    {b : FluxState} (hlim : Tendsto (fun x => fluxEvaluationL x A) atTop (𝓝 b))
    (i : CollisionIndex n) :
    Tendsto (fullFluxPathMomentOperator κ hκ J A i) atTop
      (𝓝 (fluxChartCollisionFlux n b.1 b.2.1 b.2.2 i - J i)) := by
  have hh := (naturalMomentMap_tendsto_atTop hκ (collisionMomentIndex i)
    (naturalPathInterior_valid hA.2) (fluxNaturalPath_tendsto hA.1 hlim)).sub_const (J i)
  obtain ⟨hy, hp⟩ := fluxPath_limit_physical hA.1 hlim
  rw [kineticFlux_fluxNaturalState hy hp] at hh
  exact hh

theorem fullFluxPathMomentOperator_tendsto_atBot {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) {A : FluxPath} (hA : A ∈ FluxPathGaussianDomain n κ)
    {b : FluxState} (hlim : Tendsto (fun x => fluxEvaluationL x A) atBot (𝓝 b))
    (i : CollisionIndex n) :
    Tendsto (fullFluxPathMomentOperator κ hκ J A i) atBot
      (𝓝 (fluxChartCollisionFlux n b.1 b.2.1 b.2.2 i - J i)) := by
  have hh := (naturalMomentMap_tendsto_atBot hκ (collisionMomentIndex i)
    (naturalPathInterior_valid hA.2) (fluxNaturalPath_tendsto hA.1 hlim)).sub_const (J i)
  obtain ⟨hy, hp⟩ := fluxPath_limit_physical hA.1 hlim
  rw [kineticFlux_fluxNaturalState hy hp] at hh
  exact hh

/-- The actual full equation tends to zero at the two prescribed shock
ends, for center limits `+1,-1` and vanishing noncenter variables. -/
theorem fullFluxPathMomentOperator_shock_zero_ends {n : ℕ} {κ m : ℝ}
    (hκ : 0 < κ) (hm : 0 < m) (w : ScalarPath) (Z : NoncenterPath)
    (hA : sonicFluxPath n m + (amplitude (gasDimension n) m • w, Z) ∈ FluxPathGaussianDomain n κ)
    (hwleft : Tendsto w atBot (𝓝 1)) (hwright : Tendsto w atTop (𝓝 (-1)))
    (hZ : NoncenterZeroEnds Z) (i : CollisionIndex n) :
    PathZeroEnds (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)
      (sonicFluxPath n m + (amplitude (gasDimension n) m • w, Z)) i) := by
  let a := amplitude (gasDimension n) m
  have hl : Tendsto (fun x => fluxEvaluationL x (sonicFluxPath n m + (a • w, Z))) atBot
      (𝓝 (sonicVolume (gasDimension n) m + a, (m, momentumFlux m))) := by
    change Tendsto (fun x => (sonicVolume (gasDimension n) m + a * w x,
      (m + Z.1 x, momentumFlux m + Z.2 x))) _ _
    simpa only [mul_one, add_zero] using
      ((tendsto_const_nhds (x := sonicVolume (gasDimension n) m)).add (hwleft.const_mul a)).prodMk_nhds
        (((tendsto_const_nhds (x := m)).add hZ.1.1).prodMk_nhds
          ((tendsto_const_nhds (x := momentumFlux m)).add hZ.2.1))
  have hr : Tendsto (fun x => fluxEvaluationL x (sonicFluxPath n m + (a • w, Z))) atTop
      (𝓝 (sonicVolume (gasDimension n) m + -a, (m, momentumFlux m))) := by
    change Tendsto (fun x => (sonicVolume (gasDimension n) m + a * w x,
      (m + Z.1 x, momentumFlux m + Z.2 x))) _ _
    simpa only [mul_neg, mul_one, add_zero] using
      ((tendsto_const_nhds (x := sonicVolume (gasDimension n) m)).add (hwright.const_mul a)).prodMk_nhds
        (((tendsto_const_nhds (x := m)).add hZ.1.2).prodMk_nhds
          ((tendsto_const_nhds (x := momentumFlux m)).add hZ.2.2))
  constructor
  · have hh := fullFluxPathMomentOperator_tendsto_atBot hκ (shockCollisionFlux n m) hA hl i
    simpa only [fluxChartCollisionFlux_shock_center hm.ne', a, sub_self, mul_zero, zero_mul] using hh
  · have hh := fullFluxPathMomentOperator_tendsto_atTop hκ (shockCollisionFlux n m) hA hr i
    simpa only [fluxChartCollisionFlux_shock_center hm.ne', a, neg_sq, sub_self, mul_zero, zero_mul] using hh

theorem fluxSonicPhysicalInverseL_zero_limit {n : ℕ} {m : ℝ} (hm : 0 < m) (W : FluxPath)
    {l : Filter ℝ} [l.IsCountablyGenerated] (hshift : ∀ t : ℝ, Tendsto (fun x => x - t) l l)
    (hW : Tendsto (fun x => fluxEvaluationL x W) l (𝓝 0)) :
    Tendsto (fun x => fluxEvaluationL x (fluxSonicPhysicalInverseL (n := n) hm W)) l (𝓝 0) := by
  have hc : Tendsto (complexifyFluxPath W) l (𝓝 0) := by
    have hh := complexFluxStateL.continuous.continuousAt.tendsto.comp hW
    rw [map_zero] at hh
    convert hh using 1
    funext x
    rw [complexifyFluxPath_apply]
    rfl
  let K := fluxSonicInverseConvolution (n := n) hm
  have hk := tendsto_unitizedKernelPathL_zero K.constant K.integrable (complexifyFluxPath W) hshift hc
  have hh := fluxRealPartStateL.continuous.continuousAt.tendsto.comp hk
  rw [map_zero] at hh
  convert hh using 1
  funext x
  rw [fluxSonicPhysicalInverseL_apply]
  rfl

theorem sonicSlaveSolverL_zero_limit {n : ℕ} {m : ℝ} (hm : 0 < m) (V : CollisionMomentPaths n)
    {l : Filter ℝ} [l.IsCountablyGenerated] (hshift : ∀ t : ℝ, Tendsto (fun x => x - t) l l)
    (hV : ∀ i, Tendsto (V i) l (𝓝 0)) :
    Tendsto (fun x => noncenterEvaluationL x (sonicSlaveSolverL (n := n) hm V)) l (𝓝 0) := by
  have hl : Tendsto (fun x => fluxEvaluationL x (longitudinalMomentPathL n V)) l (𝓝 0) :=
    (hV none).prodMk_nhds ((hV (some (some 0))).prodMk_nhds (hV (some none)))
  have hi := (fluxSonicPhysicalInverseL_zero_limit (n := n) hm _ hshift hl).snd_nhds
  rw [sonicSlaveSolverL]
  exact hi

theorem sonicSlaveSolverL_zero_ends {n : ℕ} {m : ℝ} (hm : 0 < m) (V : CollisionMomentPaths n)
    (hV : ∀ i, PathZeroEnds (V i)) : NoncenterZeroEnds (sonicSlaveSolverL (n := n) hm V) := by
  have hl := sonicSlaveSolverL_zero_limit hm V (l := atBot)
    (fun t => by simpa only [sub_eq_add_neg, id_eq] using tendsto_atBot_add_const_right atBot (-t) tendsto_id)
    (fun i => (hV i).1)
  have hr := sonicSlaveSolverL_zero_limit hm V (l := atTop)
    (fun t => by simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-t) tendsto_id)
    (fun i => (hV i).2)
  exact ⟨⟨hl.fst_nhds, hr.fst_nhds⟩, ⟨hl.snd_nhds, hr.snd_nhds⟩⟩

end BGK

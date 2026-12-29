module

public import BGK.SonicLinearSlave

/-! # From scalar regularity to a trivial full phase-fixed continuous kernel -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology BoundedContinuousFunction ZeroAtInfty
attribute [local irreducible] sonicSlaveSolverL fluxSonicPhysicalInverseL sonicFullSolverL

theorem norm_sonicSlaveSolverL_le_signed {n : ℕ} {m : ℝ} (hm : 0 < m) :
    ‖sonicSlaveSolverL (n := n) hm‖ ≤ ‖sonicSignedSolverL (n := n) hm‖ := by
  apply (sonicSlaveSolverL (n := n) hm).opNorm_le_bound
    (ContinuousLinearMap.opNorm_nonneg (sonicSignedSolverL (n := n) hm))
  intro V
  calc
    _ ≤ ‖sonicSignedSolverL hm V‖ := by
      simp only [sonicSignedSolverL_apply, Prod.norm_def, norm_neg]
      exact le_max_right _ _
    _ ≤ _ := (sonicSignedSolverL hm).le_opNorm V

namespace BGKSlaveMapData
variable {n : ℕ} {κ m M R : ℝ} {hκ : 0 < κ} {hm : 0 < m}

theorem reconstructedDeviation_hasDerivAt_orbit (D : BGKSlaveMapData n κ hκ m hm M R)
    {w : ScalarPath} (hw : ‖w‖ < M) (w' : ScalarPath)
    (hd : ∀ x, HasDerivAt w (w' x) x) (hu : UniformContinuous w') :
    HasDerivAt (fun s => fluxTranslateL s
      (amplitude (gasDimension n) m • pathScaleL ℝ (amplitude (gasDimension n) m) w,
        D.toFun (pathScaleL ℝ (amplitude (gasDimension n) m) w)))
      (amplitude (gasDimension n) m ^ 2 • pathScaleL ℝ (amplitude (gasDimension n) m) w',
        fderiv ℝ D.toFun (pathScaleL ℝ (amplitude (gasDimension n) m) w)
          (amplitude (gasDimension n) m • pathScaleL ℝ (amplitude (gasDimension n) m) w')) 0 := by
  let a := amplitude (gasDimension n) m
  let z := pathScaleL ℝ a w
  let z' := a • pathScaleL ℝ a w'
  have hz : ‖z‖ < M := (norm_pathScaleL_le ℝ a w).trans_lt hw
  have ho : HasDerivAt (fun s => pathTranslateL ℝ s z) z' 0 :=
    hasDerivAt_pathTranslateL_zero ℝ z z' (hasDerivAt_pathScaleL ℝ hd)
      (uniformContinuous_smul_pathScaleL ℝ hu)
  have hσ : HasFDerivAt D.toFun (fderiv ℝ D.toFun z) (pathTranslateL ℝ 0 z) := by
    simpa only [pathTranslateL_zero] using ((D.smooth z hz).differentiableAt (by simp)).hasFDerivAt
  have hZ : HasDerivAt (fun s => noncenterTranslateL s (D.toFun z)) (fderiv ℝ D.toFun z z') 0 := by
    simpa only [Function.comp_def, D.toFun_translate hz.le] using hσ.comp_hasDerivAt 0 ho
  have hcenter : HasDerivAt (fun s => pathTranslateL ℝ s (a • z)) (a ^ 2 • pathScaleL ℝ a w') 0 := by
    convert ho.const_smul a using 1
    · funext s
      exact (pathTranslateL ℝ s).map_smul a z
    · change a ^ 2 • pathScaleL ℝ a w' = a • (a • pathScaleL ℝ a w')
      rw [smul_smul, pow_two]
  exact hcenter.prodMk hZ

/-- A regular scalar correction gives a trivial phase-fixed kernel of the
actual BGK derivative on all continuous decaying flux directions. C¹
regularity of the direction is proved internally from the signed equation. -/
theorem phase_kernel_eq_zero (D : BGKSlaveMapData n κ hκ m hm M R)
    (ha : 0 < amplitude (gasDimension n) m)
    (hends : ∀ w : ScalarPath, ‖w‖ ≤ M → Tendsto w atBot (𝓝 1) → Tendsto w atTop (𝓝 (-1)) →
      NoncenterZeroEnds (D.normalized w))
    (hD : ∀ w : ScalarPath, ‖w‖ < M → ∀ u : ScalarPath, PathZeroEnds u →
      NoncenterZeroEnds (fderiv ℝ D.normalized w u))
    {v : PhaseC1} (hv : ‖(burgersPathJet (weakBurgersSpeed (gasDimension n) m) v).1‖ < M)
    (hsmall : ‖sonicSignedSolverL (n := n) hm‖ *
      ‖fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m))
        (amplitude (gasDimension n) m • pathScaleL ℝ (amplitude (gasDimension n) m)
            (burgersPathJet (weakBurgersSpeed (gasDimension n) m) v).1,
          D.toFun (pathScaleL ℝ (amplitude (gasDimension n) m)
            (burgersPathJet (weakBurgersSpeed (gasDimension n) m) v).1))‖ < 1)
    (e : PhaseC1 ≃L[ℝ] DecayingFunction)
    (he : HasFDerivAt (burgersReducedMap (weakBurgersSpeed (gasDimension n) m)
      (D.burgersRemainder (weakBurgersSpeed (gasDimension n) m))) e.toContinuousLinearMap v)
    (V : FluxPath) (hV : FluxZeroEnds V) (hphase : V.1 0 = 0)
    (hz : longitudinalMomentPathL n
      (fderiv ℝ (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m))
        (D.reconstructedFluxPath (burgersPathJet (weakBurgersSpeed (gasDimension n) m) v).1) V) = 0) : V = 0 := by
  let a := amplitude (gasDimension n) m
  let c := weakBurgersSpeed (gasDimension n) m
  let w := (burgersPathJet c v).1
  let W : FluxPath := (a • pathScaleL ℝ a w, D.toFun (pathScaleL ℝ a w))
  have hc : 0 < c := weakBurgersSpeed_pos (gasDimension_ge_one n) hm
  have hdW := D.reconstructedDeviation_hasDerivAt_orbit hv (burgersPathJet c v).2
    (burgersPathJet_hasDerivAt c v) (burgersPathJet_slope_zero_ends hc v).uniformContinuous
  obtain ⟨V', _, hV', hx⟩ := exists_deriv_of_small_sonic_linearized_zero hκ hm D.base_mem
    (D.reconstructedFluxPath_physical hv.le) hdW hsmall V hV hz
  obtain ⟨u, hu⟩ := exists_phaseC1_of_scaled_variation ha V.1 V'.1 hV.1 hV'.1
    (fun x => (hx x).fst) hphase
  have hslave : ‖sonicSlaveSolverL (n := n) hm‖ *
      ‖fderiv ℝ (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)) W‖ < 1 :=
    (mul_le_mul_of_nonneg_right (norm_sonicSlaveSolverL_le_signed hm)
      (ContinuousLinearMap.opNorm_nonneg (fderiv ℝ
        (fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m)) W))).trans_lt hsmall
  have hgraph : V = fderiv ℝ D.reconstructedFluxPath w u.value.toBCF := by
    rw [hu]
    exact D.reconstructed_kernel_graph ha.ne' hv hslave V hz
  have hcenter : sonicCenterSolverL hm
      (fderiv ℝ (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)) (D.reconstructedFluxPath w) V) = 0 := by
    simp only [sonicCenterSolverL, sonicFullSolverL, ContinuousLinearMap.comp_apply, w, c, hz, map_zero]
  rw [hgraph, D.reconstructed_burgers_center_derivative ha hends hD hv u, he.fderiv] at hcenter
  have hT : transportPathL (-1) (pathScaleL ℝ a (scalarC0Embedding (e u))) = 0 :=
    (smul_eq_zero.mp hcenter).resolve_left (pow_ne_zero 2 ha.ne')
  have hscale : pathScaleL ℝ a (scalarC0Embedding (e u)) = 0 :=
    transportPathL_minus_one_injective (by simpa only [map_zero] using hT)
  have heu : e u = 0 := norm_eq_zero.mp (by
    rw [← scalarC0Embedding.norm_map, ← norm_pathScaleL ℝ ha.ne', hscale, norm_zero])
  have hu0 : u = 0 := e.injective (by simpa only [map_zero] using heu)
  rw [hgraph, hu0]
  exact map_zero _

end BGKSlaveMapData
end BGK

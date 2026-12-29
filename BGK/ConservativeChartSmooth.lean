module

public import BGK.BorderedZeroSet

/-! # Smooth conservative-to-flux coordinates in the uniform path norm -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter
open scoped Topology ContDiff ZeroAtInfty BoundedContinuousFunction

def conservativeC0Embedding : ConservativeDeviation →ₗᵢ[ℝ] ConservativePath where
  toFun := ZeroAtInftyContinuousMap.toBCF
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  norm_map' := fun _ => rfl

def splitConservativePathL : ConservativePath →L[ℝ] FluxPath :=
  ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).compLeftContinuousBounded ℝ).prod
    ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).compLeftContinuousBounded ℝ).prod
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).compLeftContinuousBounded ℝ))

@[simp] theorem splitConservativePathL_apply (U : ConservativePath) (x : ℝ) :
    fluxEvaluationL x (splitConservativePathL U) = U x := rfl

def assembleConservativePathL : FluxPath →L[ℝ] ConservativePath := by
  let L : FluxPath →ₗ[ℝ] ConservativePath :=
    { toFun := fun A => BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x => (A.1 x, (A.2.1 x, A.2.2 x)))
        (A.1.continuous.prodMk (A.2.1.continuous.prodMk A.2.2.continuous)) ‖A‖ (fun x => by
          rw [Prod.norm_def, Prod.norm_def]
          exact max_le ((A.1.norm_coe_le_norm x).trans (norm_fst_le A))
            (max_le ((A.2.1.norm_coe_le_norm x).trans ((norm_fst_le A.2).trans (norm_snd_le A)))
              ((A.2.2.norm_coe_le_norm x).trans ((norm_snd_le A.2).trans (norm_snd_le A)))))
      map_add' := fun _ _ => by ext x <;> rfl
      map_smul' := fun _ _ => by ext x <;> rfl }
  apply L.mkContinuous 1
  intro A
  rw [one_mul]
  exact (BoundedContinuousFunction.norm_le (norm_nonneg A)).mpr fun x => by
    change ‖(A.1 x, (A.2.1 x, A.2.2 x))‖ ≤ ‖A‖
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le ((A.1.norm_coe_le_norm x).trans (norm_fst_le A))
      (max_le ((A.2.1.norm_coe_le_norm x).trans ((norm_fst_le A.2).trans (norm_snd_le A)))
        ((A.2.2.norm_coe_le_norm x).trans ((norm_snd_le A.2).trans (norm_snd_le A))))

@[simp] theorem assembleConservativePathL_apply (A : FluxPath) (x : ℝ) :
    assembleConservativePathL A x = fluxEvaluationL x A := rfl

def conservativePathComponentsEquiv : ConservativePath ≃L[ℝ] FluxPath :=
  ContinuousLinearEquiv.equivOfInverse' splitConservativePathL assembleConservativePathL
    (by ext A x <;> rfl) (by ext U x <;> rfl)

theorem conservativePhysicalState_fluxPhysicalState (n : ℕ) {b : FluxState} (hb : b.1 ≠ 0) :
    conservativePhysicalState (fluxPhysicalState n b) =
      (1 / b.1, (b.2.1, fluxChartEnergy (gasDimension n) b.1 b.2.1 b.2.2)) := by
  unfold conservativePhysicalState fluxPhysicalState
  simp only [squaredSpeed_normalMean, normalMean, ite_true]
  apply Prod.ext
  · rfl
  apply Prod.ext
  · field_simp
  · unfold fluxChartTemperature fluxChartEnergy
    field_simp
    <;> ring

def conservativeChartPath (n : ℕ) (z : ℝ × ConservativeDeviation) : FluxPath :=
  conservativeFluxPath (gasDimension n) (splitConservativePathL (conservativeStatePathBCF n z))

theorem continuationFluxPath_eq_chart {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) :
    continuationFluxPath hz = conservativeChartPath n z := by
  have hA := continuationFluxPath_mem hz
  have he : fluxConservativePath (gasDimension n) (continuationFluxPath hz) =
      splitConservativePathL (conservativeStatePathBCF n z) := by
    have hx (x : ℝ) : fluxEvaluationL x (fluxConservativePath (gasDimension n) (continuationFluxPath hz)) =
        conservativeStatePath n z x := by
      rw [show fluxEvaluationL x (fluxConservativePath (gasDimension n) (continuationFluxPath hz)) =
        conservativePhysicalState (fluxPhysicalState n (fluxEvaluationL x (continuationFluxPath hz))) from
          (fluxConservativePath_apply _ hA x).trans
            (conservativePhysicalState_fluxPhysicalState n
              (b := fluxEvaluationL x (continuationFluxPath hz)) (positiveScalarPath_pos hA.1 x).ne').symm]
      rw [continuationFluxPath_physical, continuationSourcePath_conservativeState]
    apply Prod.ext
    · ext x; exact congrArg Prod.fst (hx x)
    · apply Prod.ext
      · ext x; exact congrArg (fun a : ConservativeState => a.2.1) (hx x)
      · ext x; exact congrArg (fun a : ConservativeState => a.2.2) (hx x)
  unfold conservativeChartPath
  rw [← he, conservativeFluxPath_left_inverse
    (lt_of_lt_of_le zero_lt_one (gasDimension_ge_one n)).ne' hA.1]

theorem conservativeStatePath_density_floor {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) :
    (splitConservativePathL (conservativeStatePathBCF n z)).1 ∈ PositiveScalarPaths := by
  obtain ⟨r, hr, hf⟩ := continuationSourcePath_density_floor hz
  refine ⟨r, hr, fun x => ?_⟩
  have he := congrArg Prod.fst (continuationSourcePath_conservativeState hz x)
  change (continuationSourcePath hz).rho x = (conservativeStatePath n z x).1 at he
  change r ≤ (conservativeStatePath n z x).1
  rw [← he]
  exact hf x

theorem contDiffAt_conservativeChartPath_fiber {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) :
    ContDiffAt ℝ ∞ (fun w : ConservativeDeviation => conservativeChartPath n (z.1, w)) z.2 := by
  have hstate : ContDiffAt ℝ ∞ (fun w : ConservativeDeviation =>
      conservativeReferenceBCF n z.1 + conservativeC0Embedding w) z.2 :=
    contDiffAt_const.add conservativeC0Embedding.contDiff.contDiffAt
  have hs := splitConservativePathL.contDiff.contDiffAt.comp z.2 hstate
  exact (contDiffAt_conservativeFluxPath (gasDimension n)
    (conservativeStatePath_density_floor hz)).comp z.2 hs

end BGK

module

public import BGK.PathLogarithm

/-! # Smooth physical-to-natural coordinates in the path Banach norm

All velocity coordinates are retained. The logarithms and reciprocal are
the actual pointwise functions, with their Banach-space smoothness proved in
the preceding modules. Assembly into the natural path space is bounded linear.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction

abbrev ComponentPaths (n : ℕ) := ScalarPath × ((Fin (n + 1) → ScalarPath) × ScalarPath)

theorem componentPaths_point_bound {n : ℕ} (P : ComponentPaths n) (x : ℝ) :
    ‖(P.1 x, ((fun i => P.2.1 i x), P.2.2 x))‖ ≤ ‖P‖ := by
  rw [Prod.norm_def, Prod.norm_def]
  apply max_le
  · exact (P.1.norm_coe_le_norm x).trans (norm_fst_le P)
  · apply max_le
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg P)).mpr
      intro i
      exact ((P.2.1 i).norm_coe_le_norm x).trans
        ((norm_le_pi_norm P.2.1 i).trans ((norm_fst_le P.2).trans (norm_snd_le P)))
    · exact (P.2.2.norm_coe_le_norm x).trans ((norm_snd_le P.2).trans (norm_snd_le P))

def assembleComponentPaths {n : ℕ} (P : ComponentPaths n) : NaturalPath n :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => (P.1 x, ((fun i => P.2.1 i x), P.2.2 x)))
    (P.1.continuous.prodMk ((continuous_pi (fun i => (P.2.1 i).continuous)).prodMk P.2.2.continuous))
    ‖P‖ (componentPaths_point_bound P)

def assembleComponentPathsL (n : ℕ) : ComponentPaths n →L[ℝ] NaturalPath n := by
  let L : ComponentPaths n →ₗ[ℝ] NaturalPath n :=
    { toFun := assembleComponentPaths
      map_add' := fun P Q => by ext x <;> rfl
      map_smul' := fun c P => by ext x <;> rfl }
  apply L.mkContinuous 1
  intro P
  change ‖assembleComponentPaths P‖ ≤ 1 * ‖P‖
  rw [one_mul]
  exact (BoundedContinuousFunction.norm_le (norm_nonneg P)).mpr (componentPaths_point_bound P)

theorem assembleComponentPathsL_apply {n : ℕ} (P : ComponentPaths n) (x : ℝ) :
    assembleComponentPathsL n P x = (P.1 x, ((fun i => P.2.1 i x), P.2.2 x)) := rfl

def splitNaturalPathL (n : ℕ) : NaturalPath n →L[ℝ] ComponentPaths n :=
  ((ContinuousLinearMap.fst ℝ ℝ (Velocity n × ℝ)).compLeftContinuousBounded ℝ).prod
    ((ContinuousLinearMap.pi (fun i : Fin (n + 1) =>
      ((ContinuousLinearMap.proj i).comp
        ((ContinuousLinearMap.fst ℝ (Velocity n) ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (Velocity n × ℝ)))).compLeftContinuousBounded ℝ)).prod
      (((ContinuousLinearMap.snd ℝ (Velocity n) ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (Velocity n × ℝ))).compLeftContinuousBounded ℝ))

def componentPathsEquiv (n : ℕ) : ComponentPaths n ≃L[ℝ] NaturalPath n :=
  ContinuousLinearEquiv.equivOfInverse' (assembleComponentPathsL n) (splitNaturalPathL n)
    (by ext P x <;> rfl) (by ext P x <;> rfl)

def PhysicalComponentDomain (n : ℕ) : Set (ComponentPaths n) :=
  {P | P.1 ∈ PositiveScalarPaths ∧ P.2.2 ∈ PositiveScalarPaths}

theorem isOpen_physicalComponentDomain (n : ℕ) : IsOpen (PhysicalComponentDomain n) :=
  (isOpen_positiveScalarPaths.preimage continuous_fst).inter
    (isOpen_positiveScalarPaths.preimage continuous_snd.snd)

def componentSpeedSquared {n : ℕ} (P : ComponentPaths n) : ScalarPath := ∑ i, (P.2.1 i) ^ 2

def physicalNaturalComponents (n : ℕ) (P : ComponentPaths n) : ComponentPaths n :=
  (pathLog P.1 - (gasDimension n / 2) •
      (BoundedContinuousFunction.const ℝ (Real.log (2 * Real.pi)) + pathLog P.2.2) -
      (1 / 2 : ℝ) • (componentSpeedSquared P * Ring.inverse P.2.2),
    ((fun i => P.2.1 i * Ring.inverse P.2.2), (1 / 2 : ℝ) • Ring.inverse P.2.2))

def physicalNaturalPath (n : ℕ) (P : ComponentPaths n) : NaturalPath n :=
  assembleComponentPathsL n (physicalNaturalComponents n P)

theorem contDiff_componentSpeedSquared (n : ℕ) : ContDiff ℝ ∞ (componentSpeedSquared (n := n)) := by
  unfold componentSpeedSquared
  fun_prop

theorem contDiffAt_physicalNaturalComponents {n : ℕ} {P : ComponentPaths n}
    (hP : P ∈ PhysicalComponentDomain n) : ContDiffAt ℝ ∞ (physicalNaturalComponents n) P := by
  have hlogρ := (contDiffAt_pathLog hP.1).comp P contDiffAt_fst
  have hlogT := (contDiffAt_pathLog hP.2).comp P contDiffAt_snd.snd
  have hinvT := (contDiffAt_pathInverse hP.2).comp P contDiffAt_snd.snd
  have hspeed := (contDiff_componentSpeedSquared n).contDiffAt (x := P)
  unfold physicalNaturalComponents
  fun_prop

theorem contDiffAt_physicalNaturalPath {n : ℕ} {P : ComponentPaths n}
    (hP : P ∈ PhysicalComponentDomain n) : ContDiffAt ℝ ∞ (physicalNaturalPath n) P :=
  (assembleComponentPathsL n).contDiff.contDiffAt.comp P (contDiffAt_physicalNaturalComponents hP)

theorem contDiffOn_physicalNaturalPath (n : ℕ) :
    ContDiffOn ℝ ∞ (physicalNaturalPath n) (PhysicalComponentDomain n) :=
  fun _ hP => (contDiffAt_physicalNaturalPath hP).contDiffWithinAt

theorem physicalToNatural_log_formula {n : ℕ} {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (u : Velocity n) :
    physicalToNatural ρ u T =
      (Real.log ρ - gasDimension n / 2 * (Real.log (2 * Real.pi) + Real.log T) -
        squaredSpeed u / (2 * T), (fun i => u i / T, 1 / (2 * T))) := by
  unfold physicalToNatural
  congr 2
  rw [Real.log_div hρ.ne' (pow_ne_zero _ (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * T)).ne'),
    Real.log_pow, Real.log_sqrt (by positivity), Real.log_mul (by positivity) hT.ne']
  unfold gasDimension
  push_cast
  ring

theorem physicalNaturalPath_apply {n : ℕ} {P : ComponentPaths n}
    (hP : P ∈ PhysicalComponentDomain n) (x : ℝ) :
    physicalNaturalPath n P x = physicalToNatural (P.1 x) (fun i => P.2.1 i x) (P.2.2 x) := by
  rw [physicalToNatural_log_formula (positiveScalarPath_pos hP.1 x) (positiveScalarPath_pos hP.2 x)]
  change assembleComponentPathsL n (physicalNaturalComponents n P) x = _
  rw [assembleComponentPathsL_apply]
  simp only [physicalNaturalComponents, pathLog_apply hP.1, pathLog_apply hP.2,
    pathInverse_apply hP.2, componentSpeedSquared, smul_apply, sub_apply, add_apply,
    BoundedContinuousFunction.const_apply, mul_apply, pow_apply, sum_apply, smul_eq_mul, squaredSpeed]
  ext i <;> ring

/-- Every positive physical component path admits a genuine open Gaussian
neighborhood for the previously constructed moment map. -/
theorem physicalNaturalPath_exists_interior {n : ℕ} {P : ComponentPaths n}
    (hP : P ∈ PhysicalComponentDomain n) :
    ∃ κ > 0, physicalNaturalPath n P ∈ NaturalPathInterior κ := by
  let T₁ := ‖P.2.2‖ + 1
  have hT₁ : 0 < T₁ := by dsimp only [T₁]; positivity
  refine ⟨1 / (8 * T₁), by positivity, ?_⟩
  apply physicalNaturalPath_interior
    (P := assembleComponentPathsL n P)
    (fun x => positiveScalarPath_pos hP.2 x) hT₁
  · intro x
    change P.2.2 x ≤ ‖P.2.2‖ + 1
    have hh : |P.2.2 x| ≤ ‖P.2.2‖ := P.2.2.norm_coe_le_norm x
    linarith [le_abs_self (P.2.2 x)]
  · exact physicalNaturalPath_apply hP

def PhysicalPathDomain (n : ℕ) : Set (NaturalPath n) :=
  (splitNaturalPathL n) ⁻¹' PhysicalComponentDomain n

theorem isOpen_physicalPathDomain (n : ℕ) : IsOpen (PhysicalPathDomain n) :=
  (isOpen_physicalComponentDomain n).preimage (splitNaturalPathL n).continuous

def physicalNaturalPathBCF (n : ℕ) (P : NaturalPath n) : NaturalPath n :=
  physicalNaturalPath n (splitNaturalPathL n P)

theorem contDiffAt_physicalNaturalPathBCF {n : ℕ} {P : NaturalPath n}
    (hP : P ∈ PhysicalPathDomain n) : ContDiffAt ℝ ∞ (physicalNaturalPathBCF n) P :=
  (contDiffAt_physicalNaturalPath hP).comp P (splitNaturalPathL n).contDiff.contDiffAt

theorem physicalNaturalPathBCF_apply {n : ℕ} {P : NaturalPath n}
    (hP : P ∈ PhysicalPathDomain n) (x : ℝ) :
    physicalNaturalPathBCF n P x = physicalToNatural (P x).1 (P x).2.1 (P x).2.2 :=
  physicalNaturalPath_apply hP x

theorem physicalNaturalPathBCF_exists_interior {n : ℕ} {P : NaturalPath n}
    (hP : P ∈ PhysicalPathDomain n) :
    ∃ κ > 0, physicalNaturalPathBCF n P ∈ NaturalPathInterior κ :=
  physicalNaturalPath_exists_interior hP

end BGK

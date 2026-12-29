module

public import BGK.NaturalTaylor
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# The Maxwellian as a smooth map of bounded continuous paths

The target is the supremum-norm space of sources multiplied by
`exp (κ |ξ|²)`. Uniform Taylor bounds prove actual Fréchet derivatives;
pointwise differentiability alone would not suffice for this conclusion.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open Filter Set
open scoped Topology ContDiff BoundedContinuousFunction

abbrev NaturalPath (n : ℕ) := ℝ →ᵇ NaturalState n
abbrev GaussianSourceSpace (n : ℕ) := (ℝ × Velocity n) →ᵇ ℝ

def NaturalPathValid {n : ℕ} (κ : ℝ) (A : NaturalPath n) : Prop :=
  ∀ x, 2 * κ ≤ (A x).2.2

def NaturalPathInterior {n : ℕ} (κ : ℝ) : Set (NaturalPath n) :=
  {A | ∃ ε > 0, ∀ x, 2 * κ + ε ≤ (A x).2.2}

theorem naturalPathInterior_valid {n : ℕ} {κ : ℝ} {A : NaturalPath n}
    (hA : A ∈ NaturalPathInterior κ) : NaturalPathValid κ A := by
  obtain ⟨ε, hε, hA⟩ := hA
  intro x
  linarith [hA x]

theorem naturalPath_temperature_sub_bound {n : ℕ} (A B : NaturalPath n) (x : ℝ) :
    |(B x).2.2 - (A x).2.2| ≤ ‖B - A‖ :=
  (naturalState_temperature_bound ((B - A) x)).trans ((B - A).norm_coe_le_norm x)

theorem isOpen_naturalPathInterior {n : ℕ} (κ : ℝ) :
    IsOpen (NaturalPathInterior (n := n) κ) := by
  rw [Metric.isOpen_iff]
  intro A hA
  obtain ⟨ε, hε, hA⟩ := hA
  refine ⟨ε / 2, by positivity, ?_⟩
  intro B hB
  refine ⟨ε / 2, by positivity, fun x => ?_⟩
  have hdist : ‖B - A‖ < ε / 2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hB
  have habs := naturalPath_temperature_sub_bound A B x
  have := neg_abs_le ((B x).2.2 - (A x).2.2)
  linarith [hA x]

theorem continuous_weightedNaturalDifferential {n q : ℕ} (κ : ℝ) (A : NaturalPath n)
    (h : Fin q → NaturalPath n) :
    Continuous (fun z : ℝ × Velocity n =>
      weightedNaturalDifferential κ q (A z.1) (fun j => h j z.1) z.2) := by
  unfold weightedNaturalDifferential naturalDifferential naturalMaxwellian
  have hphase := continuous_naturalPhase.comp (A.continuous.comp continuous_fst |>.prodMk continuous_snd)
  have hd (j : Fin q) := continuous_naturalPhase.comp
    ((h j).continuous.comp continuous_fst |>.prodMk continuous_snd)
  exact ((Real.continuous_exp.comp hphase).mul (continuous_finsetProd _ (fun j _ => hd j))).mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_squaredSpeed.comp continuous_snd)))

theorem weightedNaturalDifferential_path_bound {n q : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (A : NaturalPath n) (hA : NaturalPathValid κ A) (h : Fin q → NaturalPath n)
    (z : ℝ × Velocity n) :
    |weightedNaturalDifferential κ q (A z.1) (fun j => h j z.1) z.2| ≤
      naturalDerivativeBound n κ ‖A‖ q * ∏ j, ‖h j‖ := by
  rw [weightedNaturalDifferential, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (naturalDifferential_gaussian_bound hκ (A.norm_coe_le_norm z.1) (hA z.1) q _ z.2).trans
    (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun j _ => (h j).norm_coe_le_norm z.1)) (naturalDerivativeBound_pos n hκ ‖A‖ q).le)

/-- Outside the Gaussian band we use zero; all regularity theorems are on
the open set with a uniform positive margin inside the band. -/
def naturalSourceJetValue {n : ℕ} (κ : ℝ) (hκ : 0 < κ) (q : ℕ) (A : NaturalPath n)
    (h : Fin q → NaturalPath n) : GaussianSourceSpace n := by
  classical
  exact if hA : NaturalPathValid κ A then
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z => weightedNaturalDifferential κ q (A z.1) (fun j => h j z.1) z.2)
      (continuous_weightedNaturalDifferential κ A h)
      (naturalDerivativeBound n κ ‖A‖ q * ∏ j, ‖h j‖)
      (weightedNaturalDifferential_path_bound hκ A hA h)
  else 0

theorem naturalSourceJetValue_apply {n q : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {A : NaturalPath n} (hA : NaturalPathValid κ A) (h : Fin q → NaturalPath n)
    (z : ℝ × Velocity n) :
    naturalSourceJetValue κ hκ q A h z =
      weightedNaturalDifferential κ q (A z.1) (fun j => h j z.1) z.2 := by
  simp only [naturalSourceJetValue, dite_eq_left hA]
  rfl

def naturalPointJet {n : ℕ} (κ : ℝ) (q : ℕ) (A : NaturalPath n) (z : ℝ × Velocity n) :
    MultilinearMap ℝ (fun _ : Fin q => NaturalPath n) ℝ :=
  (naturalMaxwellian (A z.1) z.2 * Real.exp (κ * squaredSpeed z.2)) •
    (MultilinearMap.mkPiAlgebra ℝ (Fin q) ℝ).compLinearMap
      (fun _ => ((naturalPhaseL z.2).comp (BoundedContinuousFunction.evalCLM ℝ z.1)).toLinearMap)

theorem naturalPointJet_apply {n q : ℕ} (κ : ℝ) (A : NaturalPath n)
    (z : ℝ × Velocity n) (h : Fin q → NaturalPath n) :
    naturalPointJet κ q A z h =
      weightedNaturalDifferential κ q (A z.1) (fun j => h j z.1) z.2 := by
  change (naturalMaxwellian (A z.1) z.2 * Real.exp (κ * squaredSpeed z.2)) *
    (∏ j, naturalPhase (h j z.1) z.2) = _
  unfold weightedNaturalDifferential naturalDifferential
  ring

def naturalSourceJetMultilinear {n : ℕ} (κ : ℝ) (hκ : 0 < κ) (q : ℕ) (A : NaturalPath n) :
    MultilinearMap ℝ (fun _ : Fin q => NaturalPath n) (GaussianSourceSpace n) where
  toFun := naturalSourceJetValue κ hκ q A
  map_update_add' h i u v := by
    classical
    by_cases hA : NaturalPathValid κ A
    · ext z
      simp only [add_apply, naturalSourceJetValue_apply hκ hA,
        ← naturalPointJet_apply]
      exact (naturalPointJet κ q A z).map_update_add h i u v
    · simp only [naturalSourceJetValue, dite_eq_right hA, add_zero]
  map_update_smul' h i c u := by
    classical
    by_cases hA : NaturalPathValid κ A
    · ext z
      simp only [smul_apply, naturalSourceJetValue_apply hκ hA,
        ← naturalPointJet_apply]
      exact (naturalPointJet κ q A z).map_update_smul h i c u
    · simp only [naturalSourceJetValue, dite_eq_right hA, smul_zero]

theorem naturalSourceJetMultilinear_bound {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (q : ℕ) (A : NaturalPath n) (h : Fin q → NaturalPath n) :
    ‖naturalSourceJetMultilinear κ hκ q A h‖ ≤
      naturalDerivativeBound n κ ‖A‖ q * ∏ j, ‖h j‖ := by
  apply (BoundedContinuousFunction.norm_le (mul_nonneg
    (naturalDerivativeBound_pos n hκ ‖A‖ q).le (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))).2
  intro z
  change ‖naturalSourceJetValue κ hκ q A h z‖ ≤ _
  by_cases hA : NaturalPathValid κ A
  · rw [naturalSourceJetValue_apply hκ hA, Real.norm_eq_abs]
    exact weightedNaturalDifferential_path_bound hκ A hA h z
  · simp only [naturalSourceJetValue, dite_eq_right hA, zero_apply, norm_zero]
    exact mul_nonneg (naturalDerivativeBound_pos n hκ ‖A‖ q).le
      (Finset.prod_nonneg (fun _ _ => norm_nonneg _))

def naturalSourceJet {n : ℕ} (κ : ℝ) (hκ : 0 < κ) (q : ℕ) (A : NaturalPath n) :
    ContinuousMultilinearMap ℝ (fun _ : Fin q => NaturalPath n) (GaussianSourceSpace n) :=
  (naturalSourceJetMultilinear κ hκ q A).mkContinuous
    (naturalDerivativeBound n κ ‖A‖ q) (naturalSourceJetMultilinear_bound hκ q A)

theorem naturalSourceJet_apply {n q : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {A : NaturalPath n} (hA : NaturalPathValid κ A) (h : Fin q → NaturalPath n)
    (z : ℝ × Velocity n) :
    naturalSourceJet κ hκ q A h z =
      weightedNaturalDifferential κ q (A z.1) (fun j => h j z.1) z.2 :=
  naturalSourceJetValue_apply hκ hA h z

theorem naturalSourceJet_norm_le {n : ℕ} {κ H : ℝ} (hκ : 0 < κ)
    (q : ℕ) {A : NaturalPath n} (hA : NaturalPathValid κ A) (hAH : ‖A‖ ≤ H) :
    ‖naturalSourceJet κ hκ q A‖ ≤ naturalDerivativeBound n κ H q := by
  apply ContinuousMultilinearMap.opNorm_le_bound (naturalDerivativeBound_pos n hκ H q).le
  intro h
  apply (BoundedContinuousFunction.norm_le (mul_nonneg
    (naturalDerivativeBound_pos n hκ H q).le (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))).2
  intro z
  rw [naturalSourceJet_apply hκ hA, Real.norm_eq_abs, weightedNaturalDifferential,
    abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (naturalDifferential_gaussian_bound hκ ((A.norm_coe_le_norm z.1).trans hAH)
    (hA z.1) q _ z.2).trans
    (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun j _ => (h j).norm_coe_le_norm z.1)) (naturalDerivativeBound_pos n hκ H q).le)

theorem naturalSourceJet_lipschitz {n : ℕ} {κ H : ℝ} (hκ : 0 < κ)
    (q : ℕ) {A B : NaturalPath n} (hA : NaturalPathValid κ A) (hB : NaturalPathValid κ B)
    (hAH : ‖A‖ ≤ H) (hBH : ‖B‖ ≤ H) :
    ‖naturalSourceJet κ hκ q B - naturalSourceJet κ hκ q A‖ ≤
      naturalDerivativeBound n κ H (q + 1) * ‖B - A‖ := by
  have hC := (naturalDerivativeBound_pos n hκ H (q + 1)).le
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hC (norm_nonneg _))
  intro h
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (mul_nonneg hC (norm_nonneg _))
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))).2
  intro z
  change |naturalSourceJet κ hκ q B h z - naturalSourceJet κ hκ q A h z| ≤ _
  rw [naturalSourceJet_apply hκ hA, naturalSourceJet_apply hκ hB]
  exact (weightedNaturalDifferential_lipschitz hκ
    ⟨(A.norm_coe_le_norm z.1).trans hAH, hA z.1⟩
    ⟨(B.norm_coe_le_norm z.1).trans hBH, hB z.1⟩ q _ z.2).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left ((B - A).norm_coe_le_norm z.1) hC)
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => (h j).norm_coe_le_norm z.1))
      (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (mul_nonneg hC (norm_nonneg _)))

theorem naturalSourceJet_taylor {n : ℕ} {κ H : ℝ} (hκ : 0 < κ)
    (q : ℕ) {A B : NaturalPath n} (hA : NaturalPathValid κ A) (hB : NaturalPathValid κ B)
    (hAH : ‖A‖ ≤ H) (hBH : ‖B‖ ≤ H) :
    ‖naturalSourceJet κ hκ q B - naturalSourceJet κ hκ q A -
      (naturalSourceJet κ hκ (q + 1) A).curryLeft (B - A)‖ ≤
      naturalDerivativeBound n κ H (q + 2) * ‖B - A‖ ^ 2 := by
  have hC := (naturalDerivativeBound_pos n hκ H (q + 2)).le
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hC (sq_nonneg _))
  intro h
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (mul_nonneg hC (sq_nonneg _))
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))).2
  intro z
  change |naturalSourceJet κ hκ q B h z - naturalSourceJet κ hκ q A h z -
    naturalSourceJet κ hκ (q + 1) A (Fin.cons (B - A) h) z| ≤ _
  rw [naturalSourceJet_apply hκ hA, naturalSourceJet_apply hκ hA, naturalSourceJet_apply hκ hB]
  have he : (fun j => (Fin.cons (B - A) h : Fin (q + 1) → NaturalPath n) j z.1) = Fin.cons (B z.1 - A z.1) (fun j => h j z.1) := by
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  rw [he]
  exact (weightedNaturalDifferential_taylor hκ
    ⟨(A.norm_coe_le_norm z.1).trans hAH, hA z.1⟩
    ⟨(B.norm_coe_le_norm z.1).trans hBH, hB z.1⟩ q _ z.2).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((B - A).norm_coe_le_norm z.1) 2) hC)
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => (h j).norm_coe_le_norm z.1))
      (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (mul_nonneg hC (sq_nonneg _)))

theorem hasFDerivAt_naturalSourceJet {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (q : ℕ) {A : NaturalPath n} (hA : A ∈ NaturalPathInterior κ) :
    HasFDerivAt (naturalSourceJet κ hκ q) (naturalSourceJet κ hκ (q + 1) A).curryLeft A := by
  refine (hasFDerivAt_iff_isLittleO (𝕜 := ℝ) (f := naturalSourceJet κ hκ q)
    (f' := (naturalSourceJet κ hκ (q + 1) A).curryLeft) (x := A)).mpr ?_
  have hb : (fun B => naturalSourceJet κ hκ q B - naturalSourceJet κ hκ q A -
      (naturalSourceJet κ hκ (q + 1) A).curryLeft (B - A)) =O[𝓝 A]
        (fun B => ‖B - A‖ ^ 2) := by
    apply Asymptotics.IsBigO.of_bound (naturalDerivativeBound n κ (‖A‖ + 1) (q + 2))
    filter_upwards [(isOpen_naturalPathInterior κ).mem_nhds hA,
      Metric.ball_mem_nhds A (by norm_num : (0 : ℝ) < 1)] with B hB hdist
    have hBH : ‖B‖ ≤ ‖A‖ + 1 := by
      have := norm_le_norm_add_norm_sub' B A
      have hd : ‖B - A‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hdist
      linarith
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖B - A‖))] using
      naturalSourceJet_taylor hκ q (naturalPathInterior_valid hA) (naturalPathInterior_valid hB)
        (by linarith : ‖A‖ ≤ ‖A‖ + 1) hBH
  exact hb.trans_isLittleO (Asymptotics.isLittleO_pow_sub_sub A (by norm_num : 1 < 2))

/-- The actual weighted Maxwellian source map. -/
def naturalSource {n : ℕ} (κ : ℝ) (hκ : 0 < κ) (A : NaturalPath n) : GaussianSourceSpace n :=
  (naturalSourceJet κ hκ 0 A).curry0

theorem naturalSource_apply {n : ℕ} {κ : ℝ} (hκ : 0 < κ) {A : NaturalPath n}
    (hA : NaturalPathValid κ A) (x : ℝ) (ξ : Velocity n) :
    naturalSource κ hκ A (x, ξ) = naturalMaxwellian (A x) ξ * Real.exp (κ * squaredSpeed ξ) := by
  change naturalSourceJet κ hκ 0 A 0 (x, ξ) = _
  rw [naturalSourceJet_apply hκ hA]
  simp only [weightedNaturalDifferential, naturalDifferential, Finset.univ_eq_empty,
    Finset.prod_empty, mul_one]

theorem hasFTaylorSeriesUpToOn_naturalSource {n : ℕ} {κ : ℝ} (hκ : 0 < κ) :
    HasFTaylorSeriesUpToOn ∞ (naturalSource (n := n) κ hκ)
      (fun A q => naturalSourceJet κ hκ q A) (NaturalPathInterior κ) where
  zero_eq := fun _ _ => rfl
  fderivWithin := fun q _ _A hA => (hasFDerivAt_naturalSourceJet hκ q hA).hasFDerivWithinAt
  cont := fun q _ _A hA => (hasFDerivAt_naturalSourceJet hκ q hA).continuousAt.continuousWithinAt

theorem contDiffOn_naturalSource {n : ℕ} {κ : ℝ} (hκ : 0 < κ) :
    ContDiffOn ℝ ∞ (naturalSource (n := n) κ hκ) (NaturalPathInterior κ) :=
  (hasFTaylorSeriesUpToOn_naturalSource hκ).contDiffOn

end BGK

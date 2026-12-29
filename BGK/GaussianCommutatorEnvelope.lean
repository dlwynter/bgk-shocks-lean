module

public import BGK.GaussianDecayingSourceCompactness

/-! # Actual Gaussian transport cutoff commutators: the vanishing envelope -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

def gaussianSpatialMultiplyL (n : ℕ) (χ : ScalarPath) :
    GaussianSourceSpace n →L[ℝ] GaussianSourceSpace n :=
  ContinuousLinearMap.mul ℝ (GaussianSourceSpace n) (gaussianScalarLift n χ)

@[simp] theorem gaussianSpatialMultiplyL_apply {n : ℕ} (χ : ScalarPath)
    (F : GaussianSourceSpace n) (x : ℝ) (ξ : Velocity n) :
    gaussianSpatialMultiplyL n χ F (x, ξ) = χ x * F (x, ξ) := rfl

theorem abs_scalarPath_sub_le (χ : ScalarPath) (x y : ℝ) :
    |χ x - χ y| ≤ 2 * ‖χ‖ :=
  (abs_sub _ _).trans (by
    have hx : |χ x| ≤ ‖χ‖ := χ.norm_coe_le_norm x
    have hy : |χ y| ≤ ‖χ‖ := χ.norm_coe_le_norm y
    linarith)

def gaussianCommutatorEnvelope (n : ℕ) (χ : ScalarPath) : GaussianSourceSpace n :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => exponentialAverage (fun s => |χ z.1 - χ (z.1 - z.2 0 * s)|))
    (by
      apply continuous_iff_continuousAt.mpr
      intro z
      apply tendsto_exponentialAverage (C := 2 * ‖χ‖)
      · intro p
        exact (continuous_const.sub (χ.continuous.comp
          (continuous_const.sub (continuous_const.mul continuous_id)))).abs
      · intro p s
        rw [abs_abs]
        exact abs_scalarPath_sub_le χ _ _
      · intro s
        exact ((χ.continuous.comp continuous_fst).sub
          (χ.continuous.comp (continuous_fst.sub ((continuous_apply 0).comp continuous_snd |>.mul continuous_const)))).abs.continuousAt)
    (2 * ‖χ‖) (fun z => abs_exponentialAverage_le
      (by fun_prop) (fun s => by rw [abs_abs]; exact abs_scalarPath_sub_le χ _ _))

@[simp] theorem gaussianCommutatorEnvelope_apply (n : ℕ) (χ : ScalarPath) (x : ℝ) (ξ : Velocity n) :
    gaussianCommutatorEnvelope n χ (x, ξ) =
      exponentialAverage (fun s => |χ x - χ (x - ξ 0 * s)|) := rfl

theorem gaussianCommutatorEnvelope_nonneg (n : ℕ) (χ : ScalarPath) (x : ℝ) (ξ : Velocity n) :
    0 ≤ gaussianCommutatorEnvelope n χ (x, ξ) := exponentialAverage_nonneg fun _ => abs_nonneg _

theorem gaussianCommutatorEnvelope_zero_limit {n : ℕ} (χ : ScalarPath)
    {l : Filter ℝ} [l.IsCountablyGenerated] {c : ℝ} (hχ : Tendsto χ l (𝓝 c))
    (hshift : ∀ t : ℝ, Tendsto (fun x => x - t) l l) (ξ : Velocity n) :
    Tendsto (fun x => gaussianCommutatorEnvelope n χ (x, ξ)) l (𝓝 0) := by
  have ht := tendsto_exponentialAverage (l := l) (p := fun _ => 0) (C := 2 * ‖χ‖)
    (q := fun x s => |χ x - χ (x - ξ 0 * s)|)
    (fun x => by fun_prop)
    (fun x s => by rw [abs_abs]; exact abs_scalarPath_sub_le χ _ _)
    (fun s => by
      simpa only [Function.comp_def, sub_self, abs_zero] using (hχ.sub (hχ.comp (hshift (ξ 0 * s)))).abs)
  simpa only [gaussianCommutatorEnvelope_apply, exponentialAverage_const] using ht

def gaussianTransportCommutator (n : ℕ) (χ : ScalarPath) :
    GaussianSourceSpace n →L[ℝ] GaussianSourceSpace n :=
  (gaussianSpatialMultiplyL n χ).comp (gaussianTransportL n) -
    (gaussianTransportL n).comp (gaussianSpatialMultiplyL n χ)

theorem gaussianTransportCommutator_bound {n : ℕ} (χ : ScalarPath)
    (F : GaussianSourceSpace n) (x : ℝ) (ξ : Velocity n) :
    |gaussianTransportCommutator n χ F (x, ξ)| ≤ gaussianCommutatorEnvelope n χ (x, ξ) * ‖F‖ := by
  have hF := transportAverage_integrable (ξ 0) x (gaussianSource_continuous_spatial F ξ)
    (fun y => gaussianSource_abs_le F (y, ξ))
  have hχF := transportAverage_integrable (ξ 0) x
    (gaussianSource_continuous_spatial (gaussianSpatialMultiplyL n χ F) ξ)
    (fun y => gaussianSource_abs_le (gaussianSpatialMultiplyL n χ F) (y, ξ))
  simp only [gaussianSpatialMultiplyL_apply] at hχF
  have hEnv := exponentialAverage_integrable
    (q := fun s => |χ x - χ (x - ξ 0 * s)|) (C := 2 * ‖χ‖)
    (by fun_prop) (fun s => by rw [abs_abs]; exact abs_scalarPath_sub_le χ _ _) 0
  change |χ x * (∫ s in Ioi (0 : ℝ), Real.exp (-s) * F (x - ξ 0 * s, ξ)) -
    (∫ s in Ioi (0 : ℝ), Real.exp (-s) * (χ (x - ξ 0 * s) * F (x - ξ 0 * s, ξ)))| ≤
      (∫ s in Ioi (0 : ℝ), Real.exp (-s) * |χ x - χ (x - ξ 0 * s)|) * ‖F‖
  rw [← integral_const_mul, ← integral_sub (hF.const_mul (χ x)) hχF, ← integral_mul_const]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae ((hF.const_mul (χ x)).sub hχF).abs (hEnv.mul_const ‖F‖)
  exact Eventually.of_forall fun s => by
    change |χ x * (Real.exp (-s) * F (x - ξ 0 * s, ξ)) -
      Real.exp (-s) * (χ (x - ξ 0 * s) * F (x - ξ 0 * s, ξ))| ≤ _
    calc
      _ = |(Real.exp (-s) * (χ x - χ (x - ξ 0 * s))) * F (x - ξ 0 * s, ξ)| := by
        congr 1
        ring
      _ = (Real.exp (-s) * |χ x - χ (x - ξ 0 * s)|) * |F (x - ξ 0 * s, ξ)| := by
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (gaussianSource_abs_le F _) (by positivity)

theorem gaussianMomentL_spatialMultiply {n : ℕ} (κ : ℝ) (w : Velocity n → ℝ)
    (hw : Continuous w)
    (hi : Integrable (fun ξ => w ξ * Real.exp (-κ * squaredSpeed ξ)) (velocityMeasure n))
    (χ : ScalarPath) :
    (gaussianMomentL κ w hw hi).comp (gaussianSpatialMultiplyL n χ) =
      (ContinuousLinearMap.mul ℝ ScalarPath χ).comp (gaussianMomentL κ w hw hi) := by
  apply ContinuousLinearMap.ext
  intro F
  apply BoundedContinuousFunction.ext
  intro x
  change gaussianMomentL κ w hw hi (gaussianSpatialMultiplyL n χ F) x =
    χ x * gaussianMomentL κ w hw hi F x
  rw [gaussianMomentL_apply, gaussianMomentL_apply, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun ξ => by simp only [gaussianSpatialMultiplyL_apply]; ring

theorem gaussianMomentL_commutator {n : ℕ} (κ : ℝ) (w : Velocity n → ℝ)
    (hw : Continuous w)
    (hi : Integrable (fun ξ => w ξ * Real.exp (-κ * squaredSpeed ξ)) (velocityMeasure n))
    (χ : ScalarPath) :
    (gaussianMomentL κ w hw hi).comp (gaussianTransportCommutator n χ) =
      (ContinuousLinearMap.mul ℝ ScalarPath χ).comp ((gaussianMomentL κ w hw hi).comp (gaussianTransportL n)) -
        ((gaussianMomentL κ w hw hi).comp (gaussianTransportL n)).comp (gaussianSpatialMultiplyL n χ) := by
  rw [gaussianTransportCommutator, ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.comp_assoc,
    gaussianMomentL_spatialMultiply, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]

end BGK

module

public import BGK.Burgers
public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

/-!
# The phase-fixed Burgers operator on functions vanishing at infinity

The domain consists of pairs `(v,v')` of continuous functions vanishing at
infinity, with the derivative relation verified and `v(0)=0`. Its norm is
the maximum of the two supremum norms. The explicit inverse is a bounded
linear isomorphism; no inverse or estimate is postulated.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology ZeroAtInfty

abbrev DecayingFunction := C₀(ℝ, ℝ)

theorem c0_abs_apply_le_norm (f : DecayingFunction) (x : ℝ) : |f x| ≤ ‖f‖ :=
  f.toBCF.norm_coe_le_norm x

theorem c0_norm_le {f : DecayingFunction} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x, |f x| ≤ M) : ‖f‖ ≤ M :=
  (BoundedContinuousFunction.norm_le hM).mpr hf

theorem continuous_scaled_tanh (c : ℝ) : Continuous (fun x => Real.tanh (c * x)) := by
  simp_rw [Real.tanh_eq_sinh_div_cosh]
  exact ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div
    (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
    (fun x => ne_of_gt (Real.cosh_pos _)))

def tanhMultiplier (c : ℝ) (v : DecayingFunction) : DecayingFunction where
  toFun x := Real.tanh (c * x) * v x
  continuous_toFun := (continuous_scaled_tanh c).mul (map_continuous v)
  zero_at_infty' := by
    apply squeeze_zero_norm (a := fun x => |v x|)
    · intro x
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_tanh_lt_one _).le
    · simpa only [abs_zero] using (zero_at_infty v).abs

theorem norm_tanhMultiplier_le (c : ℝ) (v : DecayingFunction) :
    ‖tanhMultiplier c v‖ ≤ ‖v‖ := by
  apply c0_norm_le (norm_nonneg _)
  intro x
  change |Real.tanh (c * x) * v x| ≤ ‖v‖
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_tanh_lt_one _).le).trans
    (c0_abs_apply_le_norm v x)

def phaseC1Submodule : Submodule ℝ (DecayingFunction × DecayingFunction) where
  carrier := {v | (∀ x, HasDerivAt v.1 (v.2 x) x) ∧ v.1 0 = 0}
  zero_mem' := ⟨fun x => hasDerivAt_const x 0, rfl⟩
  add_mem' := by
    intro v w hv hw
    refine ⟨fun x => ?_, ?_⟩
    · exact (hv.1 x).add (hw.1 x)
    · change v.1 0 + w.1 0 = 0
      rw [hv.2, hw.2, add_zero]
  smul_mem' := by
    intro a v hv
    refine ⟨fun x => ?_, ?_⟩
    · exact (hv.1 x).const_mul a
    · change a * v.1 0 = 0
      rw [hv.2, mul_zero]

def PhaseC1 : Type := ↥phaseC1Submodule

instance : NormedAddCommGroup PhaseC1 := inferInstanceAs (NormedAddCommGroup ↥phaseC1Submodule)
instance : NormedSpace ℝ PhaseC1 := inferInstanceAs (NormedSpace ℝ ↥phaseC1Submodule)

def PhaseC1.value (v : PhaseC1) : DecayingFunction := v.1.1
def PhaseC1.slope (v : PhaseC1) : DecayingFunction := v.1.2

theorem PhaseC1.hasDerivAt (v : PhaseC1) (x : ℝ) :
    HasDerivAt v.value (v.slope x) x := v.2.1 x

theorem PhaseC1.phase (v : PhaseC1) : v.value 0 = 0 := v.2.2

theorem PhaseC1.norm_value_le (v : PhaseC1) : ‖v.value‖ ≤ ‖v‖ :=
  le_max_left _ _

theorem PhaseC1.norm_slope_le (v : PhaseC1) : ‖v.slope‖ ≤ ‖v‖ :=
  le_max_right _ _

theorem PhaseC1.ext_value {v w : PhaseC1} (h : v.value = w.value) : v = w := by
  apply Subtype.ext
  apply Prod.ext h
  apply ZeroAtInftyContinuousMap.ext
  intro x
  exact (v.hasDerivAt x).unique (h ▸ w.hasDerivAt x)

def burgersInverseC0 (c : ℝ) (hc : 0 < c) (g : DecayingFunction) : DecayingFunction where
  toFun := burgersInverse c g
  continuous_toFun := continuous_burgersInverse c (map_continuous g)
  zero_at_infty' := burgersInverse_zero_at_infty hc g

def burgersInverseC1 (c : ℝ) (hc : 0 < c) (g : DecayingFunction) : PhaseC1 :=
  ⟨(burgersInverseC0 c hc g,
    g - (2 * c) • tanhMultiplier c (burgersInverseC0 c hc g)),
    ⟨fun x => by
      change HasDerivAt (burgersInverse c g)
        (g x - (2 * c) * (Real.tanh (c * x) * burgersInverse c g x)) x
      simpa only [mul_assoc] using hasDerivAt_burgersInverse c (map_continuous g) x,
      burgersInverse_zero c g⟩⟩

theorem norm_burgersInverse_value_le {c : ℝ} (hc : 0 < c) (g : DecayingFunction) :
    ‖(burgersInverseC1 c hc g).value‖ ≤ ‖g‖ / c := by
  apply c0_norm_le (by positivity)
  exact abs_burgersInverse_le hc (norm_nonneg _) (map_continuous g)
    (c0_abs_apply_le_norm g)

theorem norm_burgersInverse_slope_le {c : ℝ} (hc : 0 < c) (g : DecayingFunction) :
    ‖(burgersInverseC1 c hc g).slope‖ ≤ 3 * ‖g‖ := by
  apply c0_norm_le (by positivity)
  intro x
  have h := abs_deriv_burgersInverse_le hc (norm_nonneg _) (map_continuous g)
    (c0_abs_apply_le_norm g) x
  rw [(hasDerivAt_burgersInverse c (map_continuous g) x).deriv] at h
  change |g x - (2 * c) * (Real.tanh (c * x) * burgersInverse c g x)| ≤ _
  simpa only [mul_assoc] using h

def burgersInverseBound (c : ℝ) : ℝ := 1 / c + 3

theorem burgersInverseBound_pos {c : ℝ} (hc : 0 < c) : 0 < burgersInverseBound c := by
  unfold burgersInverseBound
  positivity

theorem norm_burgersInverseC1_le {c : ℝ} (hc : 0 < c) (g : DecayingFunction) :
    ‖burgersInverseC1 c hc g‖ ≤ burgersInverseBound c * ‖g‖ := by
  change max ‖(burgersInverseC1 c hc g).value‖ ‖(burgersInverseC1 c hc g).slope‖ ≤ _
  have h1 := norm_burgersInverse_value_le hc g
  have h2 := norm_burgersInverse_slope_le hc g
  have h3 : 0 ≤ ‖g‖ / c := div_nonneg (norm_nonneg _) hc.le
  unfold burgersInverseBound
  rw [add_mul, one_div_mul_eq_div]
  apply max_le <;> nlinarith [norm_nonneg g]

/-- The estimate also holds for the manuscript's sum of the two supremum norms. -/
theorem burgersInverse_sum_norm_le {c : ℝ} (hc : 0 < c) (g : DecayingFunction) :
    ‖(burgersInverseC1 c hc g).value‖ + ‖(burgersInverseC1 c hc g).slope‖ ≤
      burgersInverseBound c * ‖g‖ := by
  calc
    _ ≤ ‖g‖ / c + 3 * ‖g‖ := add_le_add
      (norm_burgersInverse_value_le hc g) (norm_burgersInverse_slope_le hc g)
    _ = burgersInverseBound c * ‖g‖ := by unfold burgersInverseBound; ring

theorem burgersInverseC1_add {c : ℝ} (hc : 0 < c) (g h : DecayingFunction) :
    burgersInverseC1 c hc (g + h) = burgersInverseC1 c hc g + burgersInverseC1 c hc h := by
  apply PhaseC1.ext_value
  apply ZeroAtInftyContinuousMap.ext
  intro x
  change burgersInverse c (g + h) x = burgersInverse c g x + burgersInverse c h x
  unfold burgersInverse
  change (∫ s in (0 : ℝ)..x, burgersWeight c s * (g s + h s)) / burgersWeight c x = _
  simp_rw [mul_add]
  have hg : IntervalIntegrable (fun s => burgersWeight c s * g s) volume 0 x :=
    ((continuous_burgersWeight c).mul (map_continuous g)).intervalIntegrable 0 x
  have hh : IntervalIntegrable (fun s => burgersWeight c s * h s) volume 0 x :=
    ((continuous_burgersWeight c).mul (map_continuous h)).intervalIntegrable 0 x
  rw [intervalIntegral.integral_add hg hh, add_div]

theorem burgersInverseC1_smul {c : ℝ} (hc : 0 < c) (a : ℝ) (g : DecayingFunction) :
    burgersInverseC1 c hc (a • g) = a • burgersInverseC1 c hc g := by
  apply PhaseC1.ext_value
  apply ZeroAtInftyContinuousMap.ext
  intro x
  change burgersInverse c (a • g) x = a * burgersInverse c g x
  unfold burgersInverse
  change (∫ s in (0 : ℝ)..x, burgersWeight c s * (a * g s)) / burgersWeight c x = _
  simp_rw [show ∀ s, burgersWeight c s * (a * g s) = a * (burgersWeight c s * g s)
    from fun s => by ring]
  rw [intervalIntegral.integral_const_mul]
  ring

def burgersInverseL (c : ℝ) (hc : 0 < c) : DecayingFunction →L[ℝ] PhaseC1 := by
  let L : DecayingFunction →ₗ[ℝ] PhaseC1 :=
    { toFun := burgersInverseC1 c hc
      map_add' := burgersInverseC1_add hc
      map_smul' := burgersInverseC1_smul hc }
  exact LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (E := DecayingFunction) (F := PhaseC1)
    L (burgersInverseBound c) (norm_burgersInverseC1_le hc)

def burgersLinear (c : ℝ) (v : PhaseC1) : DecayingFunction :=
  v.slope + (2 * c) • tanhMultiplier c v.value

theorem norm_burgersLinear_le (c : ℝ) (v : PhaseC1) :
    ‖burgersLinear c v‖ ≤ (1 + 2 * |c|) * ‖v‖ := by
  calc
    ‖burgersLinear c v‖ ≤ ‖v.slope‖ + ‖(2 * c) • tanhMultiplier c v.value‖ := norm_add_le _ _
    _ = ‖v.slope‖ + 2 * |c| * ‖tanhMultiplier c v.value‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    _ ≤ ‖v‖ + 2 * |c| * ‖v‖ := by
      apply add_le_add v.norm_slope_le
      exact mul_le_mul_of_nonneg_left
        ((norm_tanhMultiplier_le c v.value).trans v.norm_value_le) (by positivity)
    _ = (1 + 2 * |c|) * ‖v‖ := by ring

def burgersLinearL (c : ℝ) : PhaseC1 →L[ℝ] DecayingFunction := by
  let L : PhaseC1 →ₗ[ℝ] DecayingFunction :=
    { toFun := burgersLinear c
      map_add' := by
       intro v w
       apply ZeroAtInftyContinuousMap.ext
       intro x
       change (v.slope x + w.slope x) + 2 * c *
         (Real.tanh (c * x) * (v.value x + w.value x)) =
         (v.slope x + 2 * c * (Real.tanh (c * x) * v.value x)) +
         (w.slope x + 2 * c * (Real.tanh (c * x) * w.value x))
       ring
      map_smul' := by
       intro a v
       apply ZeroAtInftyContinuousMap.ext
       intro x
       change a * v.slope x + 2 * c * (Real.tanh (c * x) * (a * v.value x)) =
         a * (v.slope x + 2 * c * (Real.tanh (c * x) * v.value x))
       ring }
  exact LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (E := PhaseC1) (F := DecayingFunction)
    L (1 + 2 * |c|) (norm_burgersLinear_le c)

theorem burgersLinear_inverse {c : ℝ} (hc : 0 < c) (g : DecayingFunction) :
    burgersLinearL c (burgersInverseL c hc g) = g := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  change (g x - 2 * c * (Real.tanh (c * x) * burgersInverse c g x)) +
    2 * c * (Real.tanh (c * x) * burgersInverse c g x) = g x
  ring

theorem burgersInverse_linear {c : ℝ} (hc : 0 < c) (v : PhaseC1) :
    burgersInverseL c hc (burgersLinearL c v) = v := by
  apply PhaseC1.ext_value
  apply ZeroAtInftyContinuousMap.ext
  intro x
  have h := burgersInverse_unique (map_continuous (burgersLinearL c v))
    (v := v.value) (c := c) (fun t => ?_) v.phase
  · exact (congrFun h x).symm
  convert v.hasDerivAt t using 1
  change (v.slope t + 2 * c * (Real.tanh (c * t) * v.value t)) -
    2 * c * Real.tanh (c * t) * v.value t = v.slope t
  ring

/-- The phase-fixed Burgers operator is an actual continuous linear isomorphism. -/
def burgersEquiv (c : ℝ) (hc : 0 < c) : PhaseC1 ≃L[ℝ] DecayingFunction :=
  ContinuousLinearEquiv.equivOfInverse (burgersLinearL c) (burgersInverseL c hc)
    (burgersInverse_linear hc) (burgersLinear_inverse hc)

/-- Completeness of the derivative graph follows from the verified isomorphism. -/
instance phaseC1CompleteSpace : CompleteSpace PhaseC1 := by
  let e := burgersEquiv 1 (by norm_num)
  exact (e.isUniformEmbedding.isUniformInducing.completeSpace_congr e.surjective).mpr
    inferInstance

end BGK

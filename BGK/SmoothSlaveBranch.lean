module

public import BGK.QuadraticSlaveContraction
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Smooth local branches for a small nonlinear slave equation -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter
open scoped Topology ContDiff

variable {E Z F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def slaveResidual (S : F →L[ℝ] Z) (N : E × Z → F) (b : F) (u : E × Z) : Z :=
  u.2 + S (b + N u)

theorem hasFDerivAt_slaveResidual (S : F →L[ℝ] Z) {N : E × Z → F} (b : F)
    {u : E × Z} (hN : DifferentiableAt ℝ N u) :
    HasFDerivAt (slaveResidual S N b)
      (ContinuousLinearMap.snd ℝ E Z + S.comp (fderiv ℝ N u)) u := by
  exact (ContinuousLinearMap.snd ℝ E Z).hasFDerivAt.add
    (S.hasFDerivAt.comp u (hN.hasFDerivAt.const_add b))

theorem contDiffAt_slaveResidual (S : F →L[ℝ] Z) {N : E × Z → F} (b : F)
    {u : E × Z} (hN : ContDiffAt ℝ ∞ N u) :
    ContDiffAt ℝ ∞ (slaveResidual S N b) u :=
  contDiffAt_snd.add (S.contDiff.contDiffAt.comp u (contDiffAt_const.add hN))

theorem slaveResidual_partial_eq (S : F →L[ℝ] Z) {N : E × Z → F} (b : F)
    {u : E × Z} (hN : DifferentiableAt ℝ N u) :
    (fderiv ℝ (slaveResidual S N b) u).comp (ContinuousLinearMap.inr ℝ E Z) =
      1 + S.comp ((fderiv ℝ N u).comp (ContinuousLinearMap.inr ℝ E Z)) := by
  rw [(hasFDerivAt_slaveResidual S b hN).fderiv]
  apply ContinuousLinearMap.ext
  intro z
  rfl

theorem slaveResidual_partial_isInvertible (S : F →L[ℝ] Z) {N : E × Z → F} (b : F)
    {u : E × Z} (hN : DifferentiableAt ℝ N u)
    (hsmall : ‖S‖ * ‖fderiv ℝ N u‖ < 1) :
    ((fderiv ℝ (slaveResidual S N b) u).comp (ContinuousLinearMap.inr ℝ E Z)).IsInvertible := by
  let K := S.comp ((fderiv ℝ N u).comp (ContinuousLinearMap.inr ℝ E Z))
  have hk : ‖K‖ < 1 := by
    have h₁ := ContinuousLinearMap.opNorm_comp_le S ((fderiv ℝ N u).comp (ContinuousLinearMap.inr ℝ E Z))
    have h₂ := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ N u) (ContinuousLinearMap.inr ℝ E Z)
    have h₂' : ‖(fderiv ℝ N u).comp (ContinuousLinearMap.inr ℝ E Z)‖ ≤ ‖fderiv ℝ N u‖ := by
      exact h₂.trans (by
        simpa only [mul_one] using (mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.norm_inr_le_one (𝕜 := ℝ) (E := E) (F := Z)) (norm_nonneg (fderiv ℝ N u))))
    exact (h₁.trans (mul_le_mul_of_nonneg_left h₂' (norm_nonneg S))).trans_lt hsmall
  have hu : IsUnit (1 + K) := by
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one
      (show ‖-K‖ < 1 by simpa only [norm_neg] using hk)
  obtain ⟨U, hU⟩ := hu
  rw [slaveResidual_partial_eq S b hN]
  exact ⟨ContinuousLinearEquiv.ofUnit U, hU⟩

/-- Smoothness follows from a proved small noncenter derivative. Invertibility
is established by the geometric-series unit, not imposed as a hypothesis. -/
theorem exists_smooth_slave_branch (S : F →L[ℝ] Z) {N : E × Z → F} (b : F)
    {α : E} {z : Z} (hN : ContDiffAt ℝ ∞ N (α, z))
    (hz : z = -S (b + N (α, z)))
    (hsmall : ‖S‖ * ‖fderiv ℝ N (α, z)‖ < 1) :
    ∃ σ : E → Z, σ α = z ∧ ContDiffAt ℝ ∞ σ α ∧
      (∀ᶠ v in 𝓝 α, σ v = -S (b + N (v, σ v))) ∧
      HasFDerivAt σ
        (-((fderiv ℝ (slaveResidual S N b) (α, z)).comp (ContinuousLinearMap.inr ℝ E Z)).inverse |>.comp
          ((fderiv ℝ (slaveResidual S N b) (α, z)).comp (ContinuousLinearMap.inl ℝ E Z))) α := by
  have hc := contDiffAt_slaveResidual S b hN
  have hi := slaveResidual_partial_isInvertible S b (hN.differentiableAt (by simp)) hsmall
  let σ := hc.implicitFunction (by simp) hi
  have hzero : slaveResidual S N b (α, z) = 0 := by
    change z + S (b + N (α, z)) = 0
    exact add_eq_zero_iff_eq_neg.mpr hz
  refine ⟨σ, hc.implicitFunction_apply_self (by simp) hi,
    hc.contDiffAt_implicitFunction (by simp) hi, ?_, ?_⟩
  · have he := hc.eventually_apply_implicitFunction (by simp) hi
    filter_upwards [he] with v hv
    change σ v + S (b + N (v, σ v)) = slaveResidual S N b (α, z) at hv
    rw [hzero, add_eq_zero_iff_eq_neg] at hv
    exact hv
  · exact (hc.hasStrictFDerivAt_implicitFunction (by simp) hi).hasFDerivAt

end BGK

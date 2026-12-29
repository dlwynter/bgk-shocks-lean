module

public import BGK.FluxPathEndpoints

/-! # The actual flux derivative preserves vanishing endpoint directions -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology BoundedContinuousFunction

def FluxZeroEnds (W : FluxPath) : Prop := PathZeroEnds W.1 ∧ NoncenterZeroEnds W.2

theorem FluxZeroEnds.limits {W : FluxPath} (hW : FluxZeroEnds W) :
    Tendsto (fun x => fluxEvaluationL x W) atBot (𝓝 0) ∧
    Tendsto (fun x => fluxEvaluationL x W) atTop (𝓝 0) :=
  ⟨hW.1.1.prodMk_nhds (hW.2.1.1.prodMk_nhds hW.2.2.1),
    hW.1.2.prodMk_nhds (hW.2.1.2.prodMk_nhds hW.2.2.2)⟩

/-- The pointwise chart derivative is uniformly bounded by the already
constructed path derivative, using constant paths as test directions. -/
theorem fderiv_fluxNaturalPath_point_bound {n : ℕ} {A : FluxPath} (hA : A ∈ FluxPathDomain)
    (W : FluxPath) (x : ℝ) :
    ‖fderiv ℝ (fluxNaturalPath n) A W x‖ ≤
      (‖fderiv ℝ (fluxNaturalPath n) A‖ * ‖constantFluxPathL‖) * ‖fluxEvaluationL x W‖ := by
  let V := constantFluxPathL (fluxEvaluationL x W)
  have he : fderiv ℝ (fluxNaturalPath n) A W x = fderiv ℝ (fluxNaturalPath n) A V x := by
    rw [fderiv_fluxNaturalPath_apply hA, fderiv_fluxNaturalPath_apply hA]
    rw [show V = constantFluxPath (fluxEvaluationL x W).1 (fluxEvaluationL x W).2.1
      (fluxEvaluationL x W).2.2 from constantFluxPathL_apply _, fluxEvaluationL_constant]
  rw [he]
  calc
    _ ≤ ‖fderiv ℝ (fluxNaturalPath n) A V‖ := (fderiv ℝ (fluxNaturalPath n) A V).norm_coe_le_norm x
    _ ≤ ‖fderiv ℝ (fluxNaturalPath n) A‖ * ‖V‖ := (fderiv ℝ (fluxNaturalPath n) A).le_opNorm _
    _ ≤ ‖fderiv ℝ (fluxNaturalPath n) A‖ * (‖constantFluxPathL‖ * ‖fluxEvaluationL x W‖) :=
      mul_le_mul_of_nonneg_left (constantFluxPathL.le_opNorm _)
        (norm_nonneg (fderiv ℝ (fluxNaturalPath n) A))
    _ = _ := (mul_assoc _ _ _).symm

theorem fderiv_fluxNaturalPath_zero_limit {n : ℕ} {A : FluxPath} (hA : A ∈ FluxPathDomain)
    (W : FluxPath) {l : Filter ℝ} (hW : Tendsto (fun x => fluxEvaluationL x W) l (𝓝 0)) :
    Tendsto (fderiv ℝ (fluxNaturalPath n) A W) l (𝓝 0) := by
  apply squeeze_zero_norm (a := fun x =>
    (‖fderiv ℝ (fluxNaturalPath n) A‖ * ‖constantFluxPathL‖) * ‖fluxEvaluationL x W‖)
  · exact fderiv_fluxNaturalPath_point_bound hA W
  · simpa only [norm_zero, mul_zero] using hW.norm.const_mul
      (‖fderiv ℝ (fluxNaturalPath n) A‖ * ‖constantFluxPathL‖)

theorem fderiv_fullFluxPathMomentOperator_zero_ends {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) {A : FluxPath} (hA : A ∈ FluxPathGaussianDomain n κ)
    (W : FluxPath) (hW : FluxZeroEnds W) (i : CollisionIndex n) :
    PathZeroEnds (fderiv ℝ (fullFluxPathMomentOperator κ hκ J) A W i) := by
  rw [fderiv_fullFluxPathMomentOperator hκ J hA]
  exact naturalMomentDerivative_zero_limits hκ (collisionMomentIndex i) (naturalPathInterior_valid hA.2)
    (fderiv ℝ (fluxNaturalPath n) A W)
    (fderiv_fluxNaturalPath_zero_limit hA.1 W hW.limits.1)
    (fderiv_fluxNaturalPath_zero_limit hA.1 W hW.limits.2)

theorem fderiv_fluxPathNonlinearRemainder_zero_ends {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) {A V : FluxPath}
    (hA : A ∈ FluxPathGaussianDomain n κ) (hV : A + V ∈ FluxPathGaussianDomain n κ)
    (W : FluxPath) (hW : FluxZeroEnds W) (i : CollisionIndex n) :
    PathZeroEnds (fderiv ℝ (fluxPathNonlinearRemainder κ hκ J A) V W i) := by
  rw [(hasFDerivAt_fluxPathNonlinearRemainder hκ J A hV).fderiv]
  exact (fderiv_fullFluxPathMomentOperator_zero_ends hκ J hV W hW i).sub
    (fderiv_fullFluxPathMomentOperator_zero_ends hκ J hA W hW i)

end BGK

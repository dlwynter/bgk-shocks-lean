module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-! # Calculus through a closed linear isometric embedding

This permits using checked bounded-path calculus for maps with values in
the complete closed subspace C₀, without assuming a projection onto C₀.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter
open scoped Topology ContDiff

universe u
variable {E F G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem hasFDerivAt_of_isometric_comp (j : F →ₗᵢ[ℝ] G) {f : E → F}
    {L : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt (fun y => j (f y)) (j.toContinuousLinearMap.comp L) x) :
    HasFDerivAt f L x := by
  rw [hasFDerivAt_iff_tendsto] at h ⊢
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    ← map_sub, j.norm_map] using h

theorem differentiableAt_of_isometric_comp (j : F →ₗᵢ[ℝ] G) {f : E → F} {x : E}
    (h : DifferentiableAt ℝ (fun y => j (f y)) x) : DifferentiableAt ℝ f x := by
  let S : Submodule ℝ G := LinearMap.range j.toLinearMap
  haveI : IsClosed (S : Set G) := j.isometry.isClosedEmbedding.isClosed_range
  let D := fderiv ℝ (fun y => j (f y)) x
  have hz : (fun y => S.mkQL (j (f y))) = (fun _ : E => (0 : G ⧸ S)) := by
    funext y
    exact (Submodule.Quotient.mk_eq_zero S).mpr ⟨f y, rfl⟩
  have hd := S.mkQL.hasFDerivAt.comp x h.hasFDerivAt
  have hzero : S.mkQL.comp D = 0 := by
    rw [show (S.mkQL ∘ fun y => j (f y)) = (fun _ : E => (0 : G ⧸ S)) from hz] at hd
    exact hd.unique (hasFDerivAt_const 0 x)
  have hr (v : E) : D v ∈ S := by
    apply (Submodule.Quotient.mk_eq_zero S).mp
    exact congrArg (fun L : E →L[ℝ] G ⧸ S => L v) hzero
  let L : E →L[ℝ] F := j.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (D.codRestrict S hr)
  have hL : j.toContinuousLinearMap.comp L = D := by
    ext v
    exact congrArg Subtype.val (j.equivRange.apply_symm_apply ⟨D v, hr v⟩)
  apply (hasFDerivAt_of_isometric_comp j (L := L) ?_).differentiableAt
  rw [hL]
  exact h.hasFDerivAt

theorem isometric_comp_fderiv (j : F →ₗᵢ[ℝ] G) {f : E → F} {x : E}
    (h : DifferentiableAt ℝ (fun y => j (f y)) x) :
    j.toContinuousLinearMap.comp (fderiv ℝ f x) = fderiv ℝ (fun y => j (f y)) x :=
  (j.toContinuousLinearMap.hasFDerivAt.comp x
    (differentiableAt_of_isometric_comp j h).hasFDerivAt).fderiv.symm

theorem contDiffOn_nat_of_isometric_comp (k : ℕ) (j : F →ₗᵢ[ℝ] G)
    {f : E → F} {s : Set E} (hs : IsOpen s)
    (h : ContDiffOn ℝ k (fun y => j (f y)) s) : ContDiffOn ℝ k f s := by
  induction k generalizing F G with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero] at h ⊢
    exact j.isometry.comp_continuousOn_iff.mp h
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hs] at h ⊢
    have hd (x : E) (hx : x ∈ s) : DifferentiableAt ℝ (fun y => j (f y)) x :=
      (h.1 x hx).differentiableAt (hs.mem_nhds hx)
    refine ⟨fun x hx => (differentiableAt_of_isometric_comp j (hd x hx)).differentiableWithinAt,
      by simp, ?_⟩
    apply ih (j.postcomp (E := E) (σ₁₂ := RingHom.id ℝ) (σ₁₃ := RingHom.id ℝ))
    apply h.2.2.congr
    intro x hx
    exact isometric_comp_fderiv j (hd x hx)

theorem contDiffOn_infty_of_isometric_comp (j : F →ₗᵢ[ℝ] G)
    {f : E → F} {s : Set E} (hs : IsOpen s)
    (h : ContDiffOn ℝ ∞ (fun y => j (f y)) s) : ContDiffOn ℝ ∞ f s := by
  apply contDiffOn_infty.mpr
  intro k
  exact contDiffOn_nat_of_isometric_comp k j hs (h.of_le (by simp))

end BGK

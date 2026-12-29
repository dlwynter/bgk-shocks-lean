module

public import BGK.GaussianTransportModulus
public import BGK.FluxPathCoordinates
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-! # Compactness of localized continuous-path operators -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter MeasureTheory Topology
open scoped BoundedContinuousFunction

def supportedScalarPaths (K : Set ℝ) : Submodule ℝ ScalarPath where
  carrier := {f | ∀ x, x ∉ K → f x = 0}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg x hx; simp [hf x hx, hg x hx]
  smul_mem' := by intro c f hf x hx; simp [hf x hx]

theorem isClosed_supportedScalarPaths (K : Set ℝ) : IsClosed (supportedScalarPaths K : Set ScalarPath) := by
  change IsClosed {f : ScalarPath | ∀ x, ∀ _ : x ∉ K, f x = 0}
  simp only [setOf_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_eq (BoundedContinuousFunction.evalCLM ℝ x).continuous continuous_const

def restrictScalarPathL (K : Set ℝ) : ScalarPath →L[ℝ] (K →ᵇ ℝ) :=
  BoundedContinuousFunction.compContinuousCLM ℝ ℝ ⟨Subtype.val, continuous_subtype_val⟩

def supportedScalarRestriction (K : Set ℝ) : supportedScalarPaths K →ₗᵢ[ℝ] (K →ᵇ ℝ) where
  toLinearMap := ((restrictScalarPathL K).comp (supportedScalarPaths K).subtypeL).toLinearMap
  norm_map' f := by
    apply le_antisymm
    · exact BoundedContinuousFunction.norm_compContinuous_le _ _
    · apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
      intro x
      by_cases hx : x ∈ K
      · exact ((restrictScalarPathL K) f).norm_coe_le_norm ⟨x, hx⟩
      · change ‖(f : ScalarPath) x‖ ≤ _
        rw [f.property x hx, norm_zero]
        exact norm_nonneg _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bounded path operator with common compact output support and
unit-ball equicontinuity is compact in the global uniform norm. -/
theorem isCompactOperator_of_supported_equicontinuous (T : E →L[ℝ] ScalarPath)
    (K : Set ℝ) (hK : IsCompact K) (hsupport : ∀ w x, x ∉ K → T w x = 0)
    (heq : Equicontinuous (fun w : {w : E // ‖w‖ ≤ 1} => (T w : ℝ → ℝ))) :
    IsCompactOperator T := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let R := (restrictScalarPathL K).comp T
  let f : {w : E // ‖w‖ ≤ 1} → (K →ᵇ ℝ) := fun w => R w
  have heqK : Equicontinuous (fun w : {w : E // ‖w‖ ≤ 1} => (f w : K → ℝ)) := by
    intro x s hs
    exact (continuous_subtype_val.tendsto x).eventually (heq x s hs)
  have heq' : Equicontinuous (fun g : range f => (g.val : K → ℝ)) := by
    convert heqK.comp (fun g : range f => g.property.choose) using 1
    funext g x
    exact congrArg (fun z : K →ᵇ ℝ => z x) g.property.choose_spec.symm
  have hcompact : IsCompact (closure (range f)) := by
    apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 ‖R‖) (isCompact_closedBall _ _) (range f)
    · rintro g x ⟨w, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact ((R w).norm_coe_le_norm x).trans ((R.le_opNorm w).trans
        ((mul_le_mul_of_nonneg_left w.property (norm_nonneg R)).trans_eq (mul_one _)))
    · exact heq'
  have hR : IsCompactOperator R := by
    apply (isCompactOperator_iff_image_closedBall_subset_compact R.toLinearMap zero_lt_one).mpr
    refine ⟨closure (range f), hcompact, ?_⟩
    rintro g ⟨w, hw, rfl⟩
    apply subset_closure
    exact ⟨⟨w, by simpa only [Metric.mem_closedBall, dist_zero_right] using hw⟩, rfl⟩
  let Q := supportedScalarPaths K
  let S : E →L[ℝ] Q := T.codRestrict Q (fun w => hsupport w)
  letI : CompleteSpace Q := (isClosed_supportedScalarPaths K).completeSpace_coe
  let j := supportedScalarRestriction K
  have hjS : IsCompactOperator (j.toContinuousLinearMap.comp S) := hR
  obtain ⟨C, hC, hSC⟩ := hjS
  have hS : IsCompactOperator S :=
    ⟨j ⁻¹' C, j.isometry.isClosedEmbedding.isCompact_preimage hC, hSC⟩
  exact hS.clm_comp Q.subtypeL

end BGK

module

public import BGK.PathTranslation
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.Order.Compact

/-! # The closed space of paths vanishing at both spatial ends -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology BoundedContinuousFunction ZeroAtInfty

variable {E : Type*} [NormedAddCommGroup E]

def PathZeroEnds (f : ℝ →ᵇ E) : Prop :=
  Tendsto f atBot (𝓝 0) ∧ Tendsto f atTop (𝓝 0)

theorem pathZeroEnds_iff_cocompact {f : ℝ →ᵇ E} :
    PathZeroEnds f ↔ Tendsto f (cocompact ℝ) (𝓝 0) := by
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  rfl

theorem isClosed_pathZeroEnds : IsClosed {f : ℝ →ᵇ E | PathZeroEnds f} := by
  have he : {f : ℝ →ᵇ E | PathZeroEnds f} = Set.range (ZeroAtInftyContinuousMap.toBCF : C₀(ℝ, E) → ℝ →ᵇ E) := by
    ext f
    constructor
    · intro hf
      exact ⟨⟨f.toContinuousMap, pathZeroEnds_iff_cocompact.mp hf⟩, rfl⟩
    · rintro ⟨g, rfl⟩
      exact pathZeroEnds_iff_cocompact.mpr (zero_at_infty g)
  rw [he]
  exact ZeroAtInftyContinuousMap.isClosed_range_toBCF

@[simp] theorem pathZeroEnds_zero : PathZeroEnds (0 : ℝ →ᵇ E) := ⟨tendsto_const_nhds, tendsto_const_nhds⟩

theorem PathZeroEnds.add {f g : ℝ →ᵇ E} (hf : PathZeroEnds f) (hg : PathZeroEnds g) : PathZeroEnds (f + g) := by
  exact ⟨by simpa only [FunLike.coe_add, Pi.add_def, zero_add] using hf.1.add hg.1,
    by simpa only [FunLike.coe_add, Pi.add_def, zero_add] using hf.2.add hg.2⟩

theorem PathZeroEnds.sub {f g : ℝ →ᵇ E} (hf : PathZeroEnds f) (hg : PathZeroEnds g) : PathZeroEnds (f - g) := by
  exact ⟨by simpa only [FunLike.coe_sub, Pi.sub_def, sub_self] using hf.1.sub hg.1,
    by simpa only [FunLike.coe_sub, Pi.sub_def, sub_self] using hf.2.sub hg.2⟩

theorem PathZeroEnds.smul [NormedSpace ℝ E] {f : ℝ →ᵇ E} (hf : PathZeroEnds f) (c : ℝ) : PathZeroEnds (c • f) := by
  exact ⟨by simpa only [FunLike.coe_smul, Pi.smul_def, smul_zero] using hf.1.const_smul c,
    by simpa only [FunLike.coe_smul, Pi.smul_def, smul_zero] using hf.2.const_smul c⟩

theorem PathZeroEnds.uniformContinuous {f : ℝ →ᵇ E} (hf : PathZeroEnds f) : UniformContinuous f :=
  f.continuous.uniformContinuous_of_tendsto_cocompact (pathZeroEnds_iff_cocompact.mp hf)

end BGK

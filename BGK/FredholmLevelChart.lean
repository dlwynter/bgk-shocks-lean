module

public import BGK.FredholmParameterReduction

/-! # Smooth local charts for the actual finite-dimensional BGK reduction -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter
open scoped Topology ZeroAtInfty

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A surjective Fredholm level has smooth local coordinates in its actual
finite-dimensional derivative kernel. This is a local chart of the level
equation, not an assumption of a pre-existing reduced manifold. -/
theorem exists_smooth_fredholm_level_chart {f : E → F} {a : E} {T : E →L[ℝ] F}
    (hc : ContDiffAt ℝ 2 f a) (hd : HasFDerivAt f T a)
    (hF : T.IsFredholm) (hs : Function.Surjective T) :
    ∃ e : OpenPartialHomeomorph E (F × T.ker),
      a ∈ e.source ∧ e a = (f a, 0) ∧ (∀ x, (e x).1 = f x) ∧
      ContDiffAt ℝ 2 e.symm (f a, 0) ∧
      (∀ x ∈ e.source, f x = f a ↔
        ∃ y : T.ker, (f a, y) ∈ e.target ∧ e.symm (f a, y) = x) := by
  let hf := hc.hasStrictFDerivAt' hd (by norm_num)
  let hk := hF.closedComplemented_ker
  let hr : T.range = ⊤ := LinearMap.range_eq_top.mpr hs
  let φ : ImplicitFunctionData ℝ E F T.ker :=
    { leftFun := f
      leftDeriv := T
      rightFun := fun x => Classical.choose hk (x - a)
      rightDeriv := Classical.choose hk
      pt := a
      hasStrictFDerivAt_leftFun := hf
      hasStrictFDerivAt_rightFun :=
        (Classical.choose hk).hasStrictFDerivAt.comp a ((hasStrictFDerivAt_id a).sub_const a)
      range_leftDeriv := hr
      range_rightDeriv := LinearMap.range_eq_of_proj (Classical.choose_spec hk)
      isCompl_ker := LinearMap.isCompl_of_proj (Classical.choose_spec hk) }
  let e := φ.toOpenPartialHomeomorph
  have hea : e a = (f a, 0) := by
    change φ.toOpenPartialHomeomorph a = _
    rw [φ.toOpenPartialHomeomorph_apply]
    simp [φ]
  have hfste (x : E) : (e x).1 = f x := by
    exact congrArg Prod.fst (φ.toOpenPartialHomeomorph_apply x)
  have hc' := φ.contDiffAt_implicitFunction
    (show ContDiffAt ℝ 2 φ.leftFun φ.pt from hc)
    (show ContDiffAt ℝ 2 φ.rightFun φ.pt from
      (Classical.choose hk).contDiff.contDiffAt.comp a (contDiffAt_id.sub contDiffAt_const))
    (by norm_num)
  have hc'' : ContDiffAt ℝ 2 e.symm (f a, 0) := by
    have hfun : φ.implicitFunction.uncurry = e.symm :=
      funext fun p => φ.implicitFunction_apply
    have hpt : φ.prodFun φ.pt = (f a, 0) := by simp [φ]
    rwa [hfun, hpt] at hc'
  refine ⟨e, φ.pt_mem_toOpenPartialHomeomorph_source, hea, hfste, hc'', ?_⟩
  intro x hx
  constructor
  · intro heq
    refine ⟨(e x).2, ?_, ?_⟩
    · simpa only [← heq, ← hfste x, Prod.mk.eta] using e.map_source hx
    · simpa only [← heq, ← hfste x, Prod.mk.eta] using e.left_inv hx
  · rintro ⟨y, hy, rfl⟩
    rw [← hfste, e.right_inv hy]

/-- At every physical point where the common cokernel space complements the
fibre range, the actual quotient moment equation has a smooth level chart
whose coordinate dimension is `dim V + 1`. -/
theorem exists_borderedBGK_reduction_chart {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n)
    (V : Submodule ℝ (ConservativeDeviation × ℝ)) [FiniteDimensional ℝ V]
    (h : (borderedBGKDerivative n z).range ⊔ V = ⊤) :
    letI : IsClosed (V : Set (ConservativeDeviation × ℝ)) := V.closed_of_finiteDimensional
    let T := V.mkQL.comp (fderiv ℝ (borderedBGKMap n) z)
    FiniteDimensional ℝ T.ker ∧ Module.finrank ℝ T.ker = Module.finrank ℝ V + 1 ∧
      ∃ e : OpenPartialHomeomorph (ℝ × ConservativeDeviation)
          (((ConservativeDeviation × ℝ) ⧸ V) × T.ker),
        z ∈ e.source ∧ e z = (V.mkQL (borderedBGKMap n z), 0) ∧
        (∀ x, (e x).1 = V.mkQL (borderedBGKMap n x)) ∧
        ContDiffAt ℝ 2 e.symm (V.mkQL (borderedBGKMap n z), 0) ∧
        (∀ x ∈ e.source, V.mkQL (borderedBGKMap n x) = V.mkQL (borderedBGKMap n z) ↔
          ∃ y : T.ker, (V.mkQL (borderedBGKMap n z), y) ∈ e.target ∧
            e.symm (V.mkQL (borderedBGKMap n z), y) = x) := by
  letI : IsClosed (V : Set (ConservativeDeviation × ℝ)) := V.closed_of_finiteDimensional
  obtain ⟨hF, hs, hdim⟩ := borderedBGK_total_quotient_reduction hz V h
  refine ⟨hF.finite_ker, hdim, ?_⟩
  have hc0 : ContDiffAt ℝ 2 (borderedBGKMap n) z :=
    (contDiffAt_borderedBGKMap hz).of_le (by simp)
  let q : (ConservativeDeviation × ℝ) →L[ℝ] ((ConservativeDeviation × ℝ) ⧸ V) := V.mkQL
  have hq : ContDiff ℝ 2 q := ContinuousLinearMap.contDiff
    (𝕜 := ℝ) (E := ConservativeDeviation × ℝ)
    (F := (ConservativeDeviation × ℝ) ⧸ V) (n := 2) q
  have hc : ContDiffAt ℝ 2 (fun x => V.mkQL (borderedBGKMap n x)) z :=
    hq.contDiffAt.comp z hc0
  have hd : HasFDerivAt (fun x => V.mkQL (borderedBGKMap n x))
      (V.mkQL.comp (fderiv ℝ (borderedBGKMap n) z)) z :=
    q.hasFDerivAt.comp z
      ((contDiffAt_borderedBGKMap hz).differentiableAt (by simp)).hasFDerivAt
  exact exists_smooth_fredholm_level_chart hc hd hF hs

end BGK

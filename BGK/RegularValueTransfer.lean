module

public import BGK.FredholmLevelChart
public import BGK.SardRegularValues

/-! # Transfer of reduced regular values to the actual full derivative -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter
open scoped Topology ZeroAtInfty

variable {E F K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- The quotient direction and regular tangent direction together span the
entire target. No invertibility of the original fibre derivative is needed. -/
theorem surjective_of_quotient_and_reduced (T : E →L[ℝ] F) (R : K →L[ℝ] E)
    (V : Submodule ℝ F) (P : F →L[ℝ] V) (hP : ∀ v : V, P v = v)
    (hq : Function.Surjective (V.mkQL.comp T))
    (hlevel : (V.mkQL.comp T).comp R = 0)
    (hred : Function.Surjective (P.comp (T.comp R))) : Function.Surjective T := by
  intro y
  obtain ⟨x, hx⟩ := hq (V.mkQL y)
  have hv : y - T x ∈ V := by
    apply (Submodule.Quotient.mk_eq_zero V).mp
    change V.mkQL (y - T x) = 0
    rw [map_sub]
    change V.mkQL (T x) = V.mkQL y at hx
    rw [hx, sub_self]
  obtain ⟨k, hk⟩ := hred ⟨y - T x, hv⟩
  have hTk : T (R k) ∈ V := by
    apply (Submodule.Quotient.mk_eq_zero V).mp
    exact congrArg (fun L : K →L[ℝ] (F ⧸ V) => L k) hlevel
  have he : T (R k) = y - T x := by
    have hp := hP ⟨T (R k), hTk⟩
    change P (T (R k)) = ⟨y - T x, hv⟩ at hk
    exact congrArg Subtype.val (hp.symm.trans hk)
  refine ⟨x + R k, ?_⟩
  rw [map_add, he, add_sub_cancel]

/-- A regular value in smooth coordinates of the quotient level is a
regular value of the full map, once the quotient derivative is onto. -/
theorem full_surjective_of_regular_level_chart {f : E → F} {g : K → E} {k : K}
    {T : E →L[ℝ] F} {R : K →L[ℝ] E}
    (hf : HasFDerivAt f T (g k)) (hg : HasFDerivAt g R k)
    (V : Submodule ℝ F) [FiniteDimensional ℝ V]
    (P : F →L[ℝ] V) (hP : ∀ v : V, P v = v)
    (hq : Function.Surjective (V.mkQL.comp T))
    (hlevel : (fun u => V.mkQL (f (g u))) =ᶠ[𝓝 k] 0)
    (hred : Function.Surjective (fderiv ℝ (fun u => P (f (g u))) k)) :
    Function.Surjective T := by
  letI : IsClosed (V : Set F) := V.closed_of_finiteDimensional
  let q : F →L[ℝ] (F ⧸ V) := V.mkQL
  have hfg := hf.comp k hg
  have hqfg : HasFDerivAt (fun u => q (f (g u))) (q.comp (T.comp R)) k :=
    q.hasFDerivAt.comp k hfg
  have hqzero : q.comp (T.comp R) = 0 := by
    have he := hlevel.fderiv_eq (𝕜 := ℝ)
    rw [hqfg.fderiv, fderiv_zero] at he
    exact he
  have hpfg : HasFDerivAt (fun u => P (f (g u))) (P.comp (T.comp R)) k :=
    P.hasFDerivAt.comp k hfg
  apply surjective_of_quotient_and_reduced T R V P hP hq
  · simpa only [ContinuousLinearMap.comp_assoc] using hqzero
  · rwa [hpfg.fderiv] at hred

/-- Actual BGK instantiation of the regular-value transfer: the quotient
surjectivity is supplied by the proved common-cokernel construction. -/
theorem borderedBGK_surjective_of_regular_reduced_chart
    {n : ℕ} {g : K → (ℝ × ConservativeDeviation)} {k : K}
    (hz : g k ∈ ConservativeContinuationDomain n)
    {R : K →L[ℝ] (ℝ × ConservativeDeviation)} (hg : HasFDerivAt g R k)
    (V : Submodule ℝ (ConservativeDeviation × ℝ)) [FiniteDimensional ℝ V]
    (hV : (borderedBGKDerivative n (g k)).range ⊔ V = ⊤)
    (P : (ConservativeDeviation × ℝ) →L[ℝ] V) (hP : ∀ v : V, P v = v)
    (hlevel : (fun u => V.mkQL (borderedBGKMap n (g u))) =ᶠ[𝓝 k] 0)
    (hred : Function.Surjective (fderiv ℝ (fun u => P (borderedBGKMap n (g u))) k)) :
    Function.Surjective (fderiv ℝ (borderedBGKMap n) (g k)) :=
  full_surjective_of_regular_level_chart
    ((contDiffAt_borderedBGKMap hz).differentiableAt (by simp)).hasFDerivAt hg V P hP
    (borderedBGK_total_quotient_reduction hz V hV).2.1 hlevel hred

end BGK

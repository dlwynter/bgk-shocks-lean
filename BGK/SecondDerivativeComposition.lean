module

public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Local second derivative bounds from mathlib's composition calculus -/

@[expose] public noncomputable section
namespace BGK
open Filter
open scoped Topology ContDiff

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

local instance : NormedAddCommGroup (F →L[ℝ] G) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
local instance : NormedSpace ℝ (F →L[ℝ] G) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
local instance : NormedAddCommGroup (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
local instance : NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)

theorem fderiv_fderiv_comp_apply {f : E → F} {g : F → G} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g (f x)) (u v : E) :
    fderiv ℝ (fderiv ℝ (g ∘ f)) x u v =
      fderiv ℝ g (f x) (fderiv ℝ (fderiv ℝ f) x u v) +
        fderiv ℝ (fderiv ℝ g) (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) := by
  have hf₁ := hf.differentiableAt (by norm_num)
  have hDf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDg := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he : fderiv ℝ (g ∘ f) =ᶠ[𝓝 x] fun y => (fderiv ℝ g (f y)).comp (fderiv ℝ f y) := by
    have hfn := (hf.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)).eventually (by norm_num)
    have hgn := hf₁.continuousAt.eventually
      ((hg.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)).eventually (by norm_num))
    filter_upwards [hfn, hgn] with y hy hgy
    exact fderiv_comp y (hgy.differentiableAt (by norm_num)) (hy.differentiableAt (by norm_num))
  have hd := ((hDg.hasFDerivAt.comp x hf₁.hasFDerivAt).clm_comp hDf.hasFDerivAt).congr_of_eventuallyEq he
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, add_apply, Function.comp_apply]

/-- Sharp local bound keeping the separate first and second derivatives
of the inner map. This is the form needed for quadratic amplitude scaling. -/
theorem norm_fderiv_fderiv_comp_le {f : E → F} {g : F → G} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g (f x)) :
    ‖fderiv ℝ (fderiv ℝ (g ∘ f)) x‖ ≤
      ‖fderiv ℝ g (f x)‖ * ‖fderiv ℝ (fderiv ℝ f) x‖ +
        ‖fderiv ℝ (fderiv ℝ g) (f x)‖ * ‖fderiv ℝ f x‖ ^ 2 := by
  let A := fderiv ℝ f x
  let B := fderiv ℝ (fderiv ℝ f) x
  let C := fderiv ℝ g (f x)
  let D := fderiv ℝ (fderiv ℝ g) (f x)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [fderiv_fderiv_comp_apply hf hg]
  have hb : ‖C (B u v)‖ ≤ ‖C‖ * ‖B‖ * ‖u‖ * ‖v‖ := by
    calc
      _ ≤ ‖C‖ * (‖B u‖ * ‖v‖) := (C.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((B u).le_opNorm v) (norm_nonneg C))
      _ ≤ ‖C‖ * (‖B‖ * ‖u‖ * ‖v‖) := by gcongr; exact B.le_opNorm u
      _ = _ := by ring
  have hd : ‖D (A u) (A v)‖ ≤ ‖D‖ * ‖A‖ ^ 2 * ‖u‖ * ‖v‖ := by
    calc
      _ ≤ ‖D‖ * ‖A u‖ * ‖A v‖ :=
        ((D _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (D.le_opNorm _) (norm_nonneg _))
      _ ≤ ‖D‖ * (‖A‖ * ‖u‖) * (‖A‖ * ‖v‖) := by gcongr <;> apply A.le_opNorm
      _ = _ := by ring
  calc
    _ ≤ ‖C (B u v)‖ + ‖D (A u) (A v)‖ := norm_add_le _ _
    _ ≤ ‖C‖ * ‖B‖ * ‖u‖ * ‖v‖ + ‖D‖ * ‖A‖ ^ 2 * ‖u‖ * ‖v‖ := add_le_add hb hd
    _ = _ := by dsimp only [A, B, C, D]; ring

theorem norm_second_postcomp_clm_le {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (L : F →L[ℝ] G) :
    ‖fderiv ℝ (fderiv ℝ (L ∘ f)) x‖ ≤ ‖L‖ * ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  have he : fderiv ℝ L = fun _ => L := funext fun y => L.fderiv
  simpa only [he, fderiv_const_apply, norm_zero, zero_mul, add_zero] using
    norm_fderiv_fderiv_comp_le hf L.contDiff.contDiffAt

theorem norm_second_precomp_clm_le (T : E →L[ℝ] F) {g : F → G} {x : E}
    (hg : ContDiffAt ℝ 2 g (T x)) :
    ‖fderiv ℝ (fderiv ℝ (g ∘ T)) x‖ ≤ ‖fderiv ℝ (fderiv ℝ g) (T x)‖ * ‖T‖ ^ 2 := by
  have he : fderiv ℝ T = fun _ => T := funext fun y => T.fderiv
  simpa only [he, fderiv_const_apply, norm_zero, mul_zero, zero_add] using
    norm_fderiv_fderiv_comp_le T.contDiff.contDiffAt hg

end BGK

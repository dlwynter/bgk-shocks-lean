module

public import BGK.WeightedInverseEstimates
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Classical frequency derivatives as tempered-distribution derivatives

This bridge uses only actual `L²` integrability and actual classical
derivatives. Integration by parts is justified by Hölder against Schwartz
test functions; no decay or boundary identity is assumed separately.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open LineDeriv Laplacian
open scoped Topology ENNReal

def l2FrequencyDistribution (f : ℝ → ℂ) (hf : MemLp f 2 volume) : TemperedDistribution ℝ ℂ :=
  (hf.toLp f : TemperedDistribution ℝ ℂ)

theorem l2FrequencyDistribution_apply (f : ℝ → ℂ) (hf : MemLp f 2 volume)
    (φ : SchwartzMap ℝ ℂ) :
    l2FrequencyDistribution f hf φ = ∫ x : ℝ, φ x * f x := by
  change (hf.toLp f : TemperedDistribution ℝ ℂ) φ = _
  rw [Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp only [hx, smul_eq_mul]

theorem l2FrequencyDistribution_deriv {f f' : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hf' : MemLp f' 2 volume)
    (hd : ∀ x, HasDerivAt f (f' x) x) :
    TemperedDistribution.derivCLM ℂ (l2FrequencyDistribution f hf) =
      l2FrequencyDistribution f' hf' := by
  ext φ
  rw [TemperedDistribution.derivCLM_apply_apply, l2FrequencyDistribution_apply,
    l2FrequencyDistribution_apply]
  simp only [neg_apply, SchwartzMap.derivCLM_apply, neg_mul, integral_neg]
  have hφd : MemLp (fun x => deriv φ x) 2 (volume : Measure ℝ) := by
    exact ((SchwartzMap.derivCLM ℂ ℂ φ).memLp 2 volume).ae_eq
      (Eventually.of_forall fun x => by simp only [SchwartzMap.derivCLM_apply])
  exact (integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => φ.hasDerivAt x) (fun x _ => hd x)
    ((φ.memLp 2).integrable_mul hf') (hφd.integrable_mul hf)
    ((φ.memLp 2).integrable_mul hf)).symm

theorem l2FrequencyDistribution_iterated_deriv (f : ℕ → ℝ → ℂ)
    (hf : ∀ q, MemLp (f q) 2 volume)
    (hd : ∀ q x, HasDerivAt (f q) (f (q + 1) x) x) (q : ℕ) :
    (TemperedDistribution.derivCLM ℂ)^[q] (l2FrequencyDistribution (f 0) (hf 0)) =
      l2FrequencyDistribution (f q) (hf q) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Function.iterate_succ_apply', ih]
    exact l2FrequencyDistribution_deriv (hf q) (hf (q + 1)) (hd q)

theorem schwartz_lineDeriv_one_eq_deriv (φ : SchwartzMap ℝ ℂ) :
    ∂_{(1 : ℝ)} φ = SchwartzMap.derivCLM ℂ ℂ φ := by
  ext x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.derivCLM_apply]
  rfl

theorem tempered_lineDeriv_one_eq_deriv (T : TemperedDistribution ℝ ℂ) :
    ∂_{(1 : ℝ)} T = TemperedDistribution.derivCLM ℂ T := by
  ext φ
  rw [TemperedDistribution.lineDerivOp_apply_apply, TemperedDistribution.derivCLM_apply_apply,
    schwartz_lineDeriv_one_eq_deriv]

theorem tempered_real_laplacian_eq_deriv_twice (T : TemperedDistribution ℝ ℂ) :
    Δ T = TemperedDistribution.derivCLM ℂ (TemperedDistribution.derivCLM ℂ T) := by
  let b : OrthonormalBasis Unit ℝ ℝ :=
    FiniteDimensional.orthonormalBasisSingleton Unit ℝ (by simp) 1 (by simp)
  rw [TemperedDistribution.laplacian_eq_sum b]
  simp only [b, FiniteDimensional.orthonormalBasisSingleton_apply, Fintype.sum_unique,
    tempered_lineDeriv_one_eq_deriv]

theorem l2FrequencyDistribution_laplacian {f f' f'' : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hf' : MemLp f' 2 volume) (hf'' : MemLp f'' 2 volume)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hd' : ∀ x, HasDerivAt f' (f'' x) x) :
    Δ (l2FrequencyDistribution f hf) = l2FrequencyDistribution f'' hf'' := by
  rw [tempered_real_laplacian_eq_deriv_twice, l2FrequencyDistribution_deriv hf hf' hd,
    l2FrequencyDistribution_deriv hf' hf'' hd']

end BGK

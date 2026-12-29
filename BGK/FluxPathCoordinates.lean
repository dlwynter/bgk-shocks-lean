module

public import BGK.NaturalCoordinates
public import BGK.WeakShockChart
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The physical and conservative flux charts on bounded path spaces

The reciprocal is the inverse in the Banach algebra of bounded continuous
real paths. A positive pointwise floor supplies the inverse and its bound.
Thus these are smooth Banach-space coordinate maps, not merely pointwise
smooth formulas.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction

abbrev ScalarPath := ℝ →ᵇ ℝ
abbrev FluxPath := ScalarPath × (ScalarPath × ScalarPath)

def PositiveScalarPaths : Set ScalarPath := {f | ∃ c > 0, ∀ x, c ≤ f x}

theorem positiveScalarPath_pos {f : ScalarPath} (hf : f ∈ PositiveScalarPaths) (x : ℝ) : 0 < f x := by
  obtain ⟨c, hc, hf⟩ := hf
  exact hc.trans_le (hf x)

theorem isOpen_positiveScalarPaths : IsOpen PositiveScalarPaths := by
  rw [Metric.isOpen_iff]
  rintro f ⟨c, hc, hf⟩
  refine ⟨c / 2, by positivity, fun g hg => ⟨c / 2, by positivity, fun x => ?_⟩⟩
  have hd : ‖g - f‖ < c / 2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hg
  have hb : |g x - f x| ≤ ‖g - f‖ := (g - f).norm_coe_le_norm x
  linarith [neg_abs_le (g x - f x), hf x]

def positivePathReciprocal (f : ScalarPath) {c : ℝ} (hc : 0 < c) (hf : ∀ x, c ≤ f x) : ScalarPath :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (f x)⁻¹)
    (f.continuous.inv₀ (fun x => (hc.trans_le (hf x)).ne')) c⁻¹ (fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hc.trans_le (hf x)))]
      exact inv_anti₀ hc (hf x))

theorem positivePathReciprocal_apply (f : ScalarPath) {c : ℝ} (hc : 0 < c)
    (hf : ∀ x, c ≤ f x) (x : ℝ) : positivePathReciprocal f hc hf x = (f x)⁻¹ := rfl

def positivePathUnit (f : ScalarPath) {c : ℝ} (hc : 0 < c) (hf : ∀ x, c ≤ f x) : ScalarPathˣ where
  val := f
  inv := positivePathReciprocal f hc hf
  val_inv := by ext x; exact mul_inv_cancel₀ (hc.trans_le (hf x)).ne'
  inv_val := by ext x; exact inv_mul_cancel₀ (hc.trans_le (hf x)).ne'

theorem positiveScalarPath_isUnit {f : ScalarPath} (hf : f ∈ PositiveScalarPaths) : IsUnit f := by
  obtain ⟨c, hc, hf⟩ := hf
  exact ⟨positivePathUnit f hc hf, rfl⟩

theorem pathInverse_apply {f : ScalarPath} (hf : f ∈ PositiveScalarPaths) (x : ℝ) :
    Ring.inverse f x = (f x)⁻¹ := by
  obtain ⟨c, hc, hf⟩ := hf
  have he : Ring.inverse f = positivePathReciprocal f hc hf := Ring.inverse_unit (positivePathUnit f hc hf)
  rw [he]
  rfl

theorem pathInverse_norm_le {f : ScalarPath} {c : ℝ} (hc : 0 < c) (hf : ∀ x, c ≤ f x) :
    ‖Ring.inverse f‖ ≤ c⁻¹ := by
  apply (BoundedContinuousFunction.norm_le (inv_nonneg.mpr hc.le)).mpr
  intro x
  rw [Real.norm_eq_abs, pathInverse_apply ⟨c, hc, hf⟩, abs_of_pos (inv_pos.mpr (hc.trans_le (hf x)))]
  exact inv_anti₀ hc (hf x)

theorem contDiffAt_pathInverse {f : ScalarPath} (hf : f ∈ PositiveScalarPaths) :
    ContDiffAt ℝ ∞ (Ring.inverse : ScalarPath → ScalarPath) f := by
  obtain ⟨c, hc, hf⟩ := hf
  exact contDiffAt_ringInverse ℝ (positivePathUnit f hc hf)

theorem contDiffOn_pathInverse : ContDiffOn ℝ ∞ (Ring.inverse : ScalarPath → ScalarPath) PositiveScalarPaths :=
  fun _ hf => (contDiffAt_pathInverse hf).contDiffWithinAt

def fluxTemperaturePath (A : FluxPath) : ScalarPath := A.2.2 * A.1 - A.2.1 ^ 2 * A.1 ^ 2

def FluxPathDomain : Set FluxPath := {A | A.1 ∈ PositiveScalarPaths ∧ fluxTemperaturePath A ∈ PositiveScalarPaths}

theorem contDiff_fluxTemperaturePath : ContDiff ℝ ∞ fluxTemperaturePath := by
  unfold fluxTemperaturePath
  fun_prop

theorem isOpen_fluxPathDomain : IsOpen FluxPathDomain :=
  (isOpen_positiveScalarPaths.preimage continuous_fst).inter
    (isOpen_positiveScalarPaths.preimage contDiff_fluxTemperaturePath.continuous)

def fluxPhysicalPath (A : FluxPath) : FluxPath :=
  (Ring.inverse A.1, (A.2.1 * A.1, fluxTemperaturePath A))

def fluxConservativePath (d : ℝ) (A : FluxPath) : FluxPath :=
  (Ring.inverse A.1, (A.2.1, (1 / 2 : ℝ) • (d • A.2.2 - (d - 1) • (A.2.1 ^ 2 * A.1))))

def conservativeFluxPath (d : ℝ) (U : FluxPath) : FluxPath :=
  (Ring.inverse U.1, (U.2.1, (1 / d : ℝ) •
    ((2 : ℝ) • U.2.2 + (d - 1) • (U.2.1 ^ 2 * Ring.inverse U.1))))

theorem contDiffAt_conservativeFluxPath (d : ℝ) {U : FluxPath} (hU : U.1 ∈ PositiveScalarPaths) :
    ContDiffAt ℝ ∞ (conservativeFluxPath d) U := by
  have hInv := (contDiffAt_pathInverse hU).comp U contDiffAt_fst
  unfold conservativeFluxPath
  fun_prop

theorem conservativeFluxPath_left_inverse {d : ℝ} (hd : d ≠ 0) {A : FluxPath}
    (hA : A.1 ∈ PositiveScalarPaths) :
    conservativeFluxPath d (fluxConservativePath d A) = A := by
  unfold conservativeFluxPath fluxConservativePath
  rw [Ring.inverse_inverse (positiveScalarPath_isUnit hA)]
  ext x <;> simp only [smul_apply, sub_apply, add_apply, mul_apply, pow_apply, smul_eq_mul]
  field_simp
  ring

theorem conservativeFluxPath_right_inverse {d : ℝ} (hd : d ≠ 0) {U : FluxPath}
    (hU : U.1 ∈ PositiveScalarPaths) :
    fluxConservativePath d (conservativeFluxPath d U) = U := by
  unfold conservativeFluxPath fluxConservativePath
  rw [Ring.inverse_inverse (positiveScalarPath_isUnit hU)]
  ext x <;> simp only [smul_apply, sub_apply, add_apply, mul_apply, pow_apply, smul_eq_mul]
  field_simp
  ring

theorem contDiffAt_fluxPhysicalPath {A : FluxPath} (hA : A.1 ∈ PositiveScalarPaths) :
    ContDiffAt ℝ ∞ fluxPhysicalPath A := by
  unfold fluxPhysicalPath
  exact ((contDiffAt_pathInverse hA).comp A contDiffAt_fst).prodMk
    ((contDiffAt_snd.fst.mul contDiffAt_fst).prodMk contDiff_fluxTemperaturePath.contDiffAt)

theorem contDiffAt_fluxConservativePath (d : ℝ) {A : FluxPath} (hA : A.1 ∈ PositiveScalarPaths) :
    ContDiffAt ℝ ∞ (fluxConservativePath d) A := by
  unfold fluxConservativePath
  apply ((contDiffAt_pathInverse hA).comp A contDiffAt_fst).prodMk
  apply contDiffAt_snd.fst.prodMk
  fun_prop

theorem contDiffOn_fluxPhysicalPath : ContDiffOn ℝ ∞ fluxPhysicalPath FluxPathDomain :=
  fun _ hA => (contDiffAt_fluxPhysicalPath hA.1).contDiffWithinAt

theorem contDiffOn_fluxConservativePath (d : ℝ) :
    ContDiffOn ℝ ∞ (fluxConservativePath d) FluxPathDomain :=
  fun _ hA => (contDiffAt_fluxConservativePath d hA.1).contDiffWithinAt

theorem fluxPhysicalPath_apply {A : FluxPath} (hA : A ∈ FluxPathDomain) (x : ℝ) :
    ((fluxPhysicalPath A).1 x, (fluxPhysicalPath A).2.1 x, (fluxPhysicalPath A).2.2 x) =
      (1 / A.1 x, A.2.1 x * A.1 x, fluxChartTemperature (A.1 x) (A.2.1 x) (A.2.2 x)) := by
  simp only [fluxPhysicalPath, pathInverse_apply hA.1, one_div, fluxTemperaturePath,
    mul_apply, sub_apply,
    pow_apply, fluxChartTemperature]

theorem fluxConservativePath_apply (d : ℝ) {A : FluxPath} (hA : A ∈ FluxPathDomain) (x : ℝ) :
    ((fluxConservativePath d A).1 x, (fluxConservativePath d A).2.1 x, (fluxConservativePath d A).2.2 x) =
      (1 / A.1 x, A.2.1 x, fluxChartEnergy d (A.1 x) (A.2.1 x) (A.2.2 x)) := by
  simp only [fluxConservativePath, pathInverse_apply hA.1, one_div,
    smul_apply, smul_eq_mul, mul_apply,
    sub_apply, pow_apply, fluxChartEnergy]
  congr 2
  ring

theorem fluxPhysicalPath_positive {A : FluxPath} (hA : A ∈ FluxPathDomain) (x : ℝ) :
    0 < (fluxPhysicalPath A).1 x ∧ 0 < (fluxPhysicalPath A).2.2 x := by
  constructor
  · change 0 < Ring.inverse A.1 x
    rw [pathInverse_apply hA.1]
    exact inv_pos.mpr (positiveScalarPath_pos hA.1 x)
  · exact positiveScalarPath_pos hA.2 x

end BGK

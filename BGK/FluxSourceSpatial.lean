module

public import BGK.SonicSourceBounds

/-! # Spatial derivatives of the actual Gaussian source remainder -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology ContDiff BoundedContinuousFunction

/-- Differentiation of an actual equivariance identity on an open domain. -/
theorem fderiv_equivariant_on_open
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : IsOpen s) {f : E → F} (T : E →L[ℝ] E) (U : F →L[ℝ] F)
    {x : E} (hx : x ∈ s) (hf : DifferentiableAt ℝ f x) (hTf : DifferentiableAt ℝ f (T x))
    (he : ∀ y ∈ s, f (T y) = U (f y)) (v : E) :
    fderiv ℝ f (T x) (T v) = U (fderiv ℝ f x v) := by
  have hl := hTf.hasFDerivAt.comp x T.hasFDerivAt
  have hr := U.hasFDerivAt.comp x hf.hasFDerivAt
  have heq : (fun y => f (T y)) =ᶠ[𝓝 x] fun y => U (f y) := by
    filter_upwards [hs.mem_nhds hx] with y hy
    exact he y hy
  have hh := hl.unique (hr.congr_of_eventuallyEq heq)
  exact congrArg (fun L : E →L[ℝ] F => L v) hh

def gaussianSourceTranslateL (n : ℕ) (s : ℝ) : GaussianSourceSpace n →L[ℝ] GaussianSourceSpace n :=
  BoundedContinuousFunction.compContinuousCLM ℝ ℝ
    ⟨fun z : ℝ × Velocity n => (z.1 + s, z.2), by fun_prop⟩

@[simp] theorem gaussianSourceTranslateL_apply {n : ℕ} (s : ℝ) (F : GaussianSourceSpace n)
    (x : ℝ) (ξ : Velocity n) : gaussianSourceTranslateL n s F (x, ξ) = F (x + s, ξ) := rfl

theorem fluxPathSource_translate {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {A : FluxPath} (hA : A ∈ FluxPathGaussianDomain n κ) (s : ℝ) :
    fluxPathSource κ hκ (fluxTranslateL s A) = gaussianSourceTranslateL n s (fluxPathSource κ hκ A) := by
  apply BoundedContinuousFunction.ext
  rintro ⟨x, ξ⟩
  rw [gaussianSourceTranslateL_apply]
  change naturalSource κ hκ (fluxNaturalPath n (fluxTranslateL s A)) (x, ξ) =
    naturalSource κ hκ (fluxNaturalPath n A) (x + s, ξ)
  rw [naturalSource_apply hκ (naturalPathInterior_valid (fluxTranslateL_gaussianDomain hA s).2),
    naturalSource_apply hκ (naturalPathInterior_valid hA.2), fluxNaturalPath_translate hA.1]
  rfl

theorem fderiv_fluxPathSource_translate {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {A : FluxPath} (hA : A ∈ FluxPathGaussianDomain n κ) (s : ℝ) (V : FluxPath) :
    fderiv ℝ (fluxPathSource κ hκ) (fluxTranslateL s A) (fluxTranslateL s V) =
      gaussianSourceTranslateL n s (fderiv ℝ (fluxPathSource κ hκ) A V) :=
  fderiv_equivariant_on_open (isOpen_fluxPathGaussianDomain n κ) (fluxTranslateL s)
    (gaussianSourceTranslateL n s) hA
    ((contDiffAt_fluxPathSource hκ hA).differentiableAt (by simp))
    ((contDiffAt_fluxPathSource hκ (fluxTranslateL_gaussianDomain hA s)).differentiableAt (by simp))
    (fun _ hB => fluxPathSource_translate hκ hB s) V

theorem fluxPathSourceRemainder_translate {n : ℕ} {m κ : ℝ} (hκ : 0 < κ)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ)
    {W : FluxPath} (hW : sonicFluxPath n m + W ∈ FluxPathGaussianDomain n κ) (s : ℝ) :
    fluxPathSourceRemainder (n := n) κ hκ (sonicFluxPath n m) (fluxTranslateL s W) =
      gaussianSourceTranslateL n s (fluxPathSourceRemainder (n := n) κ hκ (sonicFluxPath n m) W) := by
  have he : sonicFluxPath n m + fluxTranslateL s W = fluxTranslateL s (sonicFluxPath n m + W) := by
    rw [map_add, fluxTranslateL_sonicFluxPath]
  have hd := fderiv_fluxPathSource_translate hκ hA s W
  rw [fluxTranslateL_sonicFluxPath] at hd
  have ha := fluxPathSource_translate hκ hA s
  rw [fluxTranslateL_sonicFluxPath] at ha
  unfold fluxPathSourceRemainder
  rw [he, fluxPathSource_translate hκ hW, hd, map_sub, map_sub, ← ha]

theorem fderiv_fluxPathSourceRemainder_translate {n : ℕ} {m κ : ℝ} (hκ : 0 < κ)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ)
    {W : FluxPath} (hW : sonicFluxPath n m + W ∈ FluxPathGaussianDomain n κ)
    (s : ℝ) (V : FluxPath) :
    fderiv ℝ (fluxPathSourceRemainder (n := n) κ hκ (sonicFluxPath n m)) (fluxTranslateL s W) (fluxTranslateL s V) =
      gaussianSourceTranslateL n s (fderiv ℝ (fluxPathSourceRemainder (n := n) κ hκ (sonicFluxPath n m)) W V) := by
  have ht : sonicFluxPath n m + fluxTranslateL s W ∈ FluxPathGaussianDomain n κ := by
    have hh := fluxTranslateL_gaussianDomain hW s
    simpa only [map_add, fluxTranslateL_sonicFluxPath] using hh
  exact fderiv_equivariant_on_open
    ((isOpen_fluxPathGaussianDomain n κ).preimage (continuous_const.add continuous_id))
    (fluxTranslateL s) (gaussianSourceTranslateL n s) hW
    ((contDiffAt_fluxPathSourceRemainder hκ _ hW).differentiableAt (by simp))
    ((contDiffAt_fluxPathSourceRemainder hκ _ ht).differentiableAt (by simp))
    (fun _ hV => fluxPathSourceRemainder_translate hκ hA hV s) V

/-- Evaluation of a norm derivative of the translated Gaussian source gives
its actual spatial derivative on every velocity fiber. -/
theorem hasDerivAt_gaussianSource_of_orbit {n : ℕ} {F G : GaussianSourceSpace n}
    (h : HasDerivAt (fun s => gaussianSourceTranslateL n s F) G 0) (x : ℝ) (ξ : Velocity n) :
    HasDerivAt (fun y => F (y, ξ)) (G (x, ξ)) x := by
  have he := (BoundedContinuousFunction.evalCLM ℝ (x, ξ) (β := ℝ)).hasFDerivAt.comp_hasDerivAt 0 h
  change HasDerivAt (fun s => F (x + s, ξ)) (G (x, ξ)) 0 at he
  have he' : HasDerivAt (fun s => F (x + s, ξ)) (G (x, ξ)) (x - x) := by
    simpa only [sub_self, Function.comp_def, gaussianSourceTranslateL_apply] using he
  have ht := he'.scomp (h := fun y : ℝ => y - x) x ((hasDerivAt_id x).sub_const x)
  simpa only [Function.comp_def, id_eq, ← add_sub_assoc, add_sub_cancel_left, one_smul] using ht

@[simp] theorem fluxTranslateL_zero (W : FluxPath) : fluxTranslateL 0 W = W := by
  simp only [fluxTranslateL_apply, noncenterTranslateL_apply, pathTranslateL_zero]

/-- This form needs only the proved norm derivative of the input orbit.
It applies both to a center path and to the constructed slave reconstruction. -/
theorem hasDerivAt_fluxPathSourceRemainder_spatial {n : ℕ} {m κ : ℝ} (hκ : 0 < κ)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ)
    {W W' : FluxPath} (hW : sonicFluxPath n m + W ∈ FluxPathGaussianDomain n κ)
    (hd : HasDerivAt (fun s => fluxTranslateL s W) W' 0) (x : ℝ) (ξ : Velocity n) :
    HasDerivAt (fun y => fluxPathSourceRemainder (n := n) κ hκ (sonicFluxPath n m) W (y, ξ))
      (fderiv ℝ (fluxPathSourceRemainder (n := n) κ hκ (sonicFluxPath n m)) W W' (x, ξ)) x := by
  have hf : HasFDerivAt (fluxPathSourceRemainder (n := n) κ hκ (sonicFluxPath n m))
      (fderiv ℝ (fluxPathSourceRemainder (n := n) κ hκ (sonicFluxPath n m)) W) (fluxTranslateL 0 W) := by
    simpa only [fluxTranslateL_zero] using
      ((contDiffAt_fluxPathSourceRemainder hκ _ hW).differentiableAt (by simp)).hasFDerivAt
  have hh := hf.comp_hasDerivAt 0 hd
  have ho : HasDerivAt (fun s => gaussianSourceTranslateL n s
      (fluxPathSourceRemainder (n := n) κ hκ (sonicFluxPath n m) W))
        (fderiv ℝ (fluxPathSourceRemainder (n := n) κ hκ (sonicFluxPath n m)) W W') 0 := by
    simpa only [Function.comp_def, fluxPathSourceRemainder_translate hκ hA hW] using hh
  exact hasDerivAt_gaussianSource_of_orbit ho x ξ

/-- Spatial derivative of a source variation, including both total derivative terms. -/
theorem hasDerivAt_fderiv_fluxPathSourceRemainder_spatial {n : ℕ} {m κ : ℝ} (hκ : 0 < κ)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ)
    {W W' V V' : FluxPath} (hW : sonicFluxPath n m + W ∈ FluxPathGaussianDomain n κ)
    (hdW : HasDerivAt (fun s => fluxTranslateL s W) W' 0)
    (hdV : HasDerivAt (fun s => fluxTranslateL s V) V' 0) (x : ℝ) (ξ : Velocity n) :
    HasDerivAt (fun y => fderiv ℝ (fluxPathSourceRemainder (n := n) κ hκ (sonicFluxPath n m)) W V (y, ξ))
      ((fderiv ℝ (fluxPathSourceRemainder (n := n) κ hκ (sonicFluxPath n m)) W V' +
        fderiv ℝ (fderiv ℝ (fluxPathSourceRemainder (n := n) κ hκ (sonicFluxPath n m))) W W' V) (x, ξ)) x := by
  let f := fluxPathSourceRemainder (n := n) κ hκ (sonicFluxPath n m)
  have hf : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) W) (fluxTranslateL 0 W) := by
    simpa only [fluxTranslateL_zero] using
      (((contDiffAt_fluxPathSourceRemainder hκ _ hW).fderiv_right (m := 1)
        (by simp)).differentiableAt (by norm_num)).hasFDerivAt
  have hh := (hf.comp_hasDerivAt (F := FluxPath) (E := FluxPath →L[ℝ] GaussianSourceSpace n) 0 hdW).clm_apply hdV
  have ho : HasDerivAt (fun s => gaussianSourceTranslateL n s (fderiv ℝ f W V))
      (fderiv ℝ f W V' + fderiv ℝ (fderiv ℝ f) W W' V) 0 := by
    simpa only [f, Function.comp_def, fluxTranslateL_zero,
      fderiv_fluxPathSourceRemainder_translate hκ hA hW, add_comm] using hh
  exact hasDerivAt_gaussianSource_of_orbit ho x ξ

/-- The input orbit derivative for an actual bounded C1 center path. -/
theorem hasDerivAt_centerTranslate_zero (α α' : ScalarPath)
    (hd : ∀ x, HasDerivAt α (α' x) x) (hu : UniformContinuous α') :
    HasDerivAt (fun s => fluxTranslateL s (α, 0)) (α', 0) 0 := by
  simpa only [fluxTranslateL_apply, map_zero] using
    (hasDerivAt_pathTranslateL_zero ℝ α α' hd hu).prodMk (hasDerivAt_const (0 : ℝ) (0 : NoncenterPath))

end BGK

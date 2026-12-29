module

public import BGK.FluxSonicPhysical

/-! # The physical sonic factor is invertible on real flux paths -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace BGK
open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction

abbrev ComplexFluxPath := ℝ →ᵇ ComplexFluxState

def complexFluxColumnPathL (b : ComplexFluxState) : ScalarPath →L[ℝ] ComplexFluxPath :=
  ((((ContinuousLinearMap.id ℂ ℂ).smulRight b).compLeftContinuousBounded ℝ).restrictScalars ℝ).comp
    (Complex.ofRealCLM.compLeftContinuousBounded ℝ)

def complexifyFluxPathL : FluxPath →L[ℝ] ComplexFluxPath :=
  (complexFluxColumnPathL (1, (0, 0))).comp (ContinuousLinearMap.fst ℝ ScalarPath (ScalarPath × ScalarPath)) +
  (complexFluxColumnPathL (0, (1, 0))).comp ((ContinuousLinearMap.fst ℝ ScalarPath ScalarPath).comp
    (ContinuousLinearMap.snd ℝ ScalarPath (ScalarPath × ScalarPath))) +
  (complexFluxColumnPathL (0, (0, 1))).comp ((ContinuousLinearMap.snd ℝ ScalarPath ScalarPath).comp
    (ContinuousLinearMap.snd ℝ ScalarPath (ScalarPath × ScalarPath)))

@[simp] theorem complexifyFluxPathL_apply (W : FluxPath) : complexifyFluxPathL W = complexifyFluxPath W := rfl

def fluxRealPartPathL : ComplexFluxPath →L[ℝ] FluxPath :=
  ((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ))).compLeftContinuousBounded ℝ).prod
    (((Complex.reCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)))).compLeftContinuousBounded ℝ).prod
      ((Complex.reCLM.comp ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)))).compLeftContinuousBounded ℝ))

def fluxImagPartPathL : ComplexFluxPath →L[ℝ] FluxPath :=
  ((Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ))).compLeftContinuousBounded ℝ).prod
    (((Complex.imCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)))).compLeftContinuousBounded ℝ).prod
      ((Complex.imCLM.comp ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)))).compLeftContinuousBounded ℝ))

@[simp] theorem fluxRealPartPathL_complexify (W : FluxPath) :
    fluxRealPartPathL (complexifyFluxPath W) = W := by
  ext x <;> simp [fluxRealPartPathL, complexifyFluxPath_apply, fluxEvaluationL, complexFluxState]

@[simp] theorem fluxRealPartPathL_I_complexify (W : FluxPath) :
    fluxRealPartPathL (Complex.I • complexifyFluxPath W) = 0 := by
  ext x <;> simp [fluxRealPartPathL, complexifyFluxPath_apply, fluxEvaluationL, complexFluxState]

theorem complexifyFluxPath_split (f : ComplexFluxPath) :
    f = complexifyFluxPath (fluxRealPartPathL f) + Complex.I • complexifyFluxPath (fluxImagPartPathL f) := by
  ext x <;> simp [complexifyFluxPath_apply, fluxEvaluationL, complexFluxState, fluxRealPartPathL, fluxImagPartPathL, Complex.ext_iff]

def longitudinalMomentPathL (n : ℕ) : CollisionMomentPaths n →L[ℝ] FluxPath :=
  (ContinuousLinearMap.proj none).prod
    ((ContinuousLinearMap.proj (some (some 0))).prod (ContinuousLinearMap.proj (some none)))

/-- The three physical longitudinal output equations of the actual factor. -/
def fluxSonicPhysicalL {n : ℕ} (κ : ℝ) (hκ : 0 < κ) (m : ℝ) : FluxPath →L[ℝ] FluxPath :=
  (longitudinalMomentPathL n).comp (fluxSonicFactorL κ hκ m)

theorem fluxSonicConvolution_complexify {n : ℕ} {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ) (W : FluxPath) :
    (fluxSonicConvolution (n := n) hm).pathL (complexifyFluxPath W) =
      complexifyFluxPath (fluxSonicPhysicalL (n := n) κ hκ m W) := by
  apply BoundedContinuousFunction.ext
  intro x
  rw [complexifyFluxPath_apply]
  apply Prod.ext
  · exact fluxSonicConvolution_physical hκ hm hA W none x
  · apply Prod.ext
    · change _ = (fluxSonicFactorL κ hκ m W (some (some 0)) x : ℂ)
      simpa only [longitudinalEmbedL, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte] using
        fluxSonicConvolution_physical hκ hm hA W (some (some 0)) x
    · exact fluxSonicConvolution_physical hκ hm hA W (some none) x

theorem fluxSonicConvolution_realPart {n : ℕ} {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ) (f : ComplexFluxPath) :
    fluxRealPartPathL ((fluxSonicConvolution (n := n) hm).pathL f) =
      fluxSonicPhysicalL (n := n) κ hκ m (fluxRealPartPathL f) := by
  conv_lhs => rw [complexifyFluxPath_split f]
  rw [map_add, map_smul, fluxSonicConvolution_complexify hκ hm hA,
    fluxSonicConvolution_complexify hκ hm hA, map_add,
    fluxRealPartPathL_complexify, fluxRealPartPathL_I_complexify, add_zero]

/-- Explicit real inverse obtained by restricting the proved weighted
complex convolution inverse. -/
def fluxSonicPhysicalInverseL {n : ℕ} {m : ℝ} (hm : 0 < m) : FluxPath →L[ℝ] FluxPath :=
  fluxRealPartPathL.comp (((fluxSonicInverseConvolution (n := n) hm).pathL.restrictScalars ℝ).comp complexifyFluxPathL)

@[simp] theorem fluxSonicPhysicalInverseL_apply {n : ℕ} {m : ℝ} (hm : 0 < m) (W : FluxPath) :
    fluxSonicPhysicalInverseL (n := n) hm W =
      fluxRealPartPathL ((fluxSonicInverseConvolution (n := n) hm).pathL (complexifyFluxPath W)) := by
  simp only [fluxSonicPhysicalInverseL, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', complexifyFluxPathL_apply]

theorem fluxSonicPhysical_right_inverse {n : ℕ} {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ) (W : FluxPath) :
    fluxSonicPhysicalL (n := n) κ hκ m (fluxSonicPhysicalInverseL (n := n) hm W) = W := by
  rw [fluxSonicPhysicalInverseL_apply]
  rw [← fluxSonicConvolution_realPart hκ hm hA, fluxSonicConvolutionPath_right_inverse,
    fluxRealPartPathL_complexify]

theorem fluxSonicPhysical_left_inverse {n : ℕ} {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ) (W : FluxPath) :
    fluxSonicPhysicalInverseL (n := n) hm (fluxSonicPhysicalL (n := n) κ hκ m W) = W := by
  rw [fluxSonicPhysicalInverseL_apply]
  rw [← fluxSonicConvolution_complexify hκ hm hA, fluxSonicConvolutionPath_left_inverse,
    fluxRealPartPathL_complexify]

/-- The physical factor has exactly one real bounded continuous solution
for every real bounded continuous forcing. -/
theorem existsUnique_fluxSonicPhysical {n : ℕ} {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ) (W : FluxPath) :
    ∃! U : FluxPath, fluxSonicPhysicalL (n := n) κ hκ m U = W := by
  refine ⟨fluxSonicPhysicalInverseL (n := n) hm W, fluxSonicPhysical_right_inverse hκ hm hA W, ?_⟩
  intro U hU
  rw [← hU, fluxSonicPhysical_left_inverse hκ hm hA]

end BGK

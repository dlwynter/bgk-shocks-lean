module

public import BGK.SonicCenterTransportError
public import BGK.PathDilation

/-! # The normalized actual center error is uniformly O(a) -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology ContDiff BoundedContinuousFunction

def collisionScaleL (n : ℕ) (a : ℝ) : CollisionMomentPaths n →L[ℝ] CollisionMomentPaths n :=
  ContinuousLinearMap.pi fun i => (pathScaleL ℝ a).comp (ContinuousLinearMap.proj i)

@[simp] theorem collisionScaleL_apply (n : ℕ) (a : ℝ) (V : CollisionMomentPaths n)
    (i : CollisionIndex n) (x : ℝ) : collisionScaleL n a V i x = V i (a * x) := rfl

theorem norm_collisionScaleL_le (n : ℕ) (a : ℝ) (V : CollisionMomentPaths n) :
    ‖collisionScaleL n a V‖ ≤ ‖V‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg V)).mpr
  intro i
  exact (norm_pathScaleL_le ℝ a (V i)).trans (norm_le_pi_norm V i)

def scaledSonicCenterError {n : ℕ} (κ : ℝ) (hκ : 0 < κ) (m a : ℝ) (w : ScalarPath) :
    CollisionMomentPaths n :=
  (a ^ 2)⁻¹ • collisionScaleL n a⁻¹ (sonicCenterTransportError κ hκ m (a • pathScaleL ℝ a w))

theorem fderiv_scaledSonicCenterError {n : ℕ} {m κ a : ℝ} (hκ : 0 < κ)
    (hm : m ≠ 0) (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ)
    {w : ScalarPath} (hw : sonicFluxPath n m + centerPathL (a • pathScaleL ℝ a w) ∈ FluxPathGaussianDomain n κ)
    (v : ScalarPath) :
    fderiv ℝ (scaledSonicCenterError (n := n) κ hκ m a) w v =
      (a ^ 2)⁻¹ • collisionScaleL n a⁻¹
        (fderiv ℝ (sonicCenterTransportError (n := n) κ hκ m) (a • pathScaleL ℝ a w) (a • pathScaleL ℝ a v)) := by
  let T := a • pathScaleL ℝ a
  let U := (a ^ 2)⁻¹ • collisionScaleL n a⁻¹
  have he : DifferentiableAt ℝ (sonicCenterTransportError (n := n) κ hκ m) (T w) :=
    (hasFDerivAt_sonicCenterTransportError hκ hm hA hw).differentiableAt
  have hd : HasFDerivAt (scaledSonicCenterError (n := n) κ hκ m a)
      (U.comp ((fderiv ℝ (sonicCenterTransportError κ hκ m) (T w)).comp T)) w :=
    U.hasFDerivAt.comp w (he.hasFDerivAt.comp w T.hasFDerivAt)
  rw [hd.fderiv]
  rfl

/-- A positive sonic interval and common constants for the actual center
part of the normalized remainder, in the slow coordinate z=a*x. -/
theorem exists_uniform_scaledSonicCenterError_bounds (n : ℕ) {κ : ℝ} (hκ : 0 < κ)
    (hA₀ : sonicFluxPath n (upstreamSpeed n 1) ∈ FluxPathGaussianDomain n κ) :
    ∃ δ r C : ℝ, 0 < δ ∧ 0 < r ∧ 0 < C ∧
      ∀ m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ),
        sonicFluxPath n m ∈ FluxPathGaussianDomain n κ ∧
        ∀ a : ℝ, 0 < a → ∀ w w' : ScalarPath, a * ‖w‖ < r →
          (∀ x, HasDerivAt w (w' x) x) → UniformContinuous w' →
          sonicFluxPath n m + centerPathL (a • pathScaleL ℝ a w) ∈ FluxPathGaussianDomain n κ ∧
          ‖scaledSonicCenterError (n := n) κ hκ m a w‖ ≤ C * a * ‖w‖ * ‖w'‖ ∧
          ∀ v v' : ScalarPath, (∀ x, HasDerivAt v (v' x) x) → UniformContinuous v' →
            ‖fderiv ℝ (scaledSonicCenterError (n := n) κ hκ m a) w v‖ ≤
              C * a * (‖w‖ * ‖v'‖ + ‖w'‖ * ‖v‖) := by
  obtain ⟨δ, r, C, hδ, hr, hC, hs⟩ := exists_uniform_sonicCenterTransportError_bounds n hκ hA₀
  refine ⟨δ, r, C, hδ, hr, hC, fun m hm => ?_⟩
  obtain ⟨hA, hb⟩ := hs m hm
  refine ⟨hA, fun a ha w w' hw hd hu => ?_⟩
  have hn (f : ScalarPath) : ‖a • pathScaleL ℝ a f‖ = a * ‖f‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, norm_pathScaleL ℝ ha.ne']
  have hn₂ (f : ScalarPath) : ‖a ^ 2 • pathScaleL ℝ a f‖ = a ^ 2 * ‖f‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg a), norm_pathScaleL ℝ ha.ne']
  have hsmall : ‖a • pathScaleL ℝ a w‖ < r := by rw [hn]; exact hw
  obtain ⟨hwG, hval, hder⟩ := hb _ _ hsmall (hasDerivAt_amplitude_pathScale ℝ (a := a) hd)
    (uniformContinuous_smul_pathScaleL ℝ (a := a) (c := a ^ 2) hu)
  have hU (V : CollisionMomentPaths n) : ‖(a ^ 2)⁻¹ • collisionScaleL n a⁻¹ V‖ ≤ (a ^ 2)⁻¹ * ‖V‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg a))]
    exact mul_le_mul_of_nonneg_left (norm_collisionScaleL_le n _ V) (by positivity)
  refine ⟨hwG, ?_, ?_⟩
  · calc
      _ ≤ (a ^ 2)⁻¹ * ‖sonicCenterTransportError (n := n) κ hκ m (a • pathScaleL ℝ a w)‖ := hU _
      _ ≤ (a ^ 2)⁻¹ * (C * ‖a • pathScaleL ℝ a w‖ * ‖a ^ 2 • pathScaleL ℝ a w'‖) :=
        mul_le_mul_of_nonneg_left hval (by positivity)
      _ = _ := by rw [hn, hn₂]; field_simp
  · intro v v' hdv huv
    rw [fderiv_scaledSonicCenterError hκ ((upstreamSpeed_sonic n).1.trans_le hm.1).ne' hA hwG]
    have hbder := hder _ _ (hasDerivAt_amplitude_pathScale ℝ (a := a) hdv) (uniformContinuous_smul_pathScaleL ℝ (a := a) (c := a ^ 2) huv)
    calc
      _ ≤ (a ^ 2)⁻¹ * ‖fderiv ℝ (sonicCenterTransportError (n := n) κ hκ m)
        (a • pathScaleL ℝ a w) (a • pathScaleL ℝ a v)‖ := hU _
      _ ≤ (a ^ 2)⁻¹ * (C * (‖a • pathScaleL ℝ a w‖ * ‖a ^ 2 • pathScaleL ℝ a v'‖ +
          ‖a ^ 2 • pathScaleL ℝ a w'‖ * ‖a • pathScaleL ℝ a v‖)) :=
        mul_le_mul_of_nonneg_left hbder (by positivity)
      _ = _ := by rw [hn, hn, hn₂, hn₂]; field_simp

end BGK

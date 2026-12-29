module

public import BGK.FluxPathMomentMap
public import BGK.CollisionPolynomial
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Taylor estimates for the actual BGK equation in flux path coordinates

The bounds in this file concern the supremum norm on bounded continuous
paths. They include all collision moments, use the actual nonlinear BGK
moment operator, and establish the local quadratic remainder and bounded
state derivatives through order four. They do not assert a bound in a norm
containing spatial derivatives or the scaled Burgers remainder estimate.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction

theorem fluxChartLocalTaylorBounds
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {a : E} {s : Set E} (hs : IsOpen s) (ha : a ∈ s)
    (hf : ContDiffAt ℝ ∞ f a) :
    ∃ r > 0, ∃ C > 0,
      Metric.ball a r ⊆ s ∧
      (∀ b ∈ Metric.ball a r, ContDiffAt ℝ 4 f b) ∧
      (∀ b ∈ Metric.ball a r, ∀ c ∈ Metric.ball a r,
        ‖fderiv ℝ f b - fderiv ℝ f c‖ ≤ C * ‖b - c‖) ∧
      (∀ b ∈ Metric.ball a r, ∀ c ∈ Metric.ball a r,
        ‖f b - f c - fderiv ℝ f c (b - c)‖ ≤ C * ‖b - c‖ ^ 2) ∧
      (∀ q : ℕ, q ≤ 4 → ∀ b ∈ Metric.ball a r,
        ‖iteratedFDeriv ℝ q f b‖ ≤ C) := by
  have hDf : ContDiffAt ℝ 1 (fderiv ℝ f) a := hf.fderiv_right (by simp)
  obtain ⟨K, t, ht, hLip⟩ := hDf.exists_lipschitzOnWith
  let C : ℝ := K + (∑ q : Fin 5, (‖iteratedFDeriv ℝ q.val f a‖ + 1)) + 1
  have hsum : 0 ≤ ∑ q : Fin 5, (‖iteratedFDeriv ℝ q.val f a‖ + 1) := by positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hKC : (K : ℝ) ≤ C := by dsimp [C]; linarith
  have hbound : ∀ᶠ b in 𝓝 a, ∀ q : Fin 5, ‖iteratedFDeriv ℝ q.val f b‖ < C := by
    apply Filter.eventually_all.mpr
    intro q
    have hq : ‖iteratedFDeriv ℝ q.val f a‖ + 1 ≤
        ∑ j : Fin 5, (‖iteratedFDeriv ℝ j.val f a‖ + 1) :=
      Finset.single_le_sum (f := fun j : Fin 5 => ‖iteratedFDeriv ℝ j.val f a‖ + 1)
        (fun j _ => by positivity) (Finset.mem_univ q)
    have hqC : ‖iteratedFDeriv ℝ q.val f a‖ < C := by
      calc
        _ < ‖iteratedFDeriv ℝ q.val f a‖ + 1 := lt_add_one _
        _ ≤ ∑ j : Fin 5, (‖iteratedFDeriv ℝ j.val f a‖ + 1) := hq
        _ ≤ K + ∑ j : Fin 5, (‖iteratedFDeriv ℝ j.val f a‖ + 1) :=
          le_add_of_nonneg_left K.property
        _ < C := lt_add_one _
    exact (hf.continuousAt_iteratedFDeriv (by simp)).norm.eventually (gt_mem_nhds hqC)
  have h4 : ContDiffAt ℝ 4 f a := hf.of_le (by simp)
  have hsn : ∀ᶠ b in 𝓝 a, b ∈ s := hs.mem_nhds ha
  have htn : ∀ᶠ b in 𝓝 a, b ∈ t := ht
  have hn : ∀ᶠ b in 𝓝 a,
      b ∈ s ∧ b ∈ t ∧ ContDiffAt ℝ 4 f b ∧
        ∀ q : Fin 5, ‖iteratedFDeriv ℝ q.val f b‖ < C :=
    hsn.and (htn.and ((h4.eventually (by simp)).and hbound))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  have hd (b : E) (hb : b ∈ Metric.ball a r) : DifferentiableAt ℝ f b :=
    (hball hb).2.2.1.differentiableAt (by norm_num)
  have hL (b : E) (hb : b ∈ Metric.ball a r) (c : E) (hc : c ∈ Metric.ball a r) :
      ‖fderiv ℝ f b - fderiv ℝ f c‖ ≤ C * ‖b - c‖ := by
    have hh := hLip.dist_le_mul b (hball hb).2.1 c (hball hc).2.1
    rw [dist_eq_norm, dist_eq_norm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hKC (norm_nonneg _))
  refine ⟨r, hr, C, hC, fun b hb => (hball hb).1,
    fun b hb => (hball hb).2.2.1, hL, ?_, ?_⟩
  · intro b hb c hc
    have hseg : segment ℝ c b ⊆ Metric.ball a r := (convex_ball a r).segment_subset hc hb
    have hTaylor := (convex_segment c b).norm_image_sub_le_of_norm_fderiv_le'
      (f := f) (φ := fderiv ℝ f c) (C := C * ‖b - c‖)
      (fun z hz => hd z (hseg hz))
      (fun z hz => (hL z (hseg hz) c hc).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) hC.le))
      (left_mem_segment ℝ c b) (right_mem_segment ℝ c b)
    simpa only [pow_two, mul_assoc] using hTaylor
  · intro q hq b hb
    exact ((hball hb).2.2.2 ⟨q, by omega⟩).le

theorem fluxChartLocalCubicBound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {a : E} {s : Set E} (hs : IsOpen s) (ha : a ∈ s)
    (hf : ContDiffAt ℝ ∞ f a) :
    ∃ r > 0, ∃ C > 0, Metric.ball a r ⊆ s ∧
      ∀ w : E, ‖w‖ < r →
        ‖f (a + w) - f a - fderiv ℝ f a w -
          (1 / 2 : ℝ) • (fderiv ℝ (fderiv ℝ f) a w w)‖ ≤ C * ‖w‖ ^ 3 := by
  obtain ⟨r₁, hr₁, C₁, _, hb₁, hd₁, _⟩ := fluxChartLocalTaylorBounds hs ha hf
  have hDf : ContDiffAt ℝ ∞ (fderiv ℝ f) a := hf.fderiv_right (by simp)
  obtain ⟨r₂, hr₂, C₂, hC₂, _, _, _, ht₂, _⟩ := fluxChartLocalTaylorBounds hs ha hDf
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, C₂, hC₂,
    fun b hb => hb₁ ((Metric.ball_subset_ball (min_le_left _ _)) hb), ?_⟩
  intro w hw
  have hw₁ : ‖w‖ < r₁ := hw.trans_le (min_le_left _ _)
  have hw₂ : ‖w‖ < r₂ := hw.trans_le (min_le_right _ _)
  have htw (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖t • w‖ ≤ ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg w) ht.2
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (r : ℝ) (hwr : ‖w‖ < r) :
      a + t • w ∈ Metric.ball a r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact (htw t ht).trans_lt hwr
  let Q : F := fderiv ℝ (fderiv ℝ f) a w w
  let g : ℝ → F := fun t => f (a + t • w) - f a - t • fderiv ℝ f a w - (t ^ 2 / 2) • Q
  let g' : ℝ → F := fun t =>
    (fderiv ℝ f (a + t • w) - fderiv ℝ f a - fderiv ℝ (fderiv ℝ f) a (t • w)) w
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g (g' t) t := by
    have hft := (hd₁ (a + t • w) (hb t ht r₁ hw₁)).differentiableAt (by norm_num)
    have hshift : HasDerivAt (fun z : ℝ => a + z • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add a
    have hquad : HasDerivAt (fun z : ℝ => z ^ 2 / 2) t t := by
      convert ((hasDerivAt_id t).pow 2).div_const 2 using 1
      · rfl
      · dsimp
        ring
    convert ((((hft.hasFDerivAt.comp_hasDerivAt t hshift).sub_const (f a)).sub
      ((hasDerivAt_id t).smul_const (fderiv ℝ f a w))).sub (hquad.smul_const Q)) using 1
    · rfl
    · simp only [g', Q, sub_apply, map_smul, smul_apply,
        one_smul]
  have hbound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : ‖g' t‖ ≤ C₂ * ‖w‖ ^ 3 := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have hTaylor : ‖fderiv ℝ f (a + t • w) - fderiv ℝ f a -
        fderiv ℝ (fderiv ℝ f) a (t • w)‖ ≤ C₂ * ‖t • w‖ ^ 2 := by
      simpa only [add_sub_cancel_left] using ht₂ (a + t • w) (hb t ht' r₂ hw₂)
        a (Metric.mem_ball_self hr₂)
    calc
      ‖g' t‖ ≤ ‖fderiv ℝ f (a + t • w) - fderiv ℝ f a -
          fderiv ℝ (fderiv ℝ f) a (t • w)‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C₂ * ‖t • w‖ ^ 2) * ‖w‖ :=
        mul_le_mul_of_nonneg_right hTaylor (norm_nonneg w)
      _ ≤ (C₂ * ‖w‖ ^ 2) * ‖w‖ := by gcongr; exact htw t ht'
      _ = C₂ * ‖w‖ ^ 3 := by ring
  have hmean := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hg t ht).hasDerivWithinAt) hbound
  simpa [g, Q] using hmean

/-- All collision moments are controlled simultaneously in the finite product
of scalar supremum-norm path spaces. -/
abbrev CollisionMomentPaths (n : ℕ) := CollisionIndex n → ScalarPath

def fullFluxPathMomentOperator {n : ℕ} (κ : ℝ) (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) (A : FluxPath) : CollisionMomentPaths n :=
  fun i => fluxPathMomentOperator κ hκ (collisionMomentIndex i) (J i) A

/-- Physical flux paths for which a fixed Gaussian source chart is valid
with a strict uniform margin. -/
def FluxPathGaussianDomain (n : ℕ) (κ : ℝ) : Set FluxPath :=
  {A | A ∈ FluxPathDomain ∧ fluxNaturalPath n A ∈ NaturalPathInterior κ}

theorem isOpen_fluxPathGaussianDomain (n : ℕ) (κ : ℝ) :
    IsOpen (FluxPathGaussianDomain n κ) := by
  rw [isOpen_iff_mem_nhds]
  intro A hA
  exact Filter.inter_mem (isOpen_fluxPathDomain.mem_nhds hA.1)
    ((contDiffAt_fluxNaturalPath n hA.1).continuousAt.preimage_mem_nhds
      ((isOpen_naturalPathInterior κ).mem_nhds hA.2))

theorem contDiffAt_fullFluxPathMomentOperator {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) {A : FluxPath} (hA : A ∈ FluxPathGaussianDomain n κ) :
    ContDiffAt ℝ ∞ (fullFluxPathMomentOperator κ hκ J) A := by
  apply contDiffAt_pi.mpr
  intro i
  exact (contDiffAt_physicalComponentMomentOperator hκ (collisionMomentIndex i) (J i)
    (fluxPhysicalComponents_mem hA.1) hA.2).comp A (contDiffAt_fluxPhysicalComponents n hA.1)

theorem exists_smooth_fullFluxPathMomentOperator {n : ℕ} {A : FluxPath}
    (hA : A ∈ FluxPathDomain) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ, ∀ J : CollisionIndex n → ℝ,
      ContDiffAt ℝ ∞ (fullFluxPathMomentOperator κ hκ J) A := by
  obtain ⟨κ, hκ, hD⟩ := exists_smooth_fluxPathMomentOperator (n := n) hA
  exact ⟨κ, hκ, fun J => contDiffAt_pi.mpr (fun i => hD (collisionMomentIndex i) (J i))⟩

/-- The actual, unreduced BGK moment map has a quadratic nonlinear state
remainder, a locally Lipschitz derivative, and bounded derivatives through
order four in the manuscript's flux chart. The Gaussian cutoff, neighborhood,
and constants are obtained from the actual physical base path. -/
theorem exists_fluxPathMoment_taylor_bounds {n : ℕ} {A : FluxPath}
    (hA : A ∈ FluxPathDomain) (J : CollisionIndex n → ℝ) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ, ∃ r > 0, ∃ C > 0,
      Metric.ball A r ⊆ FluxPathDomain ∧
      (∀ B ∈ Metric.ball A r, NaturalPathValid κ (fluxNaturalPath n B)) ∧
      (∀ B ∈ Metric.ball A r, ContDiffAt ℝ 4 (fullFluxPathMomentOperator κ hκ J) B) ∧
      (∀ B ∈ Metric.ball A r, ∀ D ∈ Metric.ball A r,
        ‖fderiv ℝ (fullFluxPathMomentOperator κ hκ J) B -
          fderiv ℝ (fullFluxPathMomentOperator κ hκ J) D‖ ≤ C * ‖B - D‖) ∧
      (∀ B ∈ Metric.ball A r, ∀ D ∈ Metric.ball A r,
        ‖fullFluxPathMomentOperator κ hκ J B - fullFluxPathMomentOperator κ hκ J D -
          fderiv ℝ (fullFluxPathMomentOperator κ hκ J) D (B - D)‖ ≤ C * ‖B - D‖ ^ 2) ∧
      (∀ q : ℕ, q ≤ 4 → ∀ B ∈ Metric.ball A r,
        ‖iteratedFDeriv ℝ q (fullFluxPathMomentOperator κ hκ J) B‖ ≤ C) := by
  obtain ⟨κ, hκ, hN⟩ := physicalNaturalPath_exists_interior
    (fluxPhysicalComponents_mem (n := n) hA)
  have hsmooth : ContDiffAt ℝ ∞ (fullFluxPathMomentOperator κ hκ J) A := by
    apply contDiffAt_pi.mpr
    intro i
    exact (contDiffAt_physicalComponentMomentOperator hκ (collisionMomentIndex i) (J i)
      (fluxPhysicalComponents_mem hA) hN).comp A (contDiffAt_fluxPhysicalComponents n hA)
  obtain ⟨r, hr, C, hC, hball, hrest⟩ := fluxChartLocalTaylorBounds
    (isOpen_fluxPathGaussianDomain n κ) (show A ∈ FluxPathGaussianDomain n κ from ⟨hA, hN⟩) hsmooth
  exact ⟨κ, hκ, r, hr, C, hC, fun B hB => (hball hB).1,
    fun B hB => naturalPathInterior_valid (hball hB).2, hrest⟩

/-- The actual nonlinear part of the flux-coordinate BGK equation, after
subtracting its value and its full linearization at the base path. -/
def fluxPathNonlinearRemainder {n : ℕ} (κ : ℝ) (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) (A W : FluxPath) : CollisionMomentPaths n :=
  fullFluxPathMomentOperator κ hκ J (A + W) - fullFluxPathMomentOperator κ hκ J A -
    fderiv ℝ (fullFluxPathMomentOperator κ hκ J) A W

theorem fluxPathNonlinearRemainder_zero {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) (A : FluxPath) :
    fluxPathNonlinearRemainder κ hκ J A 0 = 0 := by
  simp [fluxPathNonlinearRemainder]

theorem hasFDerivAt_fluxPathNonlinearRemainder {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) (A : FluxPath) {W : FluxPath}
    (hW : A + W ∈ FluxPathGaussianDomain n κ) :
    HasFDerivAt (fluxPathNonlinearRemainder κ hκ J A)
      (fderiv ℝ (fullFluxPathMomentOperator κ hκ J) (A + W) -
        fderiv ℝ (fullFluxPathMomentOperator κ hκ J) A) W := by
  have hF := (contDiffAt_fullFluxPathMomentOperator hκ J hW).differentiableAt (by simp)
  convert ((hF.hasFDerivAt.comp W ((hasFDerivAt_id W).const_add A)).sub_const
    (fullFluxPathMomentOperator κ hκ J A)).sub
      (fderiv ℝ (fullFluxPathMomentOperator κ hκ J) A).hasFDerivAt using 1
  · ext V i x
    rfl
  · ext V i x <;> rfl

theorem fderiv_fluxPathNonlinearRemainder_zero {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) {A : FluxPath} (hA : A ∈ FluxPathGaussianDomain n κ) :
    fderiv ℝ (fluxPathNonlinearRemainder κ hκ J A) 0 = 0 := by
  rw [(hasFDerivAt_fluxPathNonlinearRemainder hκ J A
    (W := 0) (by simpa using hA)).fderiv, add_zero]
  ext W i x <;> change _ - _ = (0 : ℝ) <;> exact sub_self _

/-- Concrete local estimates for the centered nonlinear BGK moment remainder.
In particular the quadratic and linear vanishing orders are proved, not
assumed as a nonlinear-reduction hypothesis. -/
theorem exists_fluxPathNonlinearRemainder_bounds {n : ℕ} {A : FluxPath}
    (hA : A ∈ FluxPathDomain) (J : CollisionIndex n → ℝ) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ, ∃ r > 0, ∃ C > 0,
      (∀ W : FluxPath, ‖W‖ < r → A + W ∈ FluxPathDomain ∧
        NaturalPathValid κ (fluxNaturalPath n (A + W))) ∧
      (∀ W : FluxPath, ‖W‖ < r →
        ContDiffAt ℝ 4 (fluxPathNonlinearRemainder κ hκ J A) W) ∧
      (∀ W : FluxPath, ‖W‖ < r →
        ‖fluxPathNonlinearRemainder κ hκ J A W‖ ≤ C * ‖W‖ ^ 2) ∧
      (∀ W : FluxPath, ‖W‖ < r →
        ‖fderiv ℝ (fluxPathNonlinearRemainder κ hκ J A) W‖ ≤ C * ‖W‖) ∧
      (∀ q : ℕ, 2 ≤ q → q ≤ 4 → ∀ W : FluxPath, ‖W‖ < r →
        ‖iteratedFDeriv ℝ q (fluxPathNonlinearRemainder κ hκ J A) W‖ ≤ C) := by
  obtain ⟨κ, hκ, hN⟩ := physicalNaturalPath_exists_interior
    (fluxPhysicalComponents_mem (n := n) hA)
  have hAG : A ∈ FluxPathGaussianDomain n κ := ⟨hA, hN⟩
  have hF := contDiffAt_fullFluxPathMomentOperator hκ J hAG
  have hR : ContDiffAt ℝ ∞ (fluxPathNonlinearRemainder κ hκ J A) 0 := by
    unfold fluxPathNonlinearRemainder
    have hshift : ContDiffAt ℝ ∞ (fun W : FluxPath => A + W) 0 := by fun_prop
    have hcomp := (show ContDiffAt ℝ ∞ (fullFluxPathMomentOperator κ hκ J) (A + 0) by
      simpa using hF).comp 0 hshift
    exact (hcomp.sub contDiffAt_const).sub
      (fderiv ℝ (fullFluxPathMomentOperator κ hκ J) A).contDiff.contDiffAt
  let s : Set FluxPath := (fun W => A + W) ⁻¹' FluxPathGaussianDomain n κ
  have hs : IsOpen s := (isOpen_fluxPathGaussianDomain n κ).preimage
    (continuous_const.add continuous_id)
  have h0s : (0 : FluxPath) ∈ s := by simpa [s] using hAG
  obtain ⟨r, hr, C, hC, hball, hD, hLip, hTaylor, hHigh⟩ := fluxChartLocalTaylorBounds hs h0s hR
  have h0 : (0 : FluxPath) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have hW (W : FluxPath) (h : ‖W‖ < r) : W ∈ Metric.ball 0 r := by
    simpa only [Metric.mem_ball, dist_zero_right] using h
  refine ⟨κ, hκ, r, hr, C, hC, ?_, ?_, ?_, ?_, ?_⟩
  · intro W h
    exact ⟨(hball (hW W h)).1, naturalPathInterior_valid (hball (hW W h)).2⟩
  · intro W h
    exact hD W (hW W h)
  · intro W h
    simpa [fluxPathNonlinearRemainder_zero, fderiv_fluxPathNonlinearRemainder_zero hκ J hAG]
      using hTaylor W (hW W h) 0 h0
  · intro W h
    simpa [fderiv_fluxPathNonlinearRemainder_zero hκ J hAG] using hLip W (hW W h) 0 h0
  · intro q _ hq W h
    exact hHigh q hq W (hW W h)

end BGK

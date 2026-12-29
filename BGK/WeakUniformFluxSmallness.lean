module

public import BGK.CaptureFluxChart

/-! # Uniform entry of every weak shock into the actual sonic flux chart -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

theorem physicalFluxCoordinates_sonic (n : ℕ) :
    physicalFluxCoordinates (sonicUpstreamPhysicalState n) = sonicFluxState n (upstreamSpeed n 1) := by
  unfold physicalFluxCoordinates sonicUpstreamPhysicalState sonicFluxState sonicVolume
  simp only [(sonic_endstate_values n).1, normalMean, ite_true, one_div_one, one_mul, momentumFlux]
  norm_num

theorem continuousAt_sonicFluxState_upstream (n : ℕ) :
    ContinuousAt (fun Ma => sonicFluxState n (upstreamSpeed n Ma)) 1 := by
  have hd : (gasDimension n + 1) * upstreamSpeed n 1 ^ 2 ≠ 0 := by
    have := (upstreamSpeed_sonic n).1
    positivity [gasDimension_ge_one n]
  unfold sonicFluxState sonicVolume downstreamVolume momentumFlux
  have hm : Continuous (upstreamSpeed n) := by unfold upstreamSpeed; fun_prop
  fun_prop (disch := exact hd)

theorem exists_uniform_weak_flux_state_smallness (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Ma : ℝ, 1 < Ma → Ma < 1 + δ →
      ∀ f : ℝ → Velocity n → ℝ, AdmissibleProfile n Ma f → ∀ x : ℝ,
        ‖physicalFluxCoordinates (density (f x), (meanVelocity (f x), temperature (f x))) -
          sonicFluxState n (upstreamSpeed n Ma)‖ < ε := by
  let b := sonicUpstreamPhysicalState n
  let F : ℝ × NaturalState n → FluxState := fun z =>
    physicalFluxCoordinates z.2 - sonicFluxState n (upstreamSpeed n z.1)
  have hc : ContinuousAt F (1, b) := by
    simpa only [Function.comp_def, Pi.sub_def, F] using
      ((contDiffAt_physicalFluxCoordinates (show 0 < b.1 by norm_num [b, sonicUpstreamPhysicalState])).continuousAt.comp
        (f := fun z : ℝ × NaturalState n => z.2) (x := (1, b)) continuousAt_snd).sub
        ((continuousAt_sonicFluxState_upstream n).comp (f := fun z : ℝ × NaturalState n => z.1)
          (x := (1, b)) continuousAt_fst)
  have hF : F (1, b) = 0 := by simp only [F, b, physicalFluxCoordinates_sonic, sub_self]
  obtain ⟨η, hη, hnear⟩ := Metric.continuousAt_iff.mp hc ε hε
  obtain ⟨δ, hδ, hs⟩ := exists_uniform_weak_state_smallness n hη
  refine ⟨min η δ, lt_min hη hδ, fun Ma hMa hMδ f hf x => ?_⟩
  have hphys := hs Ma hMa (hMδ.trans_le (add_le_add le_rfl (min_le_right _ _))) f hf x
  have hdist : dist (Ma, (density (f x), (meanVelocity (f x), temperature (f x)))) (1, b) < η := by
    rw [Prod.dist_eq]
    apply max_lt_iff.mpr
    constructor
    · rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hMa)]
      linarith [min_le_left η δ]
    · simpa only [dist_eq_norm, b] using hphys
  have hh := hnear hdist
  simpa only [hF, dist_zero_right, F] using hh

theorem norm_fluxPath_le_of_evaluation {A : FluxPath} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, ‖fluxEvaluationL x A‖ ≤ C) : ‖A‖ ≤ C := by
  rw [Prod.norm_def, Prod.norm_def]
  apply max_le
  · apply (BoundedContinuousFunction.norm_le hC).mpr
    intro x
    exact (norm_fst_le (fluxEvaluationL x A)).trans (hb x)
  · apply max_le
    · apply (BoundedContinuousFunction.norm_le hC).mpr
      intro x
      exact ((norm_fst_le (fluxEvaluationL x A).2).trans (norm_snd_le (fluxEvaluationL x A))).trans (hb x)
    · apply (BoundedContinuousFunction.norm_le hC).mpr
      intro x
      exact ((norm_snd_le (fluxEvaluationL x A).2).trans (norm_snd_le (fluxEvaluationL x A))).trans (hb x)

/-- The actual BCF norm, not only pointwise or frequency estimates, is
uniformly small for every moment-path representative of every weak shock. -/
theorem exists_uniform_weak_flux_path_smallness (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Ma : ℝ, 1 < Ma → Ma < 1 + δ →
      ∀ p : CompactMaxwellianPath n, p.IsShockMomentPath Ma →
        ‖p.captureFluxPath - sonicFluxPath n (upstreamSpeed n Ma)‖ < ε := by
  obtain ⟨δ, hδ, hs⟩ := exists_uniform_weak_flux_state_smallness n (half_pos hε)
  refine ⟨δ, hδ, fun Ma hMa hMδ p hp => ?_⟩
  obtain ⟨r, hr, hf⟩ := hp.density_floor hMa
  have hb : ‖p.captureFluxPath - sonicFluxPath n (upstreamSpeed n Ma)‖ ≤ ε / 2 := by
    apply norm_fluxPath_le_of_evaluation (half_pos hε).le
    intro x
    have hh := hs Ma hMa hMδ p.reconstruct (hp.admissible hMa) x
    rw [hp.momentsMatch.density_eq, hp.momentsMatch.mean_eq, hp.momentsMatch.temperature_eq] at hh
    rw [map_sub, p.captureFluxPath_apply hr hf]
    exact hh.le
  linarith

/-- Every original admissible sufficiently weak shock has a canonical
representative giving an actual zero in one common Gaussian flux chart,
arbitrarily close to the sonic family in BCF norm. -/
theorem exists_uniform_weak_capture_flux_zero (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ, ∃ δ : ℝ, 0 < δ ∧
      ∀ Ma : ℝ, 1 < Ma → Ma < 1 + δ → ∀ f : ℝ → Velocity n → ℝ,
        AdmissibleProfile n Ma f → ∃ p : CompactMaxwellianPath n,
          p.IsShockMomentPath Ma ∧ (∀ x, f x =ᵐ[velocityMeasure n] p.reconstruct x) ∧
          p.captureFluxPath ∈ FluxPathGaussianDomain n κ ∧
          ‖p.captureFluxPath - sonicFluxPath n (upstreamSpeed n Ma)‖ < ε ∧
          fullFluxPathMomentOperator κ hκ (shockCollisionFlux n (upstreamSpeed n Ma)) p.captureFluxPath = 0 := by
  obtain ⟨κ, hκ, δm, r, C, hδm, hr, _, hb⟩ := exists_sonic_uniform_nonlinear_bounds n
  obtain ⟨δs, hδs, hs⟩ := exists_uniform_weak_flux_path_smallness n (lt_min hε hr)
  let ms := upstreamSpeed n 1
  have hms : 0 < ms := (upstreamSpeed_sonic n).1
  refine ⟨κ, hκ, min δs (δm / ms), lt_min hδs (div_pos hδm hms), fun Ma hMa hMδ f hf => ?_⟩
  obtain ⟨p, hp, he⟩ := hf.exists_shockMomentPath hMa
  have hsmall := hs Ma hMa (hMδ.trans_le (add_le_add le_rfl (min_le_left _ _))) p hp
  have hm : upstreamSpeed n Ma ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δm) := by
    have he : upstreamSpeed n Ma = ms * Ma := by simp only [ms, upstreamSpeed, mul_one]
    constructor
    · change ms ≤ _
      rw [he]
      nlinarith
    · have hh := mul_lt_mul_of_pos_left
        (hMδ.trans_le (add_le_add le_rfl (min_le_right δs (δm / ms)))) hms
      have hc : ms * (δm / ms) = δm := by field_simp
      rw [mul_add, mul_one, hc] at hh
      rw [he]
      exact hh.le
  have hA : p.captureFluxPath ∈ FluxPathGaussianDomain n κ := by
    have hh := ((hb _ hm).2 (p.captureFluxPath - sonicFluxPath n (upstreamSpeed n Ma))
      (hsmall.trans_le (min_le_right _ _))).1
    simpa only [add_sub_cancel] using hh
  exact ⟨p, hp, he, hA, hsmall.trans_le (min_le_left _ _), p.captureFluxPath_momentOperator_zero hp hMa hκ hA⟩

end BGK

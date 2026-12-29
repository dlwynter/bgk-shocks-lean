module

public import BGK.GaussianParameterDomination
public import BGK.KernelMomentContinuity

/-! # Weighted continuity of the actual sonic forward kernel -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

theorem continuous_sonicMassMoment_apply (n : ℕ) {a : SonicParameter → CollisionCoefficients n}
    (ha : Continuous a) :
    Continuous (fun m : SonicParameter => velocityMomentSymbol (sonicNaturalState n m.val) 0 (a m)) := by
  apply continuous_pi
  intro i
  simp_rw [velocityMomentSymbol_zero_eq_weight_integral]
  exact continuous_iff_continuousAt.mpr fun m =>
    continuousAt_bgkConvolutionWeight_integral (continuous_sonicNaturalState n).continuousAt ha.continuousAt
      (fun y => sonicNaturalState_temperature_pos y.property) 0 i

theorem continuous_sonicInfinityEquiv (n : ℕ) :
    Continuous (fun m : SonicParameter => (sonicInfinityEquiv (sonicNaturalState n m.val)
      (sonicNaturalState_temperature_pos m.property) : CollisionOperator n)) := by
  apply continuous_collisionOperator_of_columns
  intro j i
  have hP := continuous_sonicProjection_apply n (a := fun _ => Pi.single j 1) continuous_const
  have hQ := (continuous_const (y := (Pi.single j 1 : CollisionCoefficients n))).sub hP
  have hG := (continuous_sonicMassMoment_apply n hQ).neg.add
    (continuous_sonicMassMoment_apply n hP)
  have hh := (continuous_apply i).comp hG
  have he : (fun m : SonicParameter => sonicInfinityEquiv (sonicNaturalState n m.val)
      (sonicNaturalState_temperature_pos m.property) (Pi.single j 1) i) =
      fun m => (-velocityMomentSymbol (sonicNaturalState n m.val) 0
        (Pi.single j 1 - fluxKernelProjection (sonicNaturalState n m.val) (sonicNaturalState_temperature_pos m.property) (Pi.single j 1)) +
        velocityMomentSymbol (sonicNaturalState n m.val) 0
          (fluxKernelProjection (sonicNaturalState n m.val) (sonicNaturalState_temperature_pos m.property) (Pi.single j 1))) i := by
    funext m
    rw [sonicInfinity_apply_decomposition]
  change Continuous (fun m : SonicParameter => sonicInfinityEquiv (sonicNaturalState n m.val)
    (sonicNaturalState_temperature_pos m.property) (Pi.single j 1) i)
  rw [he]
  exact hh

theorem sonicBgkKernel_tendsto_moment (n : ℕ) {a : SonicParameter → CollisionCoefficients n}
    (ha : Continuous a) (m : SonicParameter) (p r : ℕ) (i : CollisionIndex n) :
    Tendsto (fun s : SonicParameter => ∫ t,
      ‖velocityConvolutionKernel (bgkConvolutionWeight (sonicNaturalState n s.val) p (a s) i) t -
        velocityConvolutionKernel (bgkConvolutionWeight (sonicNaturalState n m.val) p (a m) i) t‖ * |t| ^ r)
      (𝓝 m) (𝓝 0) :=
  bgkConvolutionKernel_tendsto_moment (continuous_sonicNaturalState n).continuousAt ha.continuousAt
    (fun s => sonicNaturalState_temperature_pos s.property) p r i

theorem sonicConvolutionKernel_tendsto_moment (n : ℕ) {a : SonicParameter → CollisionCoefficients n}
    (ha : Continuous a) (m : SonicParameter) (r : ℕ) (i : CollisionIndex n) :
    Tendsto (fun s : SonicParameter => ∫ t,
      ‖sonicConvolutionKernel (sonicNaturalState n s.val) (sonicNaturalState_temperature_pos s.property) (a s) i t -
        sonicConvolutionKernel (sonicNaturalState n m.val) (sonicNaturalState_temperature_pos m.property) (a m) i t‖ * |t| ^ r)
      (𝓝 m) (𝓝 0) := by
  let P := fun s : SonicParameter => fluxKernelProjection (sonicNaturalState n s.val)
    (sonicNaturalState_temperature_pos s.property) (a s)
  let Q := fun s : SonicParameter => a s - P s
  have hP : Continuous P := continuous_sonicProjection_apply n ha
  have hQ : Continuous Q := ha.sub hP
  let K := fun (p : ℕ) (b : SonicParameter → CollisionCoefficients n) (s : SonicParameter) =>
    velocityConvolutionKernel (bgkConvolutionWeight (sonicNaturalState n s.val) p (b s) i)
  have hi (p : ℕ) (b : SonicParameter → CollisionCoefficients n) (s : SonicParameter) : Integrable (K p b s) :=
    bgkConvolutionKernel_integrable (sonicNaturalState_temperature_pos s.property) p (b s) i
  have hw (p : ℕ) (b : SonicParameter → CollisionCoefficients n) (s : SonicParameter) :
      Integrable (fun t => ‖K p b s t‖ * |t| ^ r) :=
    velocityConvolutionKernel_norm_moment_integrable (continuous_bgkConvolutionWeight _ _ _ _) r
      (bgkConvolutionWeight_moment_integrable (sonicNaturalState_temperature_pos s.property) p r (b s) i)
  exact kernelMoment_difference_tendsto_sub r
    (fun s => (hi 1 Q s).aestronglyMeasurable) (fun s => (hi 2 P s).aestronglyMeasurable)
    (hi 1 Q m).aestronglyMeasurable (hi 2 P m).aestronglyMeasurable
    (fun s => kernelMoment_sub_integrable r (hi 1 Q s).aestronglyMeasurable (hi 1 Q m).aestronglyMeasurable (hw 1 Q s) (hw 1 Q m))
    (fun s => kernelMoment_sub_integrable r (hi 2 P s).aestronglyMeasurable (hi 2 P m).aestronglyMeasurable (hw 2 P s) (hw 2 P m))
    (sonicBgkKernel_tendsto_moment n hQ m 1 r i) (sonicBgkKernel_tendsto_moment n hP m 2 r i)

theorem sonicConvolutionKernel_norm_moment_integrable {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) (i : CollisionIndex n) (r : ℕ) :
    Integrable (fun t => ‖sonicConvolutionKernel η hc a i t‖ * |t| ^ r) := by
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_abs] using
    (sonicConvolutionKernel_all_moments η hc a i r).norm

theorem sonicConvolutionKernel_integrable {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2)
    (a : CollisionCoefficients n) (i : CollisionIndex n) : Integrable (sonicConvolutionKernel η hc a i) := by
  simpa only [pow_zero, Complex.ofReal_one, mul_one] using sonicConvolutionKernel_all_moments η hc a i 0

/-- The actual full collision-operator kernel is continuous in every
absolute displacement moment, in operator norm. -/
theorem sonicConvolutionOperator_tendsto_moment (n : ℕ) (m : SonicParameter) (r : ℕ) :
    Tendsto (fun s : SonicParameter => ∫ t,
      ‖sonicConvolutionOperator (sonicNaturalState n s.val) (sonicNaturalState_temperature_pos s.property) t -
        sonicConvolutionOperator (sonicNaturalState n m.val) (sonicNaturalState_temperature_pos m.property) t‖ * |t| ^ r)
      (𝓝 m) (𝓝 0) := by
  apply collisionKernel_tendsto_moment_of_entries r
    (fun s => (sonicConvolutionOperator_integrable _ _).aestronglyMeasurable)
    (sonicConvolutionOperator_integrable _ _).aestronglyMeasurable
  · intro s j i
    simp only [sub_apply, sonicConvolutionOperator_basis, Pi.sub_apply]
    exact kernelMoment_sub_integrable r
      (sonicConvolutionKernel_integrable _ _ _ _).aestronglyMeasurable
      (sonicConvolutionKernel_integrable _ _ _ _).aestronglyMeasurable
      (sonicConvolutionKernel_norm_moment_integrable _ _ _ _ r)
      (sonicConvolutionKernel_norm_moment_integrable _ _ _ _ r)
  · intro j i
    simp only [sub_apply, sonicConvolutionOperator_basis, Pi.sub_apply]
    exact sonicConvolutionKernel_tendsto_moment n (a := fun _ => Pi.single j 1) continuous_const m r i

theorem sonicConvolutionOperator_norm_moment_integrable {n : ℕ} (η : NaturalState n)
    (hc : 0 < η.2.2) (r : ℕ) :
    Integrable (fun t => ‖sonicConvolutionOperator η hc t‖ * |t| ^ r) := by
  apply (sonicConvolutionOperator_weighted_norm_integrable η hc r).mono'
    ((sonicConvolutionOperator_integrable η hc).aestronglyMeasurable.norm.mul (continuous_abs.pow r).aestronglyMeasurable)
  exact Eventually.of_forall fun t => by
    change ‖‖sonicConvolutionOperator η hc t‖ * |t| ^ r‖ ≤ ‖sonicConvolutionOperator η hc t‖ * (1 + |t|) ^ r
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) (by linarith : |t| ≤ 1 + |t|) r) (norm_nonneg _)

/-- Continuity in the required unweighted-plus-first-moment kernel norm,
including the actual constant part, for every positive sonic mass. -/
theorem sonicFamily_weighted_continuity (n : ℕ) (m : SonicParameter) :
    Tendsto (fun s : SonicParameter =>
      ‖(sonicInfinityEquiv (sonicNaturalState n s.val) (sonicNaturalState_temperature_pos s.property) : CollisionOperator n) -
        (sonicInfinityEquiv (sonicNaturalState n m.val) (sonicNaturalState_temperature_pos m.property) : CollisionOperator n)‖ +
      ∫ t, (1 + |t|) *
        ‖sonicConvolutionOperator (sonicNaturalState n s.val) (sonicNaturalState_temperature_pos s.property) t -
          sonicConvolutionOperator (sonicNaturalState n m.val) (sonicNaturalState_temperature_pos m.property) t‖)
      (𝓝 m) (𝓝 0) := by
  let A := fun s : SonicParameter => (sonicInfinityEquiv (sonicNaturalState n s.val)
    (sonicNaturalState_temperature_pos s.property) : CollisionOperator n)
  let K := fun s : SonicParameter => sonicConvolutionOperator (sonicNaturalState n s.val)
    (sonicNaturalState_temperature_pos s.property)
  have hi (s : SonicParameter) (r : ℕ) : Integrable (fun t => ‖K s t - K m t‖ * |t| ^ r) :=
    kernelMoment_sub_integrable r (sonicConvolutionOperator_integrable _ _).aestronglyMeasurable
      (sonicConvolutionOperator_integrable _ _).aestronglyMeasurable
      (sonicConvolutionOperator_norm_moment_integrable _ _ r) (sonicConvolutionOperator_norm_moment_integrable _ _ r)
  have he (s : SonicParameter) : (∫ t, (1 + |t|) * ‖K s t - K m t‖) =
      (∫ t, ‖K s t - K m t‖ * |t| ^ 0) + ∫ t, ‖K s t - K m t‖ * |t| ^ 1 := by
    rw [← integral_add (hi s 0) (hi s 1)]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by ring
  have hA : Tendsto (fun s => ‖A s - A m‖) (𝓝 m) (𝓝 0) := by
    have hAc : ContinuousAt A m := (continuous_sonicInfinityEquiv n).continuousAt
    have hh := (hAc.sub_const (A m)).norm
    simpa only [A, sub_self, norm_zero] using hh
  change Tendsto (fun s => ‖A s - A m‖ + ∫ t, (1 + |t|) * ‖K s t - K m t‖) _ _
  simp_rw [he]
  simpa only [add_zero] using hA.add
    ((sonicConvolutionOperator_tendsto_moment n m 0).add (sonicConvolutionOperator_tendsto_moment n m 1))

/-- A nontrivial closed interval starting at the physical sonic threshold
lies in the already proved positive sonic family. -/
theorem exists_sonic_closed_interval (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ), 0 < m := by
  refine ⟨1, zero_lt_one, fun m hm => ?_⟩
  exact (upstreamSpeed_sonic n).1.trans_le hm.1

end BGK


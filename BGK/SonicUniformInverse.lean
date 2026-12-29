module

public import BGK.FluxSonicFamilyContinuity
public import BGK.WeightedInversePerturbation
public import BGK.SonicSlowScale

/-! # Uniform bounds for the actual sonic convolution inverses -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

/-- A neighborhood in the positive sonic family contains a nontrivial
closed interval starting at the requested positive mass. -/
theorem sonic_eventually_closed_interval (m₀ : SonicParameter) (P : SonicParameter → Prop)
    (hP : ∀ᶠ m in 𝓝 m₀, P m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m ∈ Icc m₀.val (m₀.val + δ), ∃ hm : 0 < m, P ⟨m, hm⟩ := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hP
  refine ⟨ε / 2, half_pos hε, fun m hm => ⟨m₀.property.trans_le hm.1, ?_⟩⟩
  apply hb
  change dist m m₀.val < ε
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hm.1)]
  linarith [hm.2]

theorem sonicInverseConvolution_eventually_bounded (n : ℕ) (m : SonicParameter) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : SonicParameter in 𝓝 m,
      (sonicInverseConvolution (sonicNaturalState n s.val)
        (sonicNaturalState_temperature_pos s.property)).weightedNorm 1 ≤ C := by
  apply PolynomialConvolution.eventually_weighted_inverse_bound 1
    (fun s : SonicParameter => sonicForwardConvolution (sonicNaturalState n s.val)
      (sonicNaturalState_temperature_pos s.property))
    (fun s : SonicParameter => sonicInverseConvolution (sonicNaturalState n s.val)
      (sonicNaturalState_temperature_pos s.property)) m (sonicForwardConvolution_weighted_continuity n m)
  · intro s k
    rw [sonicForwardConvolution_symbol, sonicInverseConvolution_symbol]
    apply ContinuousLinearMap.ext
    intro a
    exact sonicSymbolInverse_right (sonicNaturalState n s.val) (sonicNaturalState_temperature_pos s.property) (2 * Real.pi * k) a
  · intro s k
    rw [sonicForwardConvolution_symbol, sonicInverseConvolution_symbol]
    apply ContinuousLinearMap.ext
    intro a
    exact sonicSymbolInverse_left (sonicNaturalState n s.val) (sonicNaturalState_temperature_pos s.property) (2 * Real.pi * k) a

theorem fluxSonicInverseConvolution_eventually_bounded (n : ℕ) (m : SonicParameter) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : SonicParameter in 𝓝 m,
      (fluxSonicInverseConvolution (n := n) s.property).weightedNorm 1 ≤ C := by
  apply PolynomialConvolution.eventually_weighted_inverse_bound 1
    (fun s : SonicParameter => fluxSonicConvolution (n := n) s.property)
    (fun s : SonicParameter => fluxSonicInverseConvolution (n := n) s.property) m
      (fluxSonicConvolution_weighted_continuity n m)
  · intro s k
    rw [fluxSonicConvolution_symbol, fluxSonicInverseConvolution_symbol]
    apply ContinuousLinearMap.ext
    intro w
    exact (fluxSonicMatrixEquiv s.property _).apply_symm_apply w
  · intro s k
    rw [fluxSonicConvolution_symbol, fluxSonicInverseConvolution_symbol]
    apply ContinuousLinearMap.ext
    intro w
    exact (fluxSonicMatrixEquiv s.property _).symm_apply_apply w

/-- A common bound for both existing weighted inverses throughout an actual
closed sonic parameter interval. The bounds are on kernels, not frequencies. -/
theorem exists_sonic_uniform_inverse_interval (n : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ), ∃ hm : 0 < m,
        (sonicInverseConvolution (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm)).weightedNorm 1 ≤ C ∧
        (fluxSonicInverseConvolution (n := n) hm).weightedNorm 1 ≤ C := by
  let m₀ : SonicParameter := ⟨upstreamSpeed n 1, (upstreamSpeed_sonic n).1⟩
  obtain ⟨C₁, hC₁, h₁⟩ := sonicInverseConvolution_eventually_bounded n m₀
  obtain ⟨C₂, hC₂, h₂⟩ := fluxSonicInverseConvolution_eventually_bounded n m₀
  have he : ∀ᶠ s : SonicParameter in 𝓝 m₀,
      (sonicInverseConvolution (sonicNaturalState n s.val) (sonicNaturalState_temperature_pos s.property)).weightedNorm 1 ≤ C₁ + C₂ ∧
      (fluxSonicInverseConvolution (n := n) s.property).weightedNorm 1 ≤ C₁ + C₂ := by
    filter_upwards [h₁, h₂] with s hs₁ hs₂
    constructor <;> linarith
  obtain ⟨δ, hδ, hp⟩ := sonic_eventually_closed_interval m₀ _ he
  exact ⟨δ, C₁ + C₂, hδ, add_pos hC₁ hC₂, hp⟩

/-- The zeroth and first kernel moments are controlled by the weighted norm. -/
theorem PolynomialConvolution.firstMoment_le_weightedNorm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (K : PolynomialConvolution E) :
    (∫ t, ‖K.density t‖ * |t|) ≤ K.weightedNorm 1 := by
  have hi : Integrable (fun t => ‖K.density t‖ * |t|) := by
    convert (K.moments 1).sub K.integrable.norm using 1
    funext t
    dsimp only [Pi.sub_apply]
    ring
  have hh : (∫ t, ‖K.density t‖ * |t|) ≤ ∫ t, ‖K.density t‖ * (1 + |t|) ^ 1 :=
    integral_mono hi (K.moments 1) (fun t => by
      dsimp only
      rw [pow_one]
      nlinarith [norm_nonneg (K.density t)])
  exact hh.trans (le_add_of_nonneg_left (norm_nonneg _))

/-- Parameter-uniform slow-scale error for the actual natural-coordinate inverse. -/
theorem exists_sonic_uniform_slow_error (n : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ), ∃ hm : 0 < m,
        ∀ (f f' : ℝ →ᵇ CollisionCoefficients n), (∀ x, HasDerivAt f (f' x) x) → ∀ a z : ℝ,
          ‖(sonicInfinityEquiv (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm)).symm (f z) +
            (∫ t, sonicInverseConvolutionOperator (sonicNaturalState n m)
              (sonicNaturalState_temperature_pos hm) t (f (z - a * t))) -
            sonicSymbolInverseCLM (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm) 0 (f z)‖ ≤
              |a| * C * ‖f'‖ := by
  obtain ⟨δ, C, hδ, hC, hb⟩ := exists_sonic_uniform_inverse_interval n
  refine ⟨δ, C, hδ, hC, fun m hm => ?_⟩
  obtain ⟨hm', hN, _⟩ := hb m hm
  refine ⟨hm', fun f f' hd a z => ?_⟩
  have hM : sonicInverseFirstMoment (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm') ≤ C :=
    (PolynomialConvolution.firstMoment_le_weightedNorm
      (sonicInverseConvolution (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm'))).trans hN
  exact (sonicInverse_slow_error (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm') f f' hd a z).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (abs_nonneg a)) (norm_nonneg _))

end BGK

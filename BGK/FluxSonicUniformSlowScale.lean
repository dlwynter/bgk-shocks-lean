module

public import BGK.SonicUniformInverse

/-! # Uniform weighted real physical inverse and slow-scale error -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

theorem fluxRealConvolution_weighted_bound (K : PolynomialConvolution ComplexFluxState) :
    ‖fluxRealOperatorL K.constant‖ +
      (∫ t, ‖fluxRealOperatorL (K.density t)‖ * (1 + |t|)) ≤
        ‖fluxRealOperatorL‖ * K.weightedNorm 1 := by
  have hi : (∫ t, ‖fluxRealOperatorL (K.density t)‖ * (1 + |t|)) ≤
      ‖fluxRealOperatorL‖ * ∫ t, ‖K.density t‖ * (1 + |t|) := by
    rw [← integral_const_mul]
    apply integral_mono
      (by simpa only [pow_one] using fluxRealConvolutionL_weighted_integrable K 1)
      (by simpa only [pow_one] using (K.moments 1).const_mul ‖fluxRealOperatorL‖)
    intro t
    dsimp only
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (fluxRealOperatorL.le_opNorm _) (by positivity)
  have hA := fluxRealOperatorL.le_opNorm K.constant
  simp only [PolynomialConvolution.weightedNorm, pow_one]
  nlinarith

theorem fluxRealConvolution_first_moment_integrable (K : PolynomialConvolution ComplexFluxState) :
    Integrable (fun t => ‖fluxRealOperatorL (K.density t)‖ * |t|) := by
  convert (fluxRealConvolutionL_weighted_integrable K 1).sub (fluxRealConvolutionL_integrable K).norm using 1
  funext t
  dsimp only [Pi.sub_apply]
  ring

theorem fluxRealConvolution_first_moment_bound (K : PolynomialConvolution ComplexFluxState) :
    (∫ t, ‖fluxRealOperatorL (K.density t)‖ * |t|) ≤ ‖fluxRealOperatorL‖ * K.weightedNorm 1 := by
  have hi : (∫ t, ‖fluxRealOperatorL (K.density t)‖ * |t|) ≤
      ∫ t, ‖fluxRealOperatorL (K.density t)‖ * (1 + |t|) := by
    apply integral_mono (fluxRealConvolution_first_moment_integrable K)
      (by simpa only [pow_one] using fluxRealConvolutionL_weighted_integrable K 1)
    intro t
    dsimp only
    nlinarith [norm_nonneg (fluxRealOperatorL (K.density t))]
  exact (hi.trans (le_add_of_nonneg_left (norm_nonneg (fluxRealOperatorL K.constant)))).trans
    (fluxRealConvolution_weighted_bound K)

/-- The real physical inverse's exact spatial mass is its zero-frequency
matrix, without a Fourier-mode restriction on the paths. -/
theorem fluxSonicPhysicalInverse_mass {n : ℕ} {m : ℝ} (hm : 0 < m) :
    fluxRealOperatorL (fluxSonicInverseConvolution (n := n) hm).constant +
      (∫ t, fluxRealOperatorL ((fluxSonicInverseConvolution (n := n) hm).density t)) =
        fluxRealOperatorL ((fluxSonicMatrixEquiv (n := n) hm 0).symm : FluxOperator) := by
  rw [fluxRealOperatorL.integral_comp_comm (fluxSonicInverseConvolution (n := n) hm).integrable,
    ← map_add, fluxSonicInverseConvolution_mass]

theorem fluxSonicPhysicalInverse_slow_error {n : ℕ} {m : ℝ} (hm : 0 < m)
    (f f' : ℝ →ᵇ FluxState) (hd : ∀ x, HasDerivAt f (f' x) x) (a z : ℝ) :
    ‖fluxRealOperatorL (fluxSonicInverseConvolution (n := n) hm).constant (f z) +
      (∫ t, fluxRealOperatorL ((fluxSonicInverseConvolution (n := n) hm).density t) (f (z - a * t))) -
      fluxRealOperatorL ((fluxSonicMatrixEquiv (n := n) hm 0).symm : FluxOperator) (f z)‖ ≤
        |a| * (‖fluxRealOperatorL‖ * (fluxSonicInverseConvolution (n := n) hm).weightedNorm 1) * ‖f'‖ := by
  rw [← fluxSonicPhysicalInverse_mass hm, add_apply]
  have he {A B C : FluxState} : A + B - (A + C) = B - C := by abel
  rw [he]
  exact (operatorKernel_slow_error_of_hasDerivAt
    (fluxRealConvolutionL_integrable (fluxSonicInverseConvolution (n := n) hm))
    (fluxRealConvolution_first_moment_integrable (fluxSonicInverseConvolution (n := n) hm)) f f' hd a z).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (fluxRealConvolution_first_moment_bound _) (abs_nonneg a)) (norm_nonneg _))

/-- On one nontrivial closed sonic interval, the same constant bounds the
real physical inverse's constant-plus-first-moment norm and its slow-scale
error for every bounded C1 path. All kernels are the existing actual inverse. -/
theorem exists_fluxSonic_uniform_inverse_and_slow_error (n : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ), ∃ hm : 0 < m,
        (‖fluxRealOperatorL (fluxSonicInverseConvolution (n := n) hm).constant‖ +
          (∫ t, (1 + |t|) * ‖fluxRealOperatorL ((fluxSonicInverseConvolution (n := n) hm).density t)‖) ≤ C) ∧
        ∀ (f f' : ℝ →ᵇ FluxState), (∀ x, HasDerivAt f (f' x) x) → ∀ a z : ℝ,
          ‖fluxRealOperatorL (fluxSonicInverseConvolution (n := n) hm).constant (f z) +
            (∫ t, fluxRealOperatorL ((fluxSonicInverseConvolution (n := n) hm).density t) (f (z - a * t))) -
            fluxRealOperatorL ((fluxSonicMatrixEquiv (n := n) hm 0).symm : FluxOperator) (f z)‖ ≤
              |a| * C * ‖f'‖ := by
  obtain ⟨δ, C₀, hδ, hC₀, hb⟩ := exists_sonic_uniform_inverse_interval n
  let C := (‖fluxRealOperatorL‖ + 1) * C₀
  have hC : 0 < C := mul_pos (by positivity) hC₀
  refine ⟨δ, C, hδ, hC, fun m hm => ?_⟩
  obtain ⟨hm', _, hN⟩ := hb m hm
  have hbound : ‖fluxRealOperatorL‖ * (fluxSonicInverseConvolution (n := n) hm').weightedNorm 1 ≤ C := by
    have hh := mul_le_mul_of_nonneg_left hN (norm_nonneg fluxRealOperatorL)
    dsimp only [C]
    nlinarith
  refine ⟨hm', ?_, fun f f' hd a z => ?_⟩
  · simpa only [mul_comm] using (fluxRealConvolution_weighted_bound
      (fluxSonicInverseConvolution (n := n) hm')).trans hbound
  · exact (fluxSonicPhysicalInverse_slow_error hm' f f' hd a z).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound (abs_nonneg a)) (norm_nonneg _))

end BGK

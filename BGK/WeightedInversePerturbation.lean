module

public import BGK.PolynomialConvolutionContinuity

/-! # Uniform weighted bounds for already constructed convolution inverses

All inverses here already have integrable weighted kernels. The resolvent
identity and absorption give local bounds directly, without constructing a
second inverse or assuming a bound on the existing kernels.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
namespace PolynomialConvolution

/-- The resolvent identity is an identity of spatial weighted kernels,
through the injectivity of their integrable Fourier representations. -/
theorem weightedNorm_inverse_resolvent (q : ℕ) (H J H₀ J₀ : PolynomialConvolution E)
    (hHJ : ∀ k, H.symbol k * J.symbol k = 1)
    (hJ₀H₀ : ∀ k, J₀.symbol k * H₀.symbol k = 1) :
    (J.diff J₀).weightedNorm q = ((J₀.prod (H₀.diff H)).prod J).weightedNorm q := by
  apply weightedNorm_congr
  intro k
  rw [symbol_diff, symbol_prod, symbol_prod, symbol_diff, mul_sub, sub_mul,
    hJ₀H₀, one_mul, mul_assoc, hHJ, mul_one]

theorem weightedNorm_inverse_le (q : ℕ) (H J H₀ J₀ : PolynomialConvolution E)
    (hHJ : ∀ k, H.symbol k * J.symbol k = 1)
    (hJ₀H₀ : ∀ k, J₀.symbol k * H₀.symbol k = 1) :
    J.weightedNorm q ≤ J₀.weightedNorm q +
      J₀.weightedNorm q * (H₀.diff H).weightedNorm q * J.weightedNorm q := by
  have hd : (J.diff J₀).weightedNorm q ≤
      J₀.weightedNorm q * (H₀.diff H).weightedNorm q * J.weightedNorm q := by
    rw [weightedNorm_inverse_resolvent q H J H₀ J₀ hHJ hJ₀H₀]
    exact (weightedNorm_prod_le q _ _).trans
      (mul_le_mul_of_nonneg_right (weightedNorm_prod_le q _ _) (weightedNorm_nonneg q J))
  have hh := weightedNorm_le_diff_add q J J₀
  linarith

/-- A small forward-kernel perturbation controls the existing inverse's
constant and weighted spatial kernel together. -/
theorem weightedNorm_inverse_le_twice (q : ℕ) (H J H₀ J₀ : PolynomialConvolution E)
    (hHJ : ∀ k, H.symbol k * J.symbol k = 1)
    (hJ₀H₀ : ∀ k, J₀.symbol k * H₀.symbol k = 1)
    (hsmall : J₀.weightedNorm q * (H₀.diff H).weightedNorm q ≤ 1 / 2) :
    J.weightedNorm q ≤ 2 * J₀.weightedNorm q := by
  have hh := weightedNorm_inverse_le q H J H₀ J₀ hHJ hJ₀H₀
  have hm := mul_le_mul_of_nonneg_right hsmall (weightedNorm_nonneg q J)
  linarith

/-- Local boundedness follows from actual forward weighted continuity;
no inverse continuity hypothesis is used. -/
theorem eventually_weighted_inverse_bound {X : Type*} [TopologicalSpace X]
    (q : ℕ) (H J : X → PolynomialConvolution E) (x₀ : X)
    (hH : Tendsto (fun x => ((H x).diff (H x₀)).weightedNorm q) (𝓝 x₀) (𝓝 0))
    (hHJ : ∀ x k, (H x).symbol k * (J x).symbol k = 1)
    (hJH : ∀ x k, (J x).symbol k * (H x).symbol k = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 x₀, (J x).weightedNorm q ≤ C := by
  have ht := hH.const_mul ((J x₀).weightedNorm q)
  simp only [mul_zero] at ht
  have hev : ∀ᶠ x in 𝓝 x₀,
      (J x₀).weightedNorm q * ((H x).diff (H x₀)).weightedNorm q < 1 / 2 :=
    ht.eventually (gt_mem_nhds (by norm_num))
  refine ⟨2 * (J x₀).weightedNorm q + 1, by have := weightedNorm_nonneg q (J x₀); linarith, ?_⟩
  filter_upwards [hev] with x hx
  have hsmall : (J x₀).weightedNorm q * ((H x₀).diff (H x)).weightedNorm q ≤ 1 / 2 := by
    rw [weightedNorm_diff_comm]
    exact hx.le
  have hb := weightedNorm_inverse_le_twice q (H x) (J x) (H x₀) (J x₀) (hHJ x) (hJH x₀) hsmall
  linarith

end PolynomialConvolution
end BGK

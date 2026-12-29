module

public import BGK.SonicFamilyChart
public import BGK.PolynomialConvolutionContinuity

/-! # Weighted continuity of the corrected physical sonic factor -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

/-- The previously constructed actual Gaussian convolution, in its natural coordinates. -/
def sonicForwardConvolution {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :
    PolynomialConvolution (CollisionCoefficients n) where
  constant := sonicInfinityEquiv η hc
  density := sonicConvolutionOperator η hc
  integrable := sonicConvolutionOperator_integrable η hc
  moments := sonicConvolutionOperator_weighted_norm_integrable η hc

def sonicInverseConvolution {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) :
    PolynomialConvolution (CollisionCoefficients n) where
  constant := (sonicInfinityEquiv η hc).symm
  density := sonicInverseConvolutionOperator η hc
  integrable := sonicInverseConvolutionOperator_integrable η hc
  moments := sonicInverseConvolutionOperator_weighted_norm_integrable η hc

theorem sonicForwardConvolution_symbol {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (k : ℝ) :
    (sonicForwardConvolution η hc).symbol k = sonicSymbolCLM η hc (2 * Real.pi * k) :=
  sonicConvolutionOperator_fourier η hc k

theorem sonicInverseConvolution_symbol {n : ℕ} (η : NaturalState n) (hc : 0 < η.2.2) (k : ℝ) :
    (sonicInverseConvolution η hc).symbol k = sonicSymbolInverseCLM η hc (2 * Real.pi * k) :=
  sonicInverseConvolutionOperator_fourier η hc k

theorem sonicForwardConvolution_weighted_continuity (n : ℕ) (m : SonicParameter) :
    Tendsto (fun s : SonicParameter =>
      ((sonicForwardConvolution (sonicNaturalState n s.val) (sonicNaturalState_temperature_pos s.property)).diff
        (sonicForwardConvolution (sonicNaturalState n m.val) (sonicNaturalState_temperature_pos m.property))).weightedNorm 1)
      (𝓝 m) (𝓝 0) := by
  simpa only [PolynomialConvolution.weightedNorm, PolynomialConvolution.diff, sonicForwardConvolution,
    pow_one, mul_comm] using sonicFamily_weighted_continuity n m

theorem continuous_fluxSonicForwardTransport (n : ℕ) :
    Continuous (fun m : SonicParameter => fluxSonicForwardTransport (n := n) m.property) := by
  unfold fluxSonicForwardTransport fluxOperatorSandwich
  exact continuous_const.clm_comp
    (((ContinuousLinearMap.compL ℂ ComplexFluxState (CollisionCoefficients n) (CollisionCoefficients n)).flip).continuous.comp
      (continuous_sonicFluxChartCLM n))

theorem continuous_fluxSonicInverseTransport (n : ℕ) :
    Continuous (fun m : SonicParameter => fluxSonicInverseTransport (n := n) m.property) := by
  unfold fluxSonicInverseTransport fluxOperatorSandwich
  exact (((ContinuousLinearMap.compL ℂ ComplexFluxState (CollisionCoefficients n) ComplexFluxState).continuous.comp
    (continuous_sonicFluxChartDecode n))).clm_comp continuous_const

theorem fluxSonicForwardBase_weighted_continuity (n : ℕ) (m : SonicParameter) :
    Tendsto (fun s : SonicParameter => ((fluxSonicForwardBase (n := n) s.property).diff
      (fluxSonicForwardBase (n := n) m.property)).weightedNorm 1) (𝓝 m) (𝓝 0) := by
  have he (s : SonicParameter) : fluxSonicForwardBase (n := n) s.property =
      (sonicForwardConvolution (sonicNaturalState n s.val) (sonicNaturalState_temperature_pos s.property)).map
        (fluxSonicForwardTransport (n := n) s.property) := rfl
  simp_rw [he]
  exact PolynomialConvolution.tendsto_map_difference 1
    (fun s : SonicParameter => fluxSonicForwardTransport (n := n) s.property)
    (fluxSonicForwardTransport (n := n) m.property)
    (fun s : SonicParameter => sonicForwardConvolution (sonicNaturalState n s.val) (sonicNaturalState_temperature_pos s.property))
    (sonicForwardConvolution (sonicNaturalState n m.val) (sonicNaturalState_temperature_pos m.property))
    (continuous_fluxSonicForwardTransport n).continuousAt (sonicForwardConvolution_weighted_continuity n m)

/-- The exponential shear that corrects noncenter leakage also varies in the
actual weighted kernel norm. -/
theorem fluxExponentialShear_weighted_continuity (n : ℕ) (m : SonicParameter) (c : ℂ) (q : ℕ) :
    Tendsto (fun s : SonicParameter => ((fluxExponentialShear (n := n) s.property c).diff
      (fluxExponentialShear (n := n) m.property c)).weightedNorm q) (𝓝 m) (𝓝 0) := by
  let A := fun s : SonicParameter => (sonicChartShear (n := n) s.property (-2 * c) : FluxOperator)
  let N := fun s : SonicParameter => c • sonicChartLeakOperator (n := n) s.property
  have hA : ContinuousAt A m := (continuous_sonicChartShear n (-2 * c)).continuousAt
  have hN : ContinuousAt N m := ((continuous_sonicChartLeakOperator n).const_smul c).continuousAt
  have he (s : SonicParameter) :
      ((fluxExponentialShear (n := n) s.property c).diff (fluxExponentialShear (n := n) m.property c)).weightedNorm q =
        ‖A s - A m‖ + ‖N s - N m‖ * ∫ t, |characteristicKernel (-1) t| * (1 + |t|) ^ q := by
    unfold PolynomialConvolution.weightedNorm
    change ‖A s - A m‖ + (∫ t,
      ‖(characteristicKernel (-1) t : ℂ) • N s - (characteristicKernel (-1) t : ℂ) • N m‖ * (1 + |t|) ^ q) = _
    congr 1
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      dsimp only
      rw [← smul_sub (characteristicKernel (-1) t : ℂ) (N s) (N m), norm_smul, Complex.norm_real, Real.norm_eq_abs]
      ring
  simp_rw [he]
  simpa only [sub_self, norm_zero, zero_mul, add_zero] using
    ((hA.sub_const (A m)).norm).add (((hN.sub_const (N m)).norm).mul_const
      (∫ t, |characteristicKernel (-1) t| * (1 + |t|) ^ q))

/-- Continuity of the actual physical flux-chart factor in precisely the
constant plus unweighted and first weighted kernel moment norm. -/
theorem fluxSonicConvolution_weighted_continuity (n : ℕ) (m : SonicParameter) :
    Tendsto (fun s : SonicParameter => ((fluxSonicConvolution (n := n) s.property).diff
      (fluxSonicConvolution (n := n) m.property)).weightedNorm 1) (𝓝 m) (𝓝 0) :=
  PolynomialConvolution.tendsto_prod_difference 1 _ _ _ _
    (fluxSonicForwardBase_weighted_continuity n m) (fluxExponentialShear_weighted_continuity n m 1 1)

/-- The physical sonic threshold has a nontrivial closed interval on which
all coordinate maps and the actual weighted factor vary continuously. -/
theorem exists_sonic_weighted_continuity_interval (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ),
      ∃ hm : 0 < m,
        ContinuousAt (fun s : SonicParameter => fluxSonicForwardTransport (n := n) s.property) ⟨m, hm⟩ ∧
        ContinuousAt (fun s : SonicParameter => fluxSonicInverseTransport (n := n) s.property) ⟨m, hm⟩ ∧
        ContinuousAt (fun s : SonicParameter => (fluxKernelProjection (sonicNaturalState n s.val) (sonicNaturalState_temperature_pos s.property)).toContinuousLinearMap) ⟨m, hm⟩ ∧
        Tendsto (fun s : SonicParameter => ((fluxSonicConvolution (n := n) s.property).diff
          (fluxSonicConvolution (n := n) hm)).weightedNorm 1) (𝓝 (⟨m, hm⟩ : SonicParameter)) (𝓝 0) := by
  obtain ⟨δ, hδ, hp⟩ := exists_sonic_closed_interval n
  refine ⟨δ, hδ, fun m hm => ⟨hp m hm, ?_, ?_, ?_, ?_⟩⟩
  · exact (continuous_fluxSonicForwardTransport n).continuousAt
  · exact (continuous_fluxSonicInverseTransport n).continuousAt
  · exact (continuous_sonicFluxKernelProjection n).continuousAt
  · exact fluxSonicConvolution_weighted_continuity n ⟨m, hp m hm⟩

end BGK

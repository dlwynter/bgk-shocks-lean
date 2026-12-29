module

public import Mathlib.Analysis.Distribution.Sobolev

/-! # An order-two Sobolev criterion for an integrable Fourier kernel -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory TemperedDistribution FourierTransform
open scoped Topology SchwartzMap Laplacian

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem besselPotential_two_eq (f : 𝓢'(E, F)) :
    besselPotential E F 2 f = f - ((2 * Real.pi) ^ 2)⁻¹ • Δ f := by
  have hadd : fourierMultiplierCLM F (fun x : E => ((1 + ‖x‖ ^ 2 : ℝ) : ℂ)) f =
      f + fourierMultiplierCLM F (fun x : E => ((‖x‖ ^ 2 : ℝ) : ℂ)) f := by
    have he : (fun x : E => ((1 + ‖x‖ ^ 2 : ℝ) : ℂ)) =
        (fun _ : E => (1 : ℂ)) + (fun x : E => ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
      ext x
      simp
    rw [he, fourierMultiplierCLM_apply, smulLeftCLM_add (by fun_prop) (by fun_prop)]
    simp [fourierMultiplierCLM_apply, FourierTransform.fourierInv_add]
  have hscalar : ((2 * Real.pi) ^ 2)⁻¹ * (-(2 * Real.pi) ^ 2) = (-1 : ℝ) := by
    have hp : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  simp only [besselPotential, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  rw [hadd, laplacian_eq_fourierMultiplierCLM, smul_smul, hscalar, neg_one_smul, sub_neg_eq_add]

theorem memSobolev_two_of_laplacian_L2 (f : 𝓢'(E, F))
    (u v : Lp F 2 (volume : Measure E)) (hu : f = u) (hv : Δ f = v) :
    MemSobolev 2 2 f := by
  refine ⟨u - ((2 * Real.pi) ^ 2)⁻¹ • v, ?_⟩
  rw [besselPotential_two_eq, hv, hu]
  change _ = Lp.toTemperedDistributionCLM F volume 2 _
  rw [map_sub, ContinuousLinearMap.map_smul_of_tower]
  rfl

/-- A square-integrable distribution with square-integrable Laplacian has
an integrable Fourier transform in dimensions below four. -/
theorem fourier_memL1_of_laplacian_L2 (hd : Module.finrank ℝ E < 4)
    (f : 𝓢'(E, F)) (u v : Lp F 2 (volume : Measure E))
    (hu : f = u) (hv : Δ f = v) :
    ∃ w : Lp F 1 (volume : Measure E), 𝓕 f = (w : 𝓢'(E, F)) := by
  apply (memSobolev_two_of_laplacian_L2 f u v hu hv).fourier_memL1
  exact_mod_cast hd

end BGK

module

public import BGK.CharacteristicKernel
public import BGK.KineticFourierModes

/-! # Fourier transform of the actual characteristic density
The convention is exp(-i k r), matching the previously verified BGK symbol.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

theorem characteristicKernel_fourier_integrable {v : ℝ} (hv : v ≠ 0) (k : ℝ) :
    Integrable (fun r => characteristicKernel v r • complexMode k (-r)) := by
  rw [characteristicKernel_smul_integrable_iff hv]
  simpa only [one_mul, zero_sub, Complex.real_smul] using complexMode_transport_integrable 1 k v 0

theorem characteristicKernel_fourier {v : ℝ} (hv : v ≠ 0) (k : ℝ) :
    (∫ r, characteristicKernel v r • complexMode k (-r)) = characteristicResolvent (k * v) := by
  rw [characteristicKernel_smul_integral hv]
  have hh := complexTransportAverage_mode 1 k v 0
  unfold complexTransportAverage at hh
  simpa only [one_mul, zero_sub, Complex.real_smul, complexMode, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero] using hh

end BGK

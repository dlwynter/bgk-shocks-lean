module

public import BGK.FluxSonicPathFactorization
public import BGK.LongitudinalGaussian

/-! # The chart sonic symbol and the correction to the actual sonic inverse -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

/-- Fourier multiplier of the actual forward resolvent minus identity. -/
def centerResolventMultiplier (k : ℝ) : ℂ := Complex.I * (k : ℂ) / (1 - Complex.I * (k : ℂ))

theorem kineticSymbol_sonicCenter {n : ℕ} {m : ℝ} (hm : 0 < m) (k : ℝ) :
    kineticSymbol (sonicNaturalState n m) k (sonicCenterCoefficients n m) =
      centerResolventMultiplier k • centerSymbol (sonicNaturalState n m) k (sonicCenterCoefficients n m) := by
  have hh := centerSymbol_identity (sonicNaturalState_temperature_pos (n := n) hm) k (sonicCenterCoefficients n m)
  rw [sonicCenterCoefficients_zero_flux hm, sub_zero] at hh
  funext i
  have hi := congrFun hh i
  simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
  unfold centerResolventMultiplier
  field_simp [kineticSymbolPrefactor_ne k]
  linear_combination -hi

/-- The genuine three chart columns, with the center column regularized. -/
def fluxSonicSymbolL {n : ℕ} {m : ℝ} (hm : 0 < m) (k : ℝ) :
    ComplexFluxState →ₗ[ℂ] CollisionCoefficients n :=
  let Q : ComplexFluxState →ₗ[ℂ] ComplexFluxState :=
    (0 : ComplexFluxState →ₗ[ℂ] ℂ).prod (LinearMap.snd ℂ ℂ (ℂ × ℂ))
  (kineticSymbolL (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm) k).comp
    ((sonicFluxChartL n m).comp Q) +
    (LinearMap.fst ℂ ℂ (ℂ × ℂ)).smulRight
      (centerSymbol (sonicNaturalState n m) k (sonicCenterCoefficients n m))

/-- The raw chart projection is corrected by a triangular shear; it is
not identified with the Gaussian orthogonal projection. -/
theorem fluxSonicSymbol_correction {n : ℕ} {m : ℝ} (hm : 0 < m) (k : ℝ)
    (w : ComplexFluxState) :
    fluxSonicSymbolL hm k w = sonicSymbolL (sonicNaturalState n m)
      (sonicNaturalState_temperature_pos hm) k
        (sonicFluxChartL n m (sonicChartShear (n := n) hm (centerResolventMultiplier k - 1) w)) := by
  let η := sonicNaturalState n m
  let r := sonicCenterCoefficients n m
  let c := sonicChartCenterLeak (n := n) hm w
  let z := centerResolventMultiplier k
  have hchart : sonicFluxChartL n m (sonicChartShear (n := n) hm (z - 1) w) =
      sonicFluxChartL n m (0, w.2) + (w.1 + (z - 1) * c) • r := by
    change (w.1 + (z - 1) * c) • r + w.2.1 • sonicMassFluxCoefficients n m +
      w.2.2 • sonicPressureCoefficients n m = _
    simp only [sonicFluxChartL, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, zero_add]
    abel
  have hproj := sonicFluxChartL_projection (n := n) hm (sonicChartShear (n := n) hm (z - 1) w)
  change fluxKernelProjection η (sonicNaturalState_temperature_pos hm)
      (sonicFluxChartL n m (sonicChartShear (n := n) hm (z - 1) w)) =
      (w.1 + (z - 1) * c + c) • r at hproj
  rw [sonicSymbolL_apply, hproj, hchart]
  have hL : kineticSymbol η k
      (sonicFluxChartL n m (0, w.2) + (w.1 + (z - 1) * c) • r - (w.1 + (z - 1) * c + c) • r) =
      kineticSymbol η k (sonicFluxChartL n m (0, w.2)) - c • kineticSymbol η k r := by
    have he : sonicFluxChartL n m (0, w.2) + (w.1 + (z - 1) * c) • r -
        (w.1 + (z - 1) * c + c) • r = sonicFluxChartL n m (0, w.2) - c • r := by
      funext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he]
    exact ((kineticSymbolL η (sonicNaturalState_temperature_pos hm) k).map_sub _ _).trans
      (by rw [map_smul]; rfl)
  have hC (t : ℂ) : centerSymbol η k (t • r) = t • centerSymbol η k r :=
    (centerSymbolL η (sonicNaturalState_temperature_pos hm) k).map_smul t r
  rw [hL, hC, kineticSymbol_sonicCenter hm]
  change kineticSymbol η k (sonicFluxChartL n m (0, w.2)) + w.1 • centerSymbol η k r = _
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only [z]
  ring

/-- The corrected chart factor is injective at every real frequency. -/
theorem fluxSonicSymbol_injective {n : ℕ} {m : ℝ} (hm : 0 < m) (k : ℝ) :
    Function.Injective (fluxSonicSymbolL (n := n) hm k) := by
  intro a b hab
  rw [fluxSonicSymbol_correction hm, fluxSonicSymbol_correction hm] at hab
  apply (sonicChartShear (n := n) hm (centerResolventMultiplier k - 1)).injective
  apply sonicFluxChartL_injective hm
  exact (sonicSymbolL_bijective (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm) k).1 hab

/-- Its zero-frequency columns are the actual second flux and Euler columns. -/
theorem fluxSonicSymbol_zero {n : ℕ} {m : ℝ} (hm : 0 < m) (w : ComplexFluxState) :
    fluxSonicSymbolL hm 0 w =
      -(w.1 • sonicSecondFluxColumn n m) + w.2.1 • sonicMassFluxColumn n m +
        w.2.2 • sonicPressureFluxColumn n m := by
  change kineticSymbol (sonicNaturalState n m) 0 (sonicFluxChartL n m (0, w.2)) +
    w.1 • centerSymbol (sonicNaturalState n m) 0 (sonicCenterCoefficients n m) = _
  rw [kineticSymbol_zero, sonicFluxChartL_flux hm, centerSymbol_zero (sonicNaturalState_temperature_pos hm),
    sonicCenterCoefficients_zero_flux hm, sonicCenterCoefficients_second_flux hm, zero_add, smul_neg]
  abel

/-- The actual chart factor has the unique energy preimage with center
coordinate `D⁻¹`; no inverse entry is assumed. -/
theorem fluxSonicSymbol_zero_energy_solution {n : ℕ} {m : ℝ} (hm : 0 < m) :
    ∃! w : ComplexFluxState,
      fluxSonicSymbolL hm 0 w = collisionEnergyCoefficients n ∧
      w.1 = (weakDiffusion (gasDimension n) m : ℂ)⁻¹ := by
  let D : ℂ := weakDiffusion (gasDimension n) m
  let B : ℂ := sonicMomentumDiffusion (gasDimension n) m
  let w : ComplexFluxState := (D⁻¹, (0, D⁻¹ * B))
  have hw : fluxSonicSymbolL hm 0 w = collisionEnergyCoefficients n := by
    rw [fluxSonicSymbol_zero hm]
    change -(D⁻¹ • sonicSecondFluxColumn n m) + (0 : ℂ) • _ +
      (D⁻¹ * B) • sonicPressureFluxColumn n m = _
    rw [zero_smul, add_zero, mul_smul, ← smul_neg, ← smul_add]
    rw [show -sonicSecondFluxColumn n m + B • sonicPressureFluxColumn n m =
      D • collisionEnergyCoefficients n by simpa only [B, D, sub_eq_add_neg, add_comm] using sonicColumns_diffusion (n := n) hm]
    rw [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (weakDiffusion_pos (gasDimension_ge_one n) m).ne'), one_smul]
  exact ⟨w, ⟨hw, rfl⟩, fun v hv => fluxSonicSymbol_injective hm 0 (hv.1.trans hw.symm)⟩

theorem fluxSonicSymbol_longitudinal {n : ℕ} {m : ℝ} (hm : 0 < m) (k : ℝ)
    (w : ComplexFluxState) : fluxSonicSymbolL hm k w ∈ longitudinalCoefficients n := by
  rw [fluxSonicSymbol_correction hm]
  exact sonicSymbol_longitudinal hm k (sonicFluxChartL_longitudinal hm _)

/-- The full three-by-three chart factor, with actual mass/momentum/energy output. -/
def fluxSonicMatrixL {n : ℕ} {m : ℝ} (hm : 0 < m) (k : ℝ) :
    ComplexFluxState →ₗ[ℂ] ComplexFluxState :=
  (longitudinalExtractL n).comp (fluxSonicSymbolL hm k)

theorem fluxSonicMatrixL_injective {n : ℕ} {m : ℝ} (hm : 0 < m) (k : ℝ) :
    Function.Injective (fluxSonicMatrixL (n := n) hm k) := by
  intro a b hab
  exact fluxSonicSymbol_injective hm k (longitudinalExtractL_inj
    (fluxSonicSymbol_longitudinal hm k a) (fluxSonicSymbol_longitudinal hm k b) hab)

def fluxSonicMatrixEquiv {n : ℕ} {m : ℝ} (hm : 0 < m) (k : ℝ) :
    ComplexFluxState ≃L[ℂ] ComplexFluxState :=
  (LinearEquiv.ofInjectiveEndo (fluxSonicMatrixL (n := n) hm k) (fluxSonicMatrixL_injective (n := n) hm k)).toContinuousLinearEquiv

/-- The inverse is precisely the existing full Gaussian inverse followed by
chart decoding and the inverse of the proved triangular correction. -/
theorem fluxSonicMatrixEquiv_inverse {n : ℕ} {m : ℝ} (hm : 0 < m) (k : ℝ)
    (a : ComplexFluxState) :
    (fluxSonicMatrixEquiv (n := n) hm k).symm a =
      (sonicChartShear (n := n) hm (centerResolventMultiplier k - 1)).symm
        (sonicFluxChartDecode hm
          (sonicSymbolInverseCLM (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm) k
            (longitudinalEmbedL n a))) := by
  apply (fluxSonicMatrixEquiv (n := n) hm k).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change a = longitudinalExtractL n (fluxSonicSymbolL hm k _)
  rw [fluxSonicSymbol_correction hm, ContinuousLinearEquiv.apply_symm_apply,
    sonicFluxChart_chartDecode hm (sonicSymbolInverse_longitudinal hm k (longitudinalEmbedL_mem n a))]
  change a = longitudinalExtractL n (sonicSymbolCLM _ _ k (sonicSymbolInverseCLM _ _ k _))
  rw [sonicSymbolInverse_right, longitudinalExtractL_embed]

/-- The physical inverse's center-energy entry, with every coordinate map discharged. -/
theorem fluxSonicMatrixEquiv_inverse_energy {n : ℕ} {m : ℝ} (hm : 0 < m) :
    ((fluxSonicMatrixEquiv (n := n) hm 0).symm (0, (0, 1))).1 =
      (weakDiffusion (gasDimension n) m : ℂ)⁻¹ := by
  obtain ⟨w, ⟨hw, hcenter⟩, _⟩ := fluxSonicSymbol_zero_energy_solution (n := n) hm
  have he : fluxSonicMatrixEquiv (n := n) hm 0 w = (0, (0, 1)) := by
    change longitudinalExtractL n (fluxSonicSymbolL hm 0 w) = _
    rw [hw]
    rfl
  rw [← he, ContinuousLinearEquiv.symm_apply_apply, hcenter]

end BGK

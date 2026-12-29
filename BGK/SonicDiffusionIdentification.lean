module

public import BGK.SonicMomentDifferentiation
public import BGK.SonicSlowScale

/-! # The diffusion coefficient of the actual sonic inverse

The proof constructs an explicit preimage of the energy forcing from the
physical center and pressure tangents. All moment columns are derived from
the actual Gaussian integrals.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

def sonicPressureCoefficients (n : ℕ) (m : ℝ) : CollisionCoefficients n :=
  naturalDirectionCoefficients
    (fderiv ℝ (fluxNaturalState n) (sonicFluxState n m) (0, (0, 1)))

def sonicPressureFluxColumn (n : ℕ) (m : ℝ) : CollisionCoefficients n
  | none => 0
  | some none => sonicEulerP (gasDimension n) m
  | some (some i) => if i = 0 then 1 else 0

def sonicSecondFluxColumn (n : ℕ) (m : ℝ) : CollisionCoefficients n
  | none => 0
  | some none => sonicEnergyDiffusion (gasDimension n) m
  | some (some i) => if i = 0 then sonicMomentumDiffusion (gasDimension n) m else 0

def collisionEnergyCoefficients (n : ℕ) : CollisionCoefficients n :=
  fun i => (collisionEnergyVector n i : ℂ)

theorem fluxVelocityMoment_one {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (i : CollisionIndex n) :
    fluxVelocityMoment n 1 i b = fluxChartCollisionFlux n b.1 b.2.1 b.2.2 i := by
  simpa only [fluxVelocityMoment, collisionWeight, pow_one, kineticFlux] using
    kineticFlux_fluxChartMaxwellian hy hp i

theorem sonicPressureCoefficients_flux {n : ℕ} {m : ℝ} (hm : 0 < m) :
    velocityMomentSymbol (sonicNaturalState n m) 1 (sonicPressureCoefficients n m) =
      sonicPressureFluxColumn n m := by
  let y := sonicVolume (gasDimension n) m
  let p := momentumFlux m
  have hphys := sonicVolume_physical (gasDimension_ge_one n) hm
  have hd : gasDimension n + 1 ≠ 0 := by have := gasDimension_ge_one n; linarith
  have hγ : HasDerivAt (fun s : ℝ => (y, (m, s))) (0, (0, 1)) p :=
    (hasDerivAt_const p y).prodMk ((hasDerivAt_const p m).prodMk (hasDerivAt_id p))
  funext i
  have hmoment := hasDerivAt_fluxVelocityMoment (n := n) (r := 1) hγ hphys.1 hphys.2 i
  have hnear : (fun s => fluxVelocityMoment n 1 i (y, (m, s))) =ᶠ[𝓝 p]
      (fun s => fluxChartCollisionFlux n y m s i) := by
    filter_upwards [lt_mem_nhds hphys.2] with s hs
    exact fluxVelocityMoment_one hphys.1 hs i
  have hEuler : HasDerivAt (fun s => fluxChartCollisionFlux n y m s i)
      (sonicPressureFluxColumn n m i).re p := by
    cases i with
    | none => simpa only [fluxChartCollisionFlux, sonicPressureFluxColumn, Complex.zero_re] using hasDerivAt_const p m
    | some i =>
      cases i with
      | none => exact sonicEulerP_derivative hd hm.ne'
      | some i =>
        by_cases hi : i = 0
        · simp only [fluxChartCollisionFlux, sonicPressureFluxColumn, hi, ite_true, Complex.one_re]
          exact hasDerivAt_id p
        · simp only [fluxChartCollisionFlux, sonicPressureFluxColumn, hi, ite_false, Complex.zero_re]
          exact hasDerivAt_const p 0
  have he := hmoment.unique (hEuler.congr_of_eventuallyEq hnear)
  change velocityMomentSymbol (fluxNaturalState n (y, (m, p))) 1
    (naturalDirectionCoefficients (fderiv ℝ (fluxNaturalState n) (y, (m, p)) (0, (0, 1)))) i = _
  rw [velocityMomentSymbol_naturalDirection]
  rw [show (∫ ξ, (ξ 0) ^ 1 * momentWeight (collisionMomentIndex i) ξ *
      (naturalMaxwellian (fluxNaturalState n (y, (m, p))) ξ *
        naturalPhase (fderiv ℝ (fluxNaturalState n) (y, (m, p)) (0, (0, 1))) ξ) ∂velocityMeasure n) =
      (sonicPressureFluxColumn n m i).re from he]
  cases i with
  | none => rfl
  | some i => cases i with
    | none => rfl
    | some i => by_cases hi : i = 0 <;> simp [sonicPressureFluxColumn, hi]

theorem fluxVelocityMoment_two_transverse {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2)
    {i : Fin (n + 1)} (hi : i ≠ 0) : fluxVelocityMoment n 2 (some (some i)) b = 0 := by
  unfold fluxVelocityMoment collisionWeight collisionMomentIndex momentWeight fluxChartMaxwellian
  have he : (fun ξ : Velocity n => (ξ 0) ^ 2 * ξ i *
      maxwellian (1 / b.1) (normalMean n (b.2.1 * b.1)) (fluxChartTemperature b.1 b.2.1 b.2.2) ξ) =
      (fun ξ => ξ i * (ξ 0) ^ 2 *
      maxwellian (1 / b.1) (normalMean n (b.2.1 * b.1)) (fluxChartTemperature b.1 b.2.1 b.2.2) ξ) := by
    funext ξ
    ring
  rw [he]
  rw [maxwellian_mixed_third_moment _ _ (fluxChartTemperature_pos hy hp)]
  simp [normalMean, hi]

theorem sonicCenterCoefficients_second_flux {n : ℕ} {m : ℝ} (hm : 0 < m) :
    velocityMomentSymbol (sonicNaturalState n m) 2 (sonicCenterCoefficients n m) =
      sonicSecondFluxColumn n m := by
  let y := sonicVolume (gasDimension n) m
  let p := momentumFlux m
  have hphys := sonicVolume_physical (gasDimension_ge_one n) hm
  have hγ : HasDerivAt (fun s : ℝ => (s, (m, p))) (1, (0, 0)) y :=
    (hasDerivAt_id y).prodMk ((hasDerivAt_const y m).prodMk (hasDerivAt_const y p))
  funext i
  have hmoment := hasDerivAt_fluxVelocityMoment (n := n) (r := 2) hγ hphys.1 hphys.2 i
  have hsecond : HasDerivAt (fun s => fluxVelocityMoment n 2 i (s, (m, p)))
      (sonicSecondFluxColumn n m i).re y := by
    cases i with
    | none =>
      simp only [fluxVelocityMoment, collisionWeight, collisionMomentIndex, momentWeight,
        mul_one, sonicSecondFluxColumn, Complex.zero_re]
      change HasDerivAt (secondMassFlux n m p) 0 y
      exact hasDerivAt_secondMassFlux hphys.1 hphys.2
    | some i => cases i with
      | none =>
        have hh := hasDerivAt_secondEnergyFlux (n := n) hphys.1 hphys.2
        have hval := hh.deriv.symm.trans (sonic_secondEnergy_derivative hm)
        rw [hval] at hh
        convert hh using 1
        · funext s
          unfold fluxVelocityMoment collisionWeight collisionMomentIndex momentWeight secondEnergyFlux
          apply integral_congr_ae
          exact Eventually.of_forall fun ξ => by dsimp only; ring
        · rfl
      | some i =>
        by_cases hi : i = 0
        · subst i
          have hh := hasDerivAt_secondMomentumFlux (n := n) hphys.1 hphys.2
          have hval := hh.deriv.symm.trans (sonic_secondMomentum_derivative hm)
          rw [hval] at hh
          convert hh using 1
          · funext s
            unfold fluxVelocityMoment collisionWeight collisionMomentIndex momentWeight secondMomentumFlux
            apply integral_congr_ae
            exact Eventually.of_forall fun ξ => by dsimp only; ring
          · simp [sonicSecondFluxColumn]
        · have hnear : ∀ᶠ s in 𝓝 y, 0 < s ∧ m ^ 2 * s < p :=
            (lt_mem_nhds hphys.1).and
              ((continuous_const.mul continuous_id).continuousAt.eventually_lt continuous_const.continuousAt hphys.2)
          have hh : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 y := hasDerivAt_const y 0
          apply (show (sonicSecondFluxColumn n m (some (some i))).re = 0 by simp [sonicSecondFluxColumn, hi]) ▸
            hh.congr_of_eventuallyEq
          filter_upwards [hnear] with s hs
          simpa only [sonicSecondFluxColumn, ite_eq_right hi, Complex.zero_re] using
            fluxVelocityMoment_two_transverse (b := (s, (m, p))) hs.1 hs.2 hi
  have he := hmoment.unique hsecond
  change velocityMomentSymbol (fluxNaturalState n (y, (m, p))) 2
    (naturalDirectionCoefficients (fderiv ℝ (fluxNaturalState n) (y, (m, p)) (1, (0, 0)))) i = _
  rw [velocityMomentSymbol_naturalDirection]
  rw [show (∫ ξ, (ξ 0) ^ 2 * momentWeight (collisionMomentIndex i) ξ *
      (naturalMaxwellian (fluxNaturalState n (y, (m, p))) ξ *
        naturalPhase (fderiv ℝ (fluxNaturalState n) (y, (m, p)) (1, (0, 0))) ξ) ∂velocityMeasure n) =
      (sonicSecondFluxColumn n m i).re from he]
  cases i with
  | none => rfl
  | some i => cases i with
    | none => rfl
    | some i => by_cases hi : i = 0 <;> simp [sonicSecondFluxColumn, hi]

theorem sonicColumns_diffusion {n : ℕ} {m : ℝ} (hm : 0 < m) :
    (sonicMomentumDiffusion (gasDimension n) m : ℂ) • sonicPressureFluxColumn n m -
      sonicSecondFluxColumn n m =
        (weakDiffusion (gasDimension n) m : ℂ) • collisionEnergyCoefficients n := by
  have hd : gasDimension n + 1 ≠ 0 := by have := gasDimension_ge_one n; linarith
  funext i
  cases i with
  | none => simp [sonicPressureFluxColumn, sonicSecondFluxColumn, collisionEnergyCoefficients, collisionEnergyVector]
  | some i => cases i with
    | none =>
      simp only [Pi.smul_apply, Pi.sub_apply, sonicPressureFluxColumn, sonicSecondFluxColumn,
        collisionEnergyCoefficients, collisionEnergyVector, Complex.ofReal_one, smul_eq_mul, mul_one]
      rw [mul_comm]
      exact_mod_cast sonic_projected_diffusion hd hm.ne'
    | some i =>
      by_cases hi : i = 0 <;>
        simp [sonicPressureFluxColumn, sonicSecondFluxColumn, collisionEnergyCoefficients, collisionEnergyVector, hi]

/-- An explicit preimage built from the actual center and pressure tangents.
The pressure tangent is projected onto the complementary flux range. -/
def sonicEnergyPreimage {n : ℕ} {m : ℝ} (hm : 0 < m) : CollisionCoefficients n :=
  (weakDiffusion (gasDimension n) m : ℂ)⁻¹ •
    (sonicCenterCoefficients n m + (sonicMomentumDiffusion (gasDimension n) m : ℂ) •
      (sonicPressureCoefficients n m -
        fluxKernelProjection (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm)
          (sonicPressureCoefficients n m)))

theorem sonicEnergyPreimage_projection {n : ℕ} {m : ℝ} (hm : 0 < m) :
    fluxKernelProjection (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm)
      (sonicEnergyPreimage hm) =
        (weakDiffusion (gasDimension n) m : ℂ)⁻¹ • sonicCenterCoefficients n m := by
  simp only [sonicEnergyPreimage, map_smul, map_add, map_sub,
    fluxKernelProjection_sonicCenter hm, fluxKernelProjection_idempotent,
    sub_self, smul_zero, add_zero]

theorem sonicEnergyPreimage_flux {n : ℕ} {m : ℝ} (hm : 0 < m) :
    velocityMomentSymbol (sonicNaturalState n m) 1 (sonicEnergyPreimage hm) =
      (weakDiffusion (gasDimension n) m : ℂ)⁻¹ •
        ((sonicMomentumDiffusion (gasDimension n) m : ℂ) • sonicPressureFluxColumn n m) := by
  change (velocityMomentSymbolL (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm) 1)
    ((weakDiffusion (gasDimension n) m : ℂ)⁻¹ •
      (sonicCenterCoefficients n m + (sonicMomentumDiffusion (gasDimension n) m : ℂ) •
        (sonicPressureCoefficients n m -
          fluxKernelProjection (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm)
            (sonicPressureCoefficients n m)))) = _
  rw [map_smul, map_add, map_smul, map_sub]
  change (weakDiffusion (gasDimension n) m : ℂ)⁻¹ •
    (velocityMomentSymbol (sonicNaturalState n m) 1 (sonicCenterCoefficients n m) +
      (sonicMomentumDiffusion (gasDimension n) m : ℂ) •
        (velocityMomentSymbol (sonicNaturalState n m) 1 (sonicPressureCoefficients n m) -
          velocityMomentSymbol (sonicNaturalState n m) 1
            (fluxKernelProjection (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm)
              (sonicPressureCoefficients n m)))) = _
  rw [sonicCenterCoefficients_zero_flux hm, fluxKernelProjection_zero_flux,
    sonicPressureCoefficients_flux hm, sub_zero, zero_add]

/-- Exact solution of the actual zero-frequency operator equation. This
avoids assuming a classification or dimension of the whole flux kernel. -/
theorem sonicEnergyPreimage_solves {n : ℕ} {m : ℝ} (hm : 0 < m) :
    sonicSymbolCLM (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm) 0
      (sonicEnergyPreimage hm) = collisionEnergyCoefficients n := by
  change sonicSymbolL (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm) 0
    (sonicEnergyPreimage hm) = _
  rw [sonicSymbol_zero, sonicEnergyPreimage_projection hm, sonicEnergyPreimage_flux hm]
  have hs : velocityMomentSymbol (sonicNaturalState n m) 2
      ((weakDiffusion (gasDimension n) m : ℂ)⁻¹ • sonicCenterCoefficients n m) =
        (weakDiffusion (gasDimension n) m : ℂ)⁻¹ • sonicSecondFluxColumn n m := by
    change (velocityMomentSymbolL (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm) 2)
      ((weakDiffusion (gasDimension n) m : ℂ)⁻¹ • sonicCenterCoefficients n m) = _
    rw [map_smul]
    exact congrArg ((weakDiffusion (gasDimension n) m : ℂ)⁻¹ • ·)
      (sonicCenterCoefficients_second_flux hm)
  rw [hs, ← smul_sub, sonicColumns_diffusion hm, smul_smul,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (weakDiffusion_pos (gasDimension_ge_one n) m).ne'), one_smul]

/-- The center projection of the actual sonic inverse's energy column has
exactly the physical diffusion normalization `D⁻¹ r`. -/
theorem sonicInverse_projected_energy {n : ℕ} {m : ℝ} (hm : 0 < m) :
    fluxKernelProjection (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm)
      (sonicSymbolInverseCLM (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm) 0
        (collisionEnergyCoefficients n)) =
      (weakDiffusion (gasDimension n) m : ℂ)⁻¹ • sonicCenterCoefficients n m := by
  have hi := sonicSymbolInverse_left (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm) 0
    (sonicEnergyPreimage hm)
  rw [sonicEnergyPreimage_solves hm] at hi
  rw [hi, sonicEnergyPreimage_projection hm]

/-- The same coefficient is the already computed center entry of the actual
kinetic second-flux/Euler matrix, rather than a separately normalized scalar. -/
theorem sonicInverse_projected_energy_eq_matrix {n : ℕ} {m : ℝ} (hm : 0 < m) :
    fluxKernelProjection (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm)
      (sonicSymbolInverseCLM (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm) 0
        (collisionEnergyCoefficients n)) =
      (((kineticSonicZeroMatrix n m)⁻¹ 0 2 : ℝ) : ℂ) • sonicCenterCoefficients n m := by
  rw [kineticSonicZeroMatrix_inverse_center_entry hm, one_div, Complex.ofReal_inv]
  exact sonicInverse_projected_energy hm

/-- Diffusion identification for the zero-frequency mass of the constructed
weighted convolution inverse itself, including its constant part. -/
theorem sonicInverseConvolution_projected_energy {n : ℕ} {m : ℝ} (hm : 0 < m) :
    fluxKernelProjection (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm)
      ((((sonicInfinityEquiv (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm)).symm :
          CollisionOperator n) +
        (∫ t, sonicInverseConvolutionOperator (sonicNaturalState n m)
          (sonicNaturalState_temperature_pos hm) t)) (collisionEnergyCoefficients n)) =
      (weakDiffusion (gasDimension n) m : ℂ)⁻¹ • sonicCenterCoefficients n m := by
  rw [sonicInverseConvolutionOperator_mass]
  exact sonicInverse_projected_energy hm

end BGK

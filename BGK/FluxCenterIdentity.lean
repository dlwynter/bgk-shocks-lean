module

public import BGK.FluxPathRemainder
public import BGK.SonicDiffusion

/-! # The exact BGK nonlinear remainder on the constant sonic center line

Constant Maxwellian paths are fixed by characteristic reconstruction. Their
actual BGK moment equation is therefore the Euler flux. This file verifies
that fact for every collision moment, including transverse momentum.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Set Filter
open scoped Topology ContDiff BoundedContinuousFunction

def constantFluxPath (y j p : ℝ) : FluxPath :=
  (BoundedContinuousFunction.const ℝ y,
    (BoundedContinuousFunction.const ℝ j, BoundedContinuousFunction.const ℝ p))

theorem constantFluxPath_mem {y j p : ℝ} (hy : 0 < y) (hp : j ^ 2 * y < p) :
    constantFluxPath y j p ∈ FluxPathDomain := by
  refine ⟨⟨y, hy, fun _ => le_rfl⟩,
    ⟨fluxChartTemperature y j p, fluxChartTemperature_pos hy hp, fun _ => le_rfl⟩⟩

theorem constantFluxPath_physical {y j p : ℝ}
    (h : constantFluxPath y j p ∈ FluxPathDomain) : 0 < y ∧ j ^ 2 * y < p := by
  have hy : 0 < y := positiveScalarPath_pos h.1 0
  have hT : 0 < p * y - j ^ 2 * y ^ 2 := positiveScalarPath_pos h.2 0
  refine ⟨hy, ?_⟩
  have hprod : 0 < (p - j ^ 2 * y) * y := by nlinarith
  exact sub_pos.mp ((mul_pos_iff_of_pos_right hy).mp hprod)

theorem naturalMaxwellian_fluxNaturalPath_constant {n : ℕ} {y j p : ℝ}
    (hy : 0 < y) (hp : j ^ 2 * y < p) (x : ℝ) (ξ : Velocity n) :
    naturalMaxwellian (fluxNaturalPath n (constantFluxPath y j p) x) ξ =
      fluxChartMaxwellian n y j p ξ := by
  rw [fluxNaturalPath_apply (constantFluxPath_mem hy hp)]
  exact naturalMaxwellian_physicalToNatural (one_div_pos.mpr hy)
    (fluxChartTemperature_pos hy hp) _ ξ

theorem naturalReconstruct_fluxNaturalPath_constant {n : ℕ} {y j p : ℝ}
    (hy : 0 < y) (hp : j ^ 2 * y < p) (x : ℝ) (ξ : Velocity n) :
    naturalReconstruct (fluxNaturalPath n (constantFluxPath y j p)) x ξ =
      fluxChartMaxwellian n y j p ξ := by
  unfold naturalReconstruct
  simp_rw [naturalMaxwellian_fluxNaturalPath_constant hy hp]
  exact transportAverage_const _ _ _

theorem fluxChartMaxwellian_transverse_flux {n : ℕ} {y j p : ℝ}
    (hy : 0 < y) (hp : j ^ 2 * y < p) {i : Fin (n + 1)} (hi : i ≠ 0) :
    kineticFlux (.momentum i) (fluxChartMaxwellian n y j p) = 0 := by
  let u := normalMean n (j * y)
  let ρ := 1 / y
  let T := fluxChartTemperature y j p
  have hT : 0 < T := fluxChartTemperature_pos hy hp
  have hui : u i = 0 := by simp [u, normalMean, hi]
  have hc : Integrable (fun ξ => ((ξ 0 - u 0) * (ξ i - u i)) * maxwellian ρ u T ξ)
      (velocityMeasure n) := by
    simpa only [pow_one] using maxwellian_centered_mixed_integrable ρ u hT 0 i 1 1
  have he : (fun ξ : Velocity n => ξ 0 * ξ i * maxwellian ρ u T ξ) =
      fun ξ => ((ξ 0 - u 0) * (ξ i - u i)) * maxwellian ρ u T ξ +
        u 0 * (ξ i * maxwellian ρ u T ξ) := by
    funext ξ
    rw [hui]
    ring
  change (∫ ξ : Velocity n, ξ 0 * ξ i * maxwellian ρ u T ξ ∂velocityMeasure n) = 0
  rw [he, integral_add hc ((maxwellian_coordinate_first_integrable ρ u hT i).const_mul (u 0)),
    maxwellian_centered_covariance ρ u hT 0 i, integral_const_mul,
    maxwellian_first_moment ρ u hT i, hui]
  simp [Ne.symm hi]

def fluxChartCollisionFlux (n : ℕ) (y j p : ℝ) : CollisionIndex n → ℝ
  | none => j
  | some none => fluxChartEnergyFlux (gasDimension n) y j p
  | some (some i) => if i = 0 then p else 0

theorem kineticFlux_fluxChartMaxwellian {n : ℕ} {y j p : ℝ}
    (hy : 0 < y) (hp : j ^ 2 * y < p) (i : CollisionIndex n) :
    kineticFlux (collisionMomentIndex i) (fluxChartMaxwellian n y j p) =
      fluxChartCollisionFlux n y j p i := by
  cases i with
  | none =>
      simpa only [collisionMomentIndex, kineticFlux, momentWeight, mul_one,
        fluxChartCollisionFlux] using fluxChartMaxwellian_mass_flux (n := n) hy hp
  | some i =>
      cases i with
      | none =>
          simpa only [collisionMomentIndex, kineticFlux, momentWeight, mul_div_assoc,
            fluxChartCollisionFlux] using fluxChartMaxwellian_energy_flux (n := n) hy hp
      | some i =>
          by_cases hi : i = 0
          · subst i
            simpa only [collisionMomentIndex, kineticFlux, momentWeight, ← pow_two,
              fluxChartCollisionFlux, ite_true] using
              fluxChartMaxwellian_momentum_flux (n := n) hy hp
          · exact (fluxChartMaxwellian_transverse_flux hy hp hi).trans (by
              simp [fluxChartCollisionFlux, hi])

/-- The constant-path value is derived from characteristic reconstruction
and actual Maxwellian integrals, rather than a postulated Euler chart rule. -/
theorem fullFluxPathMomentOperator_constant {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (J : CollisionIndex n → ℝ) {y j p : ℝ}
    (hA : constantFluxPath y j p ∈ FluxPathGaussianDomain n κ) :
    fullFluxPathMomentOperator κ hκ J (constantFluxPath y j p) =
      fun i => BoundedContinuousFunction.const ℝ (fluxChartCollisionFlux n y j p i - J i) := by
  obtain ⟨hy, hp⟩ := constantFluxPath_physical hA.1
  funext i
  apply BoundedContinuousFunction.ext
  intro x
  change naturalMomentMap κ hκ (collisionMomentIndex i)
    (fluxNaturalPath n (constantFluxPath y j p)) x - J i = _
  rw [naturalMomentMap_apply hκ _ (naturalPathInterior_valid hA.2)]
  rw [funext (naturalReconstruct_fluxNaturalPath_constant hy hp x),
    funext (naturalMaxwellian_fluxNaturalPath_constant hy hp x)]
  rw [add_sub_cancel_right, kineticFlux_fluxChartMaxwellian hy hp]
  rfl

def sonicFluxPath (n : ℕ) (m : ℝ) : FluxPath :=
  constantFluxPath (sonicVolume (gasDimension n) m) m (momentumFlux m)

def fluxCenterDirection : FluxPath := (1, (0, 0))

def collisionEnergyVector (n : ℕ) : CollisionIndex n → ℝ
  | some none => 1
  | _ => 0

def collisionEnergyPath (n : ℕ) : CollisionMomentPaths n :=
  fun i => BoundedContinuousFunction.const ℝ (collisionEnergyVector n i)

def sonicEnergyCoefficient (n : ℕ) (m : ℝ) : ℝ := (gasDimension n + 1) * m ^ 3 / 2

theorem sonicFluxPath_mem {n : ℕ} {m : ℝ} (hm : 0 < m) :
    sonicFluxPath n m ∈ FluxPathDomain :=
  constantFluxPath_mem (sonicVolume_physical (gasDimension_ge_one n) hm).1
    (sonicVolume_physical (gasDimension_ge_one n) hm).2

theorem sonicFluxPath_add_center (n : ℕ) (m α : ℝ) :
    sonicFluxPath n m + α • fluxCenterDirection =
      constantFluxPath (sonicVolume (gasDimension n) m + α) m (momentumFlux m) := by
  ext x <;> simp [sonicFluxPath, constantFluxPath, fluxCenterDirection]

theorem fluxChartCollisionFlux_center_difference {n : ℕ} {m : ℝ}
    (hm : m ≠ 0) (α : ℝ) (i : CollisionIndex n) :
    fluxChartCollisionFlux n (sonicVolume (gasDimension n) m + α) m (momentumFlux m) i -
      fluxChartCollisionFlux n (sonicVolume (gasDimension n) m) m (momentumFlux m) i =
        -(sonicEnergyCoefficient n m * α ^ 2) * collisionEnergyVector n i := by
  cases i with
  | none => simp [fluxChartCollisionFlux, collisionEnergyVector]
  | some i =>
      cases i with
      | some i => simp [fluxChartCollisionFlux, collisionEnergyVector]
      | none =>
          have hd : gasDimension n + 1 ≠ 0 := by have := gasDimension_ge_one n; linarith
          have hα := centered_energy_flux (gasDimension n) m α hd hm
          have h0 := centered_energy_flux (gasDimension n) m 0 hd hm
          simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            sub_zero] at h0
          change eulerEnergyFlux (gasDimension n) m (sonicVolume (gasDimension n) m + α) -
            eulerEnergyFlux (gasDimension n) m (sonicVolume (gasDimension n) m) =
              -(sonicEnergyCoefficient n m * α ^ 2) * 1
          unfold sonicEnergyCoefficient
          linarith

theorem fullFluxPathMomentOperator_center_difference {n : ℕ} {m κ : ℝ} (hκ : 0 < κ)
    (hm : m ≠ 0) (J : CollisionIndex n → ℝ) (α : ℝ)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ)
    (hα : sonicFluxPath n m + α • fluxCenterDirection ∈ FluxPathGaussianDomain n κ) :
    fullFluxPathMomentOperator κ hκ J (sonicFluxPath n m + α • fluxCenterDirection) -
      fullFluxPathMomentOperator κ hκ J (sonicFluxPath n m) =
        (-(sonicEnergyCoefficient n m * α ^ 2)) • collisionEnergyPath n := by
  rw [sonicFluxPath_add_center] at hα ⊢
  unfold sonicFluxPath at hA ⊢
  rw [fullFluxPathMomentOperator_constant hκ J hα,
    fullFluxPathMomentOperator_constant hκ J hA]
  funext i
  apply BoundedContinuousFunction.ext
  intro x
  change (fluxChartCollisionFlux n (sonicVolume (gasDimension n) m + α) m (momentumFlux m) i - J i) -
    (fluxChartCollisionFlux n (sonicVolume (gasDimension n) m) m (momentumFlux m) i - J i) =
      -(sonicEnergyCoefficient n m * α ^ 2) * collisionEnergyVector n i
  rw [sub_sub_sub_cancel_right]
  exact fluxChartCollisionFlux_center_difference hm α i

theorem hasDerivAt_fullFluxPathMomentOperator_center {n : ℕ} {m κ : ℝ} (hκ : 0 < κ)
    (hm : m ≠ 0) (J : CollisionIndex n → ℝ)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ) :
    HasDerivAt (fun α : ℝ =>
      fullFluxPathMomentOperator κ hκ J (sonicFluxPath n m + α • fluxCenterDirection)) 0 0 := by
  have hnear : ∀ᶠ α : ℝ in 𝓝 0,
      sonicFluxPath n m + α • fluxCenterDirection ∈ FluxPathGaussianDomain n κ := by
    have hc : ContinuousAt (fun α : ℝ => sonicFluxPath n m + α • fluxCenterDirection) 0 := by
      fun_prop
    exact hc.preimage_mem_nhds ((isOpen_fluxPathGaussianDomain n κ).mem_nhds (by simpa using hA))
  have hp : HasDerivAt (fun α : ℝ => -(sonicEnergyCoefficient n m * α ^ 2)) 0 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (sonicEnergyCoefficient n m)).neg using 1
    · rfl
    · simp
  have hpoly : HasDerivAt (fun α : ℝ =>
      fullFluxPathMomentOperator κ hκ J (sonicFluxPath n m) +
        (-(sonicEnergyCoefficient n m * α ^ 2)) • collisionEnergyPath n) 0 0 := by
    simpa only [zero_smul] using (hp.smul_const (collisionEnergyPath n)).const_add
      (fullFluxPathMomentOperator κ hκ J (sonicFluxPath n m))
  apply hpoly.congr_of_eventuallyEq
  filter_upwards [hnear] with α hα
  exact (sub_eq_iff_eq_add.mp (fullFluxPathMomentOperator_center_difference hκ hm J α hA hα)).trans
    (add_comm _ _)

/-- The full kinetic derivative annihilates the constant center direction.
This follows from the actual BGK integral, not an assumed symbol identity. -/
theorem fderiv_fullFluxPathMomentOperator_center {n : ℕ} {m κ : ℝ} (hκ : 0 < κ)
    (hm : m ≠ 0) (J : CollisionIndex n → ℝ)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ) :
    fderiv ℝ (fullFluxPathMomentOperator κ hκ J) (sonicFluxPath n m) fluxCenterDirection = 0 := by
  have hF := (contDiffAt_fullFluxPathMomentOperator hκ J hA).differentiableAt (by simp)
  have hshift : HasDerivAt (fun α : ℝ => sonicFluxPath n m + α • fluxCenterDirection)
      fluxCenterDirection 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const fluxCenterDirection).const_add (sonicFluxPath n m)
  have hF' : HasFDerivAt (fullFluxPathMomentOperator κ hκ J)
      (fderiv ℝ (fullFluxPathMomentOperator κ hκ J) (sonicFluxPath n m))
      (sonicFluxPath n m + (0 : ℝ) • fluxCenterDirection) := by
    simpa using hF.hasFDerivAt
  have hcomp : HasDerivAt (fun α : ℝ =>
      fullFluxPathMomentOperator κ hκ J (sonicFluxPath n m + α • fluxCenterDirection))
      (fderiv ℝ (fullFluxPathMomentOperator κ hκ J) (sonicFluxPath n m) fluxCenterDirection) 0 := by
    simpa only [Function.comp_def] using hF'.comp_hasDerivAt 0 hshift
  exact hcomp.unique (hasDerivAt_fullFluxPathMomentOperator_center hκ hm J hA)

/-- The manuscript's exact center-line nonlinear identity, now for the
actual BGK operator and its actual Banach derivative. -/
theorem fluxPathNonlinearRemainder_center {n : ℕ} {m κ : ℝ} (hκ : 0 < κ)
    (hm : m ≠ 0) (J : CollisionIndex n → ℝ) (α : ℝ)
    (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ)
    (hα : sonicFluxPath n m + α • fluxCenterDirection ∈ FluxPathGaussianDomain n κ) :
    fluxPathNonlinearRemainder κ hκ J (sonicFluxPath n m) (α • fluxCenterDirection) =
      (-(sonicEnergyCoefficient n m * α ^ 2)) • collisionEnergyPath n := by
  unfold fluxPathNonlinearRemainder
  rw [fullFluxPathMomentOperator_center_difference hκ hm J α hA hα,
    map_smul, fderiv_fullFluxPathMomentOperator_center hκ hm J hA, smul_zero, sub_zero]

/-- Every positive mass flux has an actual Gaussian chart and a nontrivial
interval on which the exact center-line identity holds. -/
theorem exists_fluxPathNonlinearRemainder_center {n : ℕ} {m : ℝ} (hm : 0 < m) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ, ∃ r > 0, ∀ J : CollisionIndex n → ℝ, ∀ α : ℝ, |α| < r →
      fluxPathNonlinearRemainder κ hκ J (sonicFluxPath n m) (α • fluxCenterDirection) =
        (-(sonicEnergyCoefficient n m * α ^ 2)) • collisionEnergyPath n := by
  have hA := sonicFluxPath_mem (n := n) hm
  obtain ⟨κ, hκ, hN⟩ := physicalNaturalPath_exists_interior (fluxPhysicalComponents_mem (n := n) hA)
  have hAG : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ := ⟨hA, hN⟩
  have hc : ContinuousAt (fun α : ℝ => sonicFluxPath n m + α • fluxCenterDirection) 0 := by
    fun_prop
  have hnear : ∀ᶠ α : ℝ in 𝓝 0,
      sonicFluxPath n m + α • fluxCenterDirection ∈ FluxPathGaussianDomain n κ :=
    hc.preimage_mem_nhds ((isOpen_fluxPathGaussianDomain n κ).mem_nhds (by simpa using hAG))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨κ, hκ, r, hr, fun J α hα => fluxPathNonlinearRemainder_center hκ hm.ne' J α hAG ?_⟩
  apply hball
  simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hα

/-- The prescribed physical shock flux in the full collision-index ordering. -/
def shockCollisionFlux (n : ℕ) (m : ℝ) : CollisionIndex n → ℝ
  | none => m
  | some none => energyFlux (gasDimension n) m
  | some (some i) => if i = 0 then momentumFlux m else 0

theorem fluxChartCollisionFlux_shock_center {n : ℕ} {m : ℝ}
    (hm : m ≠ 0) (α : ℝ) (i : CollisionIndex n) :
    fluxChartCollisionFlux n (sonicVolume (gasDimension n) m + α) m (momentumFlux m) i -
      shockCollisionFlux n m i =
        (sonicEnergyCoefficient n m * (amplitude (gasDimension n) m ^ 2 - α ^ 2)) *
          collisionEnergyVector n i := by
  cases i with
  | none => simp [fluxChartCollisionFlux, shockCollisionFlux, collisionEnergyVector]
  | some i =>
      cases i with
      | some i => simp [fluxChartCollisionFlux, shockCollisionFlux, collisionEnergyVector]
      | none =>
          have hd : gasDimension n + 1 ≠ 0 := by have := gasDimension_ge_one n; linarith
          exact (centered_energy_flux (gasDimension n) m α hd hm).trans (by
            simp only [sonicEnergyCoefficient, collisionEnergyVector, mul_one])

/-- The full BGK equation on the constant center line is exactly the Euler
Rankine--Hugoniot quadratic, with the prescribed physical shock flux. -/
theorem fullFluxPathMomentOperator_shock_center {n : ℕ} {m κ : ℝ} (hκ : 0 < κ)
    (hm : m ≠ 0) (α : ℝ)
    (hα : sonicFluxPath n m + α • fluxCenterDirection ∈ FluxPathGaussianDomain n κ) :
    fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)
      (sonicFluxPath n m + α • fluxCenterDirection) =
        (sonicEnergyCoefficient n m * (amplitude (gasDimension n) m ^ 2 - α ^ 2)) •
          collisionEnergyPath n := by
  rw [sonicFluxPath_add_center] at hα ⊢
  rw [fullFluxPathMomentOperator_constant hκ _ hα]
  funext i
  apply BoundedContinuousFunction.ext
  intro x
  exact fluxChartCollisionFlux_shock_center hm α i

theorem fullFluxPathMomentOperator_sonic {n : ℕ} {m κ : ℝ} (hκ : 0 < κ)
    (hm : m ≠ 0) (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ) :
    fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m) (sonicFluxPath n m) =
      (sonicEnergyCoefficient n m * amplitude (gasDimension n) m ^ 2) • collisionEnergyPath n := by
  simpa only [zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] using fullFluxPathMomentOperator_shock_center hκ hm 0 (by simpa using hA)

/-- The remainder used above agrees with the manuscript's normalization
`F(A + W) - C_E a² e_energy - DF(A)W`. -/
theorem fluxPathNonlinearRemainder_shock_normalization {n : ℕ} {m κ : ℝ} (hκ : 0 < κ)
    (hm : m ≠ 0) (hA : sonicFluxPath n m ∈ FluxPathGaussianDomain n κ) (W : FluxPath) :
    fluxPathNonlinearRemainder κ hκ (shockCollisionFlux n m) (sonicFluxPath n m) W =
      fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m) (sonicFluxPath n m + W) -
        (sonicEnergyCoefficient n m * amplitude (gasDimension n) m ^ 2) • collisionEnergyPath n -
          fderiv ℝ (fullFluxPathMomentOperator κ hκ (shockCollisionFlux n m)) (sonicFluxPath n m) W := by
  unfold fluxPathNonlinearRemainder
  rw [fullFluxPathMomentOperator_sonic hκ hm hA]

end BGK

module

public import BGK.SonicDiffusionIdentification

/-! # The full sonic Gaussian flux kernel and its canonical projection

All collision coefficients, including transverse momentum, are included.
The proof uses actual Gaussian flux columns and Hermitian symmetry; no rank
or longitudinal restriction is assumed.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology ComplexConjugate

/-- The raw covariance, derived from the centered Gaussian moments. -/
theorem maxwellian_cross_second_moment {n : ℕ} (ρ : ℝ) (u : Velocity n) {T : ℝ}
    (hT : 0 < T) (i j : Fin (n + 1)) :
    (∫ ξ, ξ i * ξ j * maxwellian ρ u T ξ ∂velocityMeasure n) =
      ρ * u i * u j + if i = j then ρ * T else 0 := by
  have hc : Integrable (fun ξ => ((ξ i - u i) * (ξ j - u j)) * maxwellian ρ u T ξ)
      (velocityMeasure n) := by
    simpa only [pow_one] using maxwellian_centered_mixed_integrable ρ u hT i j 1 1
  have hi := (maxwellian_coordinate_first_integrable ρ u hT i).const_mul (u j)
  have hj := (maxwellian_coordinate_first_integrable ρ u hT j).const_mul (u i)
  have h0 := (maxwellian_integrable ρ u hT).const_mul (u i * u j)
  have he : (fun ξ : Velocity n => ξ i * ξ j * maxwellian ρ u T ξ) =
      (fun ξ => ((ξ i - u i) * (ξ j - u j)) * maxwellian ρ u T ξ +
        u j * (ξ i * maxwellian ρ u T ξ) + u i * (ξ j * maxwellian ρ u T ξ) -
        (u i * u j) * maxwellian ρ u T ξ) := by funext ξ; ring
  have hci := hc.add hi
  have hcij := hci.add hj
  simp only [Pi.add_def] at hci hcij
  rw [he, integral_sub hcij h0, integral_add hci hj,
    integral_add hc hi, maxwellian_centered_covariance ρ u hT,
    integral_const_mul, integral_const_mul, integral_const_mul,
    maxwellian_first_moment ρ u hT, maxwellian_first_moment ρ u hT]
  change _ + _ + _ - _ * density (maxwellian ρ u T) = _
  rw [maxwellian_mass ρ u hT]
  ring

/-- Every component of the actual Euler flux, with arbitrary mean velocity. -/
theorem naturalVelocityMoment_one_physical {n : ℕ} {ρ T : ℝ}
    (hρ : 0 < ρ) (hT : 0 < T) (u : Velocity n) (i : CollisionIndex n) :
    naturalVelocityMoment 1 (collisionMomentIndex i) (physicalToNatural ρ u T) =
      match i with
      | none => ρ * u 0
      | some none => ρ * u 0 * (squaredSpeed u + (gasDimension n + 2) * T) / 2
      | some (some j) => ρ * u 0 * u j + if (0 : Fin (n + 1)) = j then ρ * T else 0 := by
  unfold naturalVelocityMoment
  simp_rw [naturalMaxwellian_physicalToNatural hρ hT, pow_one]
  cases i with
  | none => simpa only [collisionMomentIndex, momentWeight, mul_one] using maxwellian_first_moment ρ u hT 0
  | some i => cases i with
    | none =>
      simp only [collisionMomentIndex, momentWeight]
      calc
        _ = (∫ ξ, (ξ 0 * squaredSpeed ξ * maxwellian ρ u T ξ) / 2 ∂velocityMeasure n) := by
          apply integral_congr_ae
          exact Eventually.of_forall fun ξ => by dsimp only; ring
        _ = _ := by rw [integral_div, maxwellian_energy_flux ρ u hT]
    | some i => exact maxwellian_cross_second_moment ρ u hT 0 i

/-- An actual transverse mean perturbation supplies the corresponding Euler
flux column. The tangent is constructed by differentiation, not postulated. -/
theorem exists_transverse_flux_column {n : ℕ} {ρ T : ℝ}
    (hρ : 0 < ρ) (hT : 0 < T) (u : ℝ) {j : Fin (n + 1)} (hj : j ≠ 0) :
    ∃ b : CollisionCoefficients n,
      velocityMomentSymbol (physicalToNatural ρ (normalMean n u) T) 1 b =
        ((ρ * u : ℝ) : ℂ) • Pi.single (some (some j)) 1 := by
  let v : ℝ → Velocity n := fun s i => if i = 0 then u else if i = j then s else 0
  have hv0 : v 0 = normalMean n u := by funext i; simp [v, normalMean]
  have hvn (s : ℝ) : v s 0 = u := by simp [v]
  have hspeed (s : ℝ) : squaredSpeed (v s) = u ^ 2 + s ^ 2 := by
    have he (i : Fin (n + 1)) : (v s i) ^ 2 =
        (if i = 0 then u ^ 2 else 0) + (if i = j then s ^ 2 else 0) := by
      by_cases hi : i = 0
      · subst i; simp [v, hj.symm]
      · simp [v, hi]
    simp only [squaredSpeed, he, Finset.sum_add_distrib]
    simp
  have hv : DifferentiableAt ℝ v (0 : ℝ) := by
    apply differentiableAt_pi.mpr
    intro i
    by_cases hi : i = 0
    · simp [v, hi]
    · by_cases hij : i = j
      · subst i; simp [v, hj]
      · simp [v, hi, hij]
  let γ : ℝ → NaturalState n := fun s => physicalToNatural ρ (v s) T
  have hγdiff : DifferentiableAt ℝ γ 0 := by
    exact ((contDiffAt_physicalToNatural (a := (ρ, (v 0, T))) hρ hT).differentiableAt
      (by simp)).comp (0 : ℝ) ((differentiableAt_const ρ).prodMk (hv.prodMk (differentiableAt_const T)))
  have hγ := hγdiff.hasDerivAt
  have hc : 0 < (γ 0).2.2 := by change 0 < 1 / (2 * T); positivity
  refine ⟨naturalDirectionCoefficients (deriv γ 0), ?_⟩
  funext i
  have hd := hasDerivAt_naturalVelocityMoment hγ hc 1 (collisionMomentIndex i)
  have hEuler : HasDerivAt (fun s => naturalVelocityMoment 1 (collisionMomentIndex i) (γ s))
      (if i = some (some j) then ρ * u else 0) 0 := by
    simp only [γ, naturalVelocityMoment_one_physical hρ hT]
    cases i with
    | none => simpa only [hvn, reduceCtorEq, ite_false] using hasDerivAt_const (0 : ℝ) (ρ * u)
    | some i => cases i with
      | none =>
        simp only [hvn, hspeed]
        convert (((hasDerivAt_const (0 : ℝ) (u ^ 2)).add ((hasDerivAt_id (0 : ℝ)).pow 2)).add_const
          ((gasDimension n + 2) * T)).const_mul (ρ * u) |>.div_const 2 using 1 <;> norm_num
      | some i =>
        simp only [hvn]
        by_cases hi : i = 0
        · subst i
          simpa [v, hj.symm] using hasDerivAt_const (0 : ℝ) (ρ * u * u + ρ * T)
        · by_cases hij : i = j
          · subst i
            simpa [v, hj, hj.symm] using (hasDerivAt_id (0 : ℝ)).const_mul (ρ * u)
          · simpa [v, hi, Ne.symm hi, hij] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have he := hd.unique hEuler
  rw [velocityMomentSymbol_naturalDirection]
  have hbase : γ 0 = physicalToNatural ρ (normalMean n u) T := by simp only [γ, hv0]
  rw [hbase] at he
  rw [he]
  by_cases hi : i = some (some j) <;> simp [hi]

/-- The mass collision coefficient gives the actual Maxwellian flux vector. -/
theorem fluxChart_mass_flux_column {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) :
    velocityMomentSymbol (fluxNaturalState n b) 1 (Pi.single none 1) =
      fun i => (fluxChartCollisionFlux n b.1 b.2.1 b.2.2 i : ℂ) := by
  funext i
  have hpoly (ξ : Velocity n) : collisionPolynomial (Pi.single none 1 : CollisionCoefficients n) ξ = 1 := by
    simp [collisionPolynomial, collisionWeight, collisionMomentIndex, momentWeight]
  calc
    _ = (fluxVelocityMoment n 1 i b : ℂ) := by
      unfold velocityMomentSymbol fluxVelocityMoment
      calc
        _ = ∫ ξ, ((ξ 0 ^ 1 * collisionWeight i ξ * fluxChartMaxwellian n b.1 b.2.1 b.2.2 ξ : ℝ) : ℂ)
            ∂velocityMeasure n := by
          apply integral_congr_ae
          exact Eventually.of_forall fun ξ => by
            dsimp only
            rw [velocityMomentIntegrand, hpoly]
            change (naturalMaxwellian (physicalToNatural (1 / b.1) (normalMean n (b.2.1 * b.1))
              (fluxChartTemperature b.1 b.2.1 b.2.2)) ξ : ℂ) * _ = _
            rw [naturalMaxwellian_physicalToNatural (one_div_pos.mpr hy) (fluxChartTemperature_pos hy hp)]
            simp only [fluxChartMaxwellian, Complex.ofReal_mul, Complex.ofReal_pow]
            ring
        _ = _ := integral_ofReal
    _ = _ := congrArg Complex.ofReal (fluxVelocityMoment_one hy hp i)

theorem collisionPair_smul_right {n : ℕ} (a b : CollisionCoefficients n) (c : ℂ) :
    collisionPair a (c • b) = c * collisionPair a b := by
  simp only [collisionPair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem collisionPair_single_right {n : ℕ} (a : CollisionCoefficients n) (i : CollisionIndex n) :
    collisionPair a (Pi.single i 1) = conj (a i) := by
  simp only [collisionPair, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- No transverse component can be hidden in the sonic flux kernel. -/
theorem sonicFluxKernel_transverse_eq_zero {n : ℕ} {m : ℝ} (hm : 0 < m)
    {a : CollisionCoefficients n}
    (ha : velocityMomentSymbol (sonicNaturalState n m) 1 a = 0)
    {j : Fin (n + 1)} (hj : j ≠ 0) : a (some (some j)) = 0 := by
  obtain ⟨hy, hp⟩ := sonicVolume_physical (gasDimension_ge_one n) hm
  obtain ⟨b, hb⟩ := exists_transverse_flux_column (one_div_pos.mpr hy)
    (fluxChartTemperature_pos hy hp) (m * sonicVolume (gasDimension n) m) hj
  have hcoef : 1 / sonicVolume (gasDimension n) m * (m * sonicVolume (gasDimension n) m) = m := by
    field_simp
  rw [hcoef] at hb
  change velocityMomentSymbol (sonicNaturalState n m) 1 b = _ at hb
  have hh := velocityMoment_pair_kernel (sonicNaturalState_temperature_pos hm) 1 ha b
  rw [hb, collisionPair_smul_right, collisionPair_single_right] at hh
  have hz := (mul_eq_zero.mp hh).resolve_left (Complex.ofReal_ne_zero.mpr hm.ne')
  exact star_eq_zero.mp hz

/-- A vector in the full kernel is determined by its energy coordinate. -/
theorem sonicFluxKernel_eq_zero_of_energy_eq_zero {n : ℕ} {m : ℝ} (hm : 0 < m)
    {a : CollisionCoefficients n}
    (ha : velocityMomentSymbol (sonicNaturalState n m) 1 a = 0)
    (hE : a (some none) = 0) : a = 0 := by
  have hP := velocityMoment_pair_kernel (sonicNaturalState_temperature_pos hm) 1 ha
    (sonicPressureCoefficients n m)
  rw [sonicPressureCoefficients_flux hm] at hP
  have hnormal : a (some (some 0)) = 0 := by
    have hh : conj (a (some (some 0))) = 0 := by
      simpa [collisionPair, Fintype.sum_option, sonicPressureFluxColumn, hE] using hP
    exact star_eq_zero.mp hh
  obtain ⟨hy, hp⟩ := sonicVolume_physical (gasDimension_ge_one n) hm
  have hmass := velocityMoment_pair_kernel (sonicNaturalState_temperature_pos hm) 1 ha (Pi.single none 1)
  have hcol := fluxChart_mass_flux_column (n := n) (b := sonicFluxState n m) hy hp
  change velocityMomentSymbol (sonicNaturalState n m) 1 (Pi.single none 1) = _ at hcol
  rw [hcol] at hmass
  have hm0 : a none = 0 := by
    have hh : conj (a none) * (m : ℂ) = 0 := by
      simpa [collisionPair, Fintype.sum_option, fluxChartCollisionFlux, sonicFluxState, apply_ite, hE, hnormal] using hmass
    have hz := (mul_eq_zero.mp hh).resolve_right (Complex.ofReal_ne_zero.mpr hm.ne')
    exact star_eq_zero.mp hz
  funext i
  change a i = 0
  cases i with
  | none => exact hm0
  | some i => cases i with
    | none => exact hE
    | some i =>
      by_cases hi : i = 0
      · simpa only [hi] using hnormal
      · exact sonicFluxKernel_transverse_eq_zero hm ha hi

/-- The actual sonic center has a nonzero energy coordinate. -/
theorem sonicCenterCoefficients_energy_ne_zero {n : ℕ} {m : ℝ} (hm : 0 < m) :
    sonicCenterCoefficients n m (some none) ≠ 0 := by
  change -2 * ((sonicNaturalCenter n m).2.2 : ℂ) ≠ 0
  exact mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr (sonicNaturalCenter_temperature_pos hm).ne')

/-- Explicit coordinate normalization of every vector in the actual kernel. -/
theorem sonicFluxKernel_energy_normalization {n : ℕ} {m : ℝ} (hm : 0 < m)
    {a : CollisionCoefficients n}
    (ha : velocityMomentSymbol (sonicNaturalState n m) 1 a = 0) :
    a = (a (some none) / sonicCenterCoefficients n m (some none)) • sonicCenterCoefficients n m := by
  let c := a (some none) / sonicCenterCoefficients n m (some none)
  have hz : velocityMomentSymbol (sonicNaturalState n m) 1
      (a - c • sonicCenterCoefficients n m) = 0 := by
    change (velocityMomentSymbolL _ (sonicNaturalState_temperature_pos hm) 1)
      (a - c • sonicCenterCoefficients n m) = 0
    rw [map_sub, map_smul]
    change velocityMomentSymbol (sonicNaturalState n m) 1 a -
      c • velocityMomentSymbol (sonicNaturalState n m) 1 (sonicCenterCoefficients n m) = 0
    rw [ha, sonicCenterCoefficients_zero_flux hm, smul_zero, sub_self]
  have hE : (a - c • sonicCenterCoefficients n m) (some none) = 0 := by
    change a (some none) - c * sonicCenterCoefficients n m (some none) = 0
    dsimp only [c]
    rw [div_mul_cancel₀ _ (sonicCenterCoefficients_energy_ne_zero hm), sub_self]
  exact sub_eq_zero.mp (sonicFluxKernel_eq_zero_of_energy_eq_zero hm hz hE)

/-- Classification of all complex collision coefficients, with no restriction
on transverse momentum and no assumed kernel dimension. -/
theorem sonicFluxKernel_iff {n : ℕ} {m : ℝ} (hm : 0 < m) (a : CollisionCoefficients n) :
    velocityMomentSymbol (sonicNaturalState n m) 1 a = 0 ↔
      ∃ c : ℂ, a = c • sonicCenterCoefficients n m := by
  constructor
  · intro ha
    exact ⟨_, sonicFluxKernel_energy_normalization hm ha⟩
  · rintro ⟨c, rfl⟩
    change (velocityMomentSymbolL _ (sonicNaturalState_temperature_pos hm) 1)
      (c • sonicCenterCoefficients n m) = 0
    rw [map_smul]
    change c • velocityMomentSymbol (sonicNaturalState n m) 1 (sonicCenterCoefficients n m) = 0
    rw [sonicCenterCoefficients_zero_flux hm, smul_zero]

/-- Exact one-dimensional kernel of the actual sonic Gaussian flux operator. -/
theorem sonicFluxKernel_eq_span {n : ℕ} {m : ℝ} (hm : 0 < m) :
    LinearMap.ker (velocityMomentSymbolL (sonicNaturalState n m)
      (sonicNaturalState_temperature_pos hm) 1) =
      Submodule.span ℂ {sonicCenterCoefficients n m} := by
  ext a
  change velocityMomentSymbol (sonicNaturalState n m) 1 a = 0 ↔ _
  rw [sonicFluxKernel_iff hm, Submodule.mem_span_singleton]
  exact exists_congr fun _ => eq_comm

/-- The normalization denominator of the canonical orthogonal projection is
nonzero for the actual, unrescaled sonic center. -/
theorem sonicCenterCoefficients_pair_self_ne_zero {n : ℕ} {m : ℝ} (hm : 0 < m) :
    collisionPair (sonicCenterCoefficients n m) (sonicCenterCoefficients n m) ≠ 0 := by
  intro h
  exact sonicCenterCoefficients_ne_zero hm (collisionPair_self_eq_zero h)

/-- The existing kernel-along-range projection equals the explicitly
normalized Hermitian rank-one projection on the full coefficient space. -/
theorem fluxKernelProjection_sonic_formula {n : ℕ} {m : ℝ} (hm : 0 < m)
    (a : CollisionCoefficients n) :
    fluxKernelProjection (sonicNaturalState n m) (sonicNaturalState_temperature_pos hm) a =
      (collisionPair (sonicCenterCoefficients n m) a /
        collisionPair (sonicCenterCoefficients n m) (sonicCenterCoefficients n m)) •
          sonicCenterCoefficients n m := by
  let η := sonicNaturalState n m
  let r := sonicCenterCoefficients n m
  let hc := sonicNaturalState_temperature_pos (n := n) hm
  let P := fluxKernelProjection η hc
  obtain ⟨c, hP⟩ := (sonicFluxKernel_iff hm (P a)).mp (fluxKernelProjection_zero_flux η hc a)
  have hrange : a - P a ∈ LinearMap.range (velocityMomentSymbolL η hc 1) :=
    Submodule.sub_projection_mem (fluxKernel_isCompl_range η hc) a
  obtain ⟨b, hb⟩ := hrange
  have hh := velocityMoment_pair_kernel hc 1 (sonicCenterCoefficients_zero_flux hm) b
  change velocityMomentSymbol η 1 b = a - P a at hb
  rw [hb, collisionPair_sub_right] at hh
  have hpair : collisionPair r (P a) = collisionPair r a := (sub_eq_zero.mp hh).symm
  have hscalar : c = collisionPair r a / collisionPair r r := by
    apply (eq_div_iff (sonicCenterCoefficients_pair_self_ne_zero hm)).mpr
    rw [← collisionPair_smul_right, ← hP, hpair]
  change P a = _
  rw [hP, hscalar]

end BGK

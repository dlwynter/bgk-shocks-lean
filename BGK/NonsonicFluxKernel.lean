module

public import BGK.SonicFluxKernel

/-! # The actual Gaussian flux kernel at nonsonic physical states

We differentiate the actual Gaussian Euler flux columns and use Hermitian
symmetry. All transverse collision coefficients remain included.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter MeasureTheory
open scoped Topology ComplexConjugate

def fluxEnergyY (n : ℕ) (b : FluxState) : ℝ :=
  b.2.1 / 2 * ((gasDimension n + 2) * b.2.2 - 2 * (gasDimension n + 1) * b.2.1 ^ 2 * b.1)

def fluxEnergyP (n : ℕ) (b : FluxState) : ℝ :=
  b.2.1 / 2 * ((gasDimension n + 2) * b.1)

def fluxChartDirection (n : ℕ) (b w : FluxState) : CollisionCoefficients n :=
  naturalDirectionCoefficients (fderiv ℝ (fluxNaturalState n) b w)

theorem fluxChartDirection_Y_flux {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) :
    velocityMomentSymbol (fluxNaturalState n b) 1 (fluxChartDirection n b (1, (0, 0))) =
      (fluxEnergyY n b : ℂ) • Pi.single (some none) 1 := by
  have hγ : HasDerivAt (fun s : ℝ => (s, b.2)) (1, (0, 0)) b.1 :=
    (hasDerivAt_id b.1).prodMk (hasDerivAt_const b.1 b.2)
  funext i
  have hm := hasDerivAt_fluxVelocityMoment (n := n) (r := 1) hγ hy hp i
  have hnear : (fun s => fluxVelocityMoment n 1 i (s, b.2)) =ᶠ[𝓝 b.1]
      (fun s => fluxChartCollisionFlux n s b.2.1 b.2.2 i) := by
    have hpres := (continuous_const.mul continuous_id).continuousAt.eventually_lt
      continuous_const.continuousAt hp
    filter_upwards [lt_mem_nhds hy, hpres] with s hs hsp
    exact fluxVelocityMoment_one hs hsp i
  have hE : HasDerivAt (fun s => fluxChartCollisionFlux n s b.2.1 b.2.2 i)
      (if i = some none then fluxEnergyY n b else 0) b.1 := by
    cases i with
    | none => exact hasDerivAt_const _ _
    | some i => cases i with
      | none =>
        unfold fluxChartCollisionFlux fluxChartEnergyFlux fluxEnergyY
        simp only [ite_true]
        convert (((hasDerivAt_id b.1).const_mul ((gasDimension n + 2) * b.2.2)).sub
          (((hasDerivAt_id b.1).pow 2).const_mul ((gasDimension n + 1) * b.2.1 ^ 2))).const_mul
            (b.2.1 / 2) using 1 <;> (try funext s) <;> dsimp <;> ring
      | some j => exact hasDerivAt_const _ _
  have he := hm.unique (hE.congr_of_eventuallyEq hnear)
  change velocityMomentSymbol (fluxNaturalState n b) 1
    (naturalDirectionCoefficients (fderiv ℝ (fluxNaturalState n) b (1, (0, 0)))) i = _
  rw [velocityMomentSymbol_naturalDirection]
  change (∫ ξ, (ξ 0) ^ 1 * momentWeight (collisionMomentIndex i) ξ *
    (naturalMaxwellian (fluxNaturalState n b) ξ *
      naturalPhase (fderiv ℝ (fluxNaturalState n) b (1, (0, 0))) ξ) ∂velocityMeasure n) =
      (if i = some none then fluxEnergyY n b else 0) at he
  rw [he]
  by_cases hi : i = some none <;> simp [hi]

theorem fluxChartDirection_P_flux {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) :
    velocityMomentSymbol (fluxNaturalState n b) 1 (fluxChartDirection n b (0, (0, 1))) =
      Pi.single (some (some 0)) 1 + (fluxEnergyP n b : ℂ) • Pi.single (some none) 1 := by
  have hγ : HasDerivAt (fun s : ℝ => (b.1, (b.2.1, s))) (0, (0, 1)) b.2.2 :=
    (hasDerivAt_const b.2.2 b.1).prodMk ((hasDerivAt_const b.2.2 b.2.1).prodMk (hasDerivAt_id b.2.2))
  funext i
  have hm := hasDerivAt_fluxVelocityMoment (n := n) (r := 1) hγ hy hp i
  have hnear : (fun s => fluxVelocityMoment n 1 i (b.1, (b.2.1, s))) =ᶠ[𝓝 b.2.2]
      (fun s => fluxChartCollisionFlux n b.1 b.2.1 s i) := by
    filter_upwards [lt_mem_nhds hp] with s hs
    exact fluxVelocityMoment_one (b := (b.1, (b.2.1, s))) hy hs i
  let C : CollisionIndex n → ℝ := fun i =>
    (if i = some (some 0) then 1 else 0) + (if i = some none then fluxEnergyP n b else 0)
  have hE : HasDerivAt (fun s => fluxChartCollisionFlux n b.1 b.2.1 s i) (C i) b.2.2 := by
    cases i with
    | none => simpa [C, fluxChartCollisionFlux] using hasDerivAt_const b.2.2 b.2.1
    | some i => cases i with
      | none =>
        simp only [C, reduceCtorEq, ite_false, ite_true, zero_add]
        unfold fluxChartCollisionFlux fluxChartEnergyFlux fluxEnergyP
        convert ((((hasDerivAt_id b.2.2).const_mul (gasDimension n + 2)).mul_const b.1).sub_const
          ((gasDimension n + 1) * b.2.1 ^ 2 * b.1 ^ 2)).const_mul (b.2.1 / 2) using 1
          <;> (try funext s) <;> dsimp <;> ring
      | some j =>
        by_cases hj : j = 0
        · convert! (hasDerivAt_id b.2.2) using 1 <;> simp [C, hj, fluxChartCollisionFlux] <;> rfl
        · simpa [C, hj, fluxChartCollisionFlux] using hasDerivAt_const b.2.2 (0 : ℝ)
  have he := hm.unique (hE.congr_of_eventuallyEq hnear)
  change velocityMomentSymbol (fluxNaturalState n b) 1
    (naturalDirectionCoefficients (fderiv ℝ (fluxNaturalState n) b (0, (0, 1)))) i = _
  rw [velocityMomentSymbol_naturalDirection]
  change (∫ ξ, (ξ 0) ^ 1 * momentWeight (collisionMomentIndex i) ξ *
    (naturalMaxwellian (fluxNaturalState n b) ξ *
      naturalPhase (fderiv ℝ (fluxNaturalState n) b (0, (0, 1))) ξ) ∂velocityMeasure n) = C i at he
  rw [he]
  by_cases hi : i = some (some 0) <;> by_cases hE : i = some none <;>
    simp [C, Pi.single_apply, hi, hE]

theorem fluxNaturalState_c_pos {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) : 0 < (fluxNaturalState n b).2.2 := by
  change 0 < 1 / (2 * fluxChartTemperature b.1 b.2.1 b.2.2)
  positivity [fluxChartTemperature_pos hy hp]

theorem nonsonicFluxKernel_transverse_eq_zero {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hj0 : b.2.1 ≠ 0)
    {a : CollisionCoefficients n} (ha : velocityMomentSymbol (fluxNaturalState n b) 1 a = 0)
    {j : Fin (n + 1)} (hj : j ≠ 0) : a (some (some j)) = 0 := by
  obtain ⟨v, hv⟩ := exists_transverse_flux_column (one_div_pos.mpr hy)
    (fluxChartTemperature_pos hy hp) (b.2.1 * b.1) hj
  have hc : 1 / b.1 * (b.2.1 * b.1) = b.2.1 := by field_simp
  rw [hc] at hv
  change velocityMomentSymbol (fluxNaturalState n b) 1 v = _ at hv
  have hh := velocityMoment_pair_kernel (fluxNaturalState_c_pos hy hp) 1 ha v
  rw [hv, collisionPair_smul_right, collisionPair_single_right] at hh
  exact star_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (Complex.ofReal_ne_zero.mpr hj0))

/-- No longitudinal restriction or kernel dimension is assumed. -/
theorem nonsonicFluxKernel_eq_zero {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hj : b.2.1 ≠ 0)
    (hY : fluxEnergyY n b ≠ 0) {a : CollisionCoefficients n}
    (ha : velocityMomentSymbol (fluxNaturalState n b) 1 a = 0) : a = 0 := by
  have hc := fluxNaturalState_c_pos (n := n) hy hp
  have henergy : a (some none) = 0 := by
    have hh := velocityMoment_pair_kernel hc 1 ha (fluxChartDirection n b (1, (0, 0)))
    rw [fluxChartDirection_Y_flux hy hp, collisionPair_smul_right, collisionPair_single_right] at hh
    exact star_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (Complex.ofReal_ne_zero.mpr hY))
  have hnormal : a (some (some 0)) = 0 := by
    have hh := velocityMoment_pair_kernel hc 1 ha (fluxChartDirection n b (0, (0, 1)))
    rw [fluxChartDirection_P_flux hy hp] at hh
    have he : collisionPair a (Pi.single (some (some 0)) 1 +
        (fluxEnergyP n b : ℂ) • Pi.single (some none) 1) = conj (a (some (some 0))) := by
      simp only [collisionPair, Pi.add_apply, mul_add, Finset.sum_add_distrib,
        Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      simp [henergy, Finset.mul_sum, mul_ite]
    rw [he] at hh
    exact star_eq_zero.mp hh
  have hmass : a none = 0 := by
    have hh := velocityMoment_pair_kernel hc 1 ha (Pi.single none 1)
    rw [fluxChart_mass_flux_column hy hp] at hh
    have he : conj (a none) * (b.2.1 : ℂ) = 0 := by
      simpa [collisionPair, Fintype.sum_option, fluxChartCollisionFlux,
        apply_ite, henergy, hnormal] using hh
    exact star_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (Complex.ofReal_ne_zero.mpr hj))
  funext i
  change a i = 0
  cases i with
  | none => exact hmass
  | some i => cases i with
    | none => exact henergy
    | some j =>
      by_cases hj0 : j = 0
      · simpa only [hj0] using hnormal
      · exact nonsonicFluxKernel_transverse_eq_zero hy hp hj ha hj0

theorem nonsonicFluxKernelProjection_eq_zero {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hj : b.2.1 ≠ 0)
    (hY : fluxEnergyY n b ≠ 0) (hc : 0 < (fluxNaturalState n b).2.2) :
    fluxKernelProjection (fluxNaturalState n b) hc = 0 := by
  apply LinearMap.ext
  intro a
  apply funext
  intro i
  exact congrFun (nonsonicFluxKernel_eq_zero hy hp hj hY
    (fluxKernelProjection_zero_flux _ hc a)) i

theorem fluxEnergyY_upstream_neg (n : ℕ) {Ma : ℝ} (hMa : 1 < Ma) :
    fluxEnergyY n (1, (upstreamSpeed n Ma, momentumFlux (upstreamSpeed n Ma))) < 0 := by
  obtain ⟨hm, hs⟩ := upstream_supersonic n hMa
  unfold fluxEnergyY
  apply mul_neg_of_pos_of_neg (half_pos hm)
  dsimp only
  unfold momentumFlux
  nlinarith

theorem fluxEnergyY_downstream_pos (n : ℕ) {Ma : ℝ} (hMa : 1 < Ma) :
    0 < fluxEnergyY n (downstreamVolume (gasDimension n) (upstreamSpeed n Ma),
      (upstreamSpeed n Ma, momentumFlux (upstreamSpeed n Ma))) := by
  have hm := (upstream_supersonic n hMa).1.ne'
  have hd : gasDimension n + 1 ≠ 0 := by have := gasDimension_ge_one n; linarith
  have he : fluxEnergyY n (downstreamVolume (gasDimension n) (upstreamSpeed n Ma),
      (upstreamSpeed n Ma, momentumFlux (upstreamSpeed n Ma))) =
      -fluxEnergyY n (1, (upstreamSpeed n Ma, momentumFlux (upstreamSpeed n Ma))) := by
    unfold fluxEnergyY downstreamVolume momentumFlux
    dsimp only
    field_simp
    <;> ring
  rw [he]
  exact neg_pos.mpr (fluxEnergyY_upstream_neg n hMa)

theorem downstreamFluxState_physical (n : ℕ) {Ma : ℝ} (hMa : 1 < Ma) :
    0 < downstreamVolume (gasDimension n) (upstreamSpeed n Ma) ∧
      upstreamSpeed n Ma ^ 2 * downstreamVolume (gasDimension n) (upstreamSpeed n Ma) <
        momentumFlux (upstreamSpeed n Ma) := by
  obtain ⟨hm, hs⟩ := upstream_supersonic n hMa
  have hy := downstream_volume_lt_one (gasDimension_ge_one n) hm hs
  refine ⟨downstream_volume_pos (gasDimension_ge_one n) hm, ?_⟩
  unfold momentumFlux
  nlinarith [sq_pos_of_pos hm]

theorem upstreamFluxKernel_eq_zero (n : ℕ) {Ma : ℝ} (hMa : 1 < Ma)
    {a : CollisionCoefficients n}
    (ha : velocityMomentSymbol (fluxNaturalState n
      (1, (upstreamSpeed n Ma, momentumFlux (upstreamSpeed n Ma)))) 1 a = 0) : a = 0 := by
  apply nonsonicFluxKernel_eq_zero zero_lt_one (by dsimp [momentumFlux]; linarith)
    (upstream_supersonic n hMa).1.ne' (fluxEnergyY_upstream_neg n hMa).ne ha

theorem downstreamFluxKernel_eq_zero (n : ℕ) {Ma : ℝ} (hMa : 1 < Ma)
    {a : CollisionCoefficients n}
    (ha : velocityMomentSymbol (fluxNaturalState n
      (downstreamVolume (gasDimension n) (upstreamSpeed n Ma),
        (upstreamSpeed n Ma, momentumFlux (upstreamSpeed n Ma)))) 1 a = 0) : a = 0 :=
  nonsonicFluxKernel_eq_zero (downstreamFluxState_physical n hMa).1
    (downstreamFluxState_physical n hMa).2 (upstream_supersonic n hMa).1.ne'
    (fluxEnergyY_downstream_pos n hMa).ne' ha

theorem nonsonicKineticSymbol_kernel_eq_zero {n : ℕ} {b : FluxState}
    (hy : 0 < b.1) (hp : b.2.1 ^ 2 * b.1 < b.2.2) (hj : b.2.1 ≠ 0)
    (hY : fluxEnergyY n b ≠ 0) (k : ℝ) {a : CollisionCoefficients n}
    (ha : kineticSymbol (fluxNaturalState n b) k a = 0) : a = 0 := by
  by_cases hk : k = 0
  · subst k
    rw [kineticSymbol_zero] at ha
    exact nonsonicFluxKernel_eq_zero hy hp hj hY ha
  · exact kineticSymbol_kernel_eq_zero (fluxNaturalState_c_pos hy hp) hk ha

end BGK

module

public import BGK.SonicCompactness

/-! # The full two-point Maxwellian flux fibre above sonic speed -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

def upstreamPhysicalState (n : ℕ) (Ma : ℝ) : NaturalState n :=
  (1, (normalMean n (upstreamSpeed n Ma), 1))

def downstreamPhysicalState (n : ℕ) (Ma : ℝ) : NaturalState n :=
  let m := upstreamSpeed n Ma
  let y := downstreamVolume (gasDimension n) m
  (1 / y, (normalMean n (m * y), fluxTemperature m y))

/-- All transverse coefficients are included. The two physical states
are deduced from the actual Gaussian moment fluxes. -/
theorem maxwellian_flux_fibre {n : ℕ} {Ma ρ T : ℝ}
    (hMa : 1 < Ma) (hρ : 0 < ρ) (hT : 0 < T) (u : Velocity n)
    (hf : ∀ i, kineticFlux i (maxwellian ρ u T) = upstreamFlux n Ma i) :
    (ρ, (u, T)) = upstreamPhysicalState n Ma ∨
      (ρ, (u, T)) = downstreamPhysicalState n Ma := by
  let m := upstreamSpeed n Ma
  have hm : 0 < m := (upstream_supersonic n hMa).1
  have hf' (i : CollisionIndex n) := (hf (collisionMomentIndex i)).trans (upstreamFlux_collision n Ma i)
  have hmass : ρ * u 0 = m := by
    simpa only [kineticFlux_maxwellian_physical hρ hT, shockCollisionFlux] using hf' none
  have hum : u 0 = m / ρ := (eq_div_iff hρ.ne').mpr (by nlinarith [hmass])
  have htrans (j : Fin (n + 1)) (hj : j ≠ 0) : u j = 0 := by
    have hh := hf' (some (some j))
    simp only [kineticFlux_maxwellian_physical hρ hT, shockCollisionFlux, hj, Ne.symm hj,
      ite_false, add_zero, hmass] at hh
    exact (mul_eq_zero.mp hh).resolve_left hm.ne'
  have hue : u = normalMean n (m / ρ) := by
    funext j
    by_cases hj : j = 0
    · subst j
      simpa only [normalMean, ite_true] using hum
    · simpa only [normalMean, ite_eq_right hj] using htrans j hj
  have hp : ρ * (m / ρ) ^ 2 + ρ * T = momentumFlux m := by
    have hh := hf' (some (some (0 : Fin (n + 1))))
    simpa only [kineticFlux_maxwellian_physical hρ hT, shockCollisionFlux, ite_true,
      hum, mul_assoc, ← pow_two] using hh
  have htemp : T = fluxTemperature m (1 / ρ) := by
    apply (mul_left_cancel₀ hρ.ne')
    calc
      ρ * T = momentumFlux m - ρ * (m / ρ) ^ 2 := by linarith
      _ = ρ * fluxTemperature m (1 / ρ) := by
        unfold fluxTemperature
        field_simp
        <;> ring
  have hy : 0 < 1 / ρ := one_div_pos.mpr hρ
  have hP : m ^ 2 * (1 / ρ) < momentumFlux m := by
    have hh : 0 < (momentumFlux m - m ^ 2 * (1 / ρ)) * (1 / ρ) := by
      rw [htemp] at hT
      unfold fluxTemperature at hT
      nlinarith
    exact sub_pos.mp ((mul_pos_iff_of_pos_right hy).mp hh)
  have heq : maxwellian ρ u T = fluxChartMaxwellian n (1 / ρ) m (momentumFlux m) := by
    unfold fluxChartMaxwellian fluxChartTemperature
    rw [hue, htemp]
    simp only [one_div_one_div, mul_one_div, fluxTemperature]
  have he : eulerEnergyFlux (gasDimension n) m (1 / ρ) = energyFlux (gasDimension n) m := by
    have hh := hf' (some none)
    rw [heq, kineticFlux_fluxChartMaxwellian hy hP] at hh
    exact hh
  have hd : gasDimension n + 1 ≠ 0 := by linarith [gasDimension_ge_one n]
  have hroot := (equilibrium_volume_iff _ _ _ hd hm.ne').mp he
  rcases hroot with hy1 | hyd
  · left
    have hρ1 : ρ = 1 := by simpa only [one_mul] using ((div_eq_iff hρ.ne').mp hy1).symm
    have hu1 : u = normalMean n m := by simpa only [hρ1, div_one] using hue
    have hT1 : T = 1 := by
      simpa only [hy1, fluxTemperature, momentumFlux, one_pow, mul_one, add_sub_cancel_left] using htemp
    simp only [upstreamPhysicalState, hρ1, hu1, hT1, m]
  · right
    have hρd : ρ = 1 / downstreamVolume (gasDimension n) m := by rw [← hyd, one_div_one_div]
    have hud : u = normalMean n (m * downstreamVolume (gasDimension n) m) := by
      rw [← hyd]
      convert hue using 1 <;> ring
    have hTd : T = fluxTemperature m (downstreamVolume (gasDimension n) m) := by rw [← hyd]; exact htemp
    simp only [downstreamPhysicalState, hρd, hud, hTd, m]

end BGK

module

public import BGK.SonicLimitRigidity
public import BGK.FluxShockReconstruction
public import BGK.SonicFluxKernel

/-! # The unique Maxwellian on the sonic flux fibre

All momentum components are quantified. Transverse means vanish as a
consequence of the full flux equations and the positive sonic mass flux.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

theorem kineticFlux_maxwellian_physical {n : ℕ} {ρ T : ℝ}
    (hρ : 0 < ρ) (hT : 0 < T) (u : Velocity n) (i : CollisionIndex n) :
    kineticFlux (collisionMomentIndex i) (maxwellian ρ u T) =
      match i with
      | none => ρ * u 0
      | some none => ρ * u 0 * (squaredSpeed u + (gasDimension n + 2) * T) / 2
      | some (some j) => ρ * u 0 * u j + if (0 : Fin (n + 1)) = j then ρ * T else 0 := by
  have hh := naturalVelocityMoment_one_physical hρ hT u i
  simp only [naturalVelocityMoment, naturalMaxwellian_physicalToNatural hρ hT,
    pow_one] at hh
  cases i with
  | none => exact hh
  | some i => cases i with
    | none => exact hh
    | some j => exact hh

theorem continuous_upstreamFlux (n : ℕ) (i : MomentIndex n) :
    Continuous (fun Ma => upstreamFlux n Ma i) := by
  have hc (j : CollisionIndex n) : Continuous (fun Ma => upstreamFlux n Ma (collisionMomentIndex j)) := by
    simp only [upstreamFlux_collision]
    cases j with
    | none => unfold shockCollisionFlux upstreamSpeed; fun_prop
    | some j => cases j with
      | none => unfold shockCollisionFlux energyFlux upstreamSpeed; fun_prop
      | some j =>
        by_cases hj : j = 0 <;> simp only [shockCollisionFlux, hj, ite_true, ite_false]
        · unfold momentumFlux upstreamSpeed; fun_prop
        · exact continuous_const
  cases i with
  | mass => exact hc none
  | energy => exact hc (some none)
  | momentum j => exact hc (some (some j))

/-- No longitudinal restriction is assumed in the sonic Maxwellian
classification. The two Euler roots coincide at Mach one. -/
theorem maxwellian_sonic_flux_unique {n : ℕ} {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T)
    (u : Velocity n)
    (hf : ∀ i, kineticFlux i (maxwellian ρ u T) = upstreamFlux n 1 i) :
    ρ = 1 ∧ u = normalMean n (upstreamSpeed n 1) ∧ T = 1 := by
  let m := upstreamSpeed n 1
  have hm : 0 < m := (upstreamSpeed_sonic n).1
  have hf' (i : CollisionIndex n) := (hf (collisionMomentIndex i)).trans (upstreamFlux_collision n 1 i)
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
  have hdown : downstreamVolume (gasDimension n) m = 1 := (sonic_endstate_values n).1
  have hy1 : 1 / ρ = 1 := hroot.elim id (fun hh => hh.trans hdown)
  have hρ1 : ρ = 1 := by simpa only [one_mul] using ((div_eq_iff hρ.ne').mp hy1).symm
  refine ⟨hρ1, ?_, ?_⟩
  · simpa only [hρ1, div_one] using hue
  · simpa only [hy1, fluxTemperature, momentumFlux, one_pow, mul_one, add_sub_cancel_left] using htemp

end BGK

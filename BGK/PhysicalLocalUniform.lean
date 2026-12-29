module

public import BGK.PhasedLocalCompactness

/-! # Physical convergence at moving spatial points

The actual characteristic modulus upgrades pointwise state convergence
to convergence along any convergent sequence of spatial positions.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology
namespace CompactMaxwellianPath
variable {n : ℕ}

theorem reconstructedMoments_tendsto_moving (p : CompactMaxwellianPath n)
    (q : ℕ → CompactMaxwellianPath n)
    (hρ : ∀ k, (q k).densityCeiling = p.densityCeiling)
    (hu : ∀ k, (q k).speedSquaredCeiling = p.speedSquaredCeiling)
    (hl : ∀ k, (q k).temperatureFloor = p.temperatureFloor)
    (ht : ∀ k, (q k).temperatureCeiling = p.temperatureCeiling)
    (hρlim : ∀ x, Tendsto (fun k => (q k).rho x) atTop (𝓝 (p.rho x)))
    (hulim : ∀ x, Tendsto (fun k => (q k).mean x) atTop (𝓝 (p.mean x)))
    (hTlim : ∀ x, Tendsto (fun k => (q k).temp x) atTop (𝓝 (p.temp x)))
    (s : ℕ → ℝ) {x : ℝ} (hs : Tendsto s atTop (𝓝 x)) :
    Tendsto (fun k => (q k).reconstructedMoments (s k)) atTop (𝓝 (p.reconstructedMoments x)) := by
  have he (k : ℕ) := (q k).envelope_eq_of_bounds p (hρ k) (hu k) (hl k) (ht k)
  have hfixed : Tendsto (fun k => (q k).reconstructedMoments x) atTop (𝓝 (p.reconstructedMoments x)) :=
    tendsto_pi_nhds.mpr fun i => p.kineticMoment_tendsto_of_state_tendsto q he hρlim hulim hTlim x _
  apply hfixed.congr_dist
  have hmod (k : ℕ) : (q k).collisionSpatialModulus = p.collisionSpatialModulus := by
    funext h
    unfold collisionSpatialModulus
    simp only [(q k).momentSpatialModulus_eq_of_bounds (hρ k) (hu k) (hl k) (ht k)]
  have hd : Tendsto (fun k => dist x (s k)) atTop (𝓝 0) := by
    simpa only [dist_self] using (tendsto_const_nhds (x := x)).dist hs
  exact squeeze_zero (fun _ => dist_nonneg) (fun k => by
    simpa only [hmod k, Function.comp_apply] using (q k).dist_reconstructedMoments_le x (s k))
    (p.collisionSpatialModulus_tendsto_zero.comp hd)

theorem physicalState_tendsto_moving (p : CompactMaxwellianPath n)
    (q : ℕ → CompactMaxwellianPath n) (hp : p.MomentsMatch) (hq : ∀ k, (q k).MomentsMatch)
    (hρ : ∀ k, (q k).densityCeiling = p.densityCeiling)
    (hu : ∀ k, (q k).speedSquaredCeiling = p.speedSquaredCeiling)
    (hl : ∀ k, (q k).temperatureFloor = p.temperatureFloor)
    (ht : ∀ k, (q k).temperatureCeiling = p.temperatureCeiling)
    (hρlim : ∀ x, Tendsto (fun k => (q k).rho x) atTop (𝓝 (p.rho x)))
    (hulim : ∀ x, Tendsto (fun k => (q k).mean x) atTop (𝓝 (p.mean x)))
    (hTlim : ∀ x, Tendsto (fun k => (q k).temp x) atTop (𝓝 (p.temp x)))
    (s : ℕ → ℝ) {x : ℝ} (hs : Tendsto s atTop (𝓝 x)) :
    Tendsto (fun k => (q k).physicalState (s k)) atTop (𝓝 (p.physicalState x)) := by
  have hg := p.reconstructedMoments_tendsto_moving q hρ hu hl ht hρlim hulim hTlim s hs
  have hgi (i : CollisionIndex n) :
      Tendsto (fun k => (q k).reconstructedMoments (s k) i) atTop (𝓝 (p.reconstructedMoments x i)) :=
    (continuous_apply i).tendsto (p.reconstructedMoments x) |>.comp hg
  have hmass : p.reconstructedMoments x none = p.rho x := by
    simp only [reconstructedMoments, collisionMomentIndex, kineticMoment_mass, hp.density_eq]
  have hden : p.reconstructedMoments x none ≠ 0 := by rw [hmass]; exact (p.positive_rho x).ne'
  have hρ' : Tendsto (fun k => (q k).rho (s k)) atTop (𝓝 (p.rho x)) := by
    simpa only [Function.comp_apply, reconstructedMoments, collisionMomentIndex, kineticMoment_mass, hp.density_eq,
      (hq _).density_eq] using hgi none
  have hu' : Tendsto (fun k => (q k).mean (s k)) atTop (𝓝 (p.mean x)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have he : (fun k => (q k).mean (s k) i) = fun k =>
        (q k).reconstructedMoments (s k) (some (some i)) / (q k).reconstructedMoments (s k) none := by
      funext k
      exact (q k).mean_eq_reconstructedMoments (hq k) (s k) i
    rw [he, p.mean_eq_reconstructedMoments hp x i]
    exact (hgi _).div (hgi none) hden
  have hT' : Tendsto (fun k => (q k).temp (s k)) atTop (𝓝 (p.temp x)) := by
    have he : (fun k => (q k).temp (s k)) = fun k =>
        (2 * (q k).reconstructedMoments (s k) (some none) / (q k).reconstructedMoments (s k) none -
          squaredSpeed ((q k).mean (s k))) / gasDimension n := by
      funext k
      exact (q k).temp_eq_reconstructedMoments (hq k) (s k)
    rw [he, p.temp_eq_reconstructedMoments hp x]
    exact (((hgi _).const_mul 2).div (hgi none) hden).sub
      (continuous_squaredSpeed.continuousAt.tendsto.comp hu') |>.div_const _
  exact hρ'.prodMk_nhds (hu'.prodMk_nhds hT')

end CompactMaxwellianPath
end BGK

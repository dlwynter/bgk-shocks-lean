module

public import BGK.ReconstructionCompactness

/-! # Recovering positive physical states from limiting collision moments -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

namespace CompactMaxwellianPath
variable {n : ℕ}

theorem mean_eq_reconstructedMoments (p : CompactMaxwellianPath n) (hm : p.MomentsMatch)
    (x : ℝ) (i : Fin (n + 1)) :
    p.mean x i = p.reconstructedMoments x (some (some i)) / p.reconstructedMoments x none := by
  simp only [reconstructedMoments, collisionMomentIndex, p.collision_moments_of_momentsMatch hm,
    p.source_momentum, p.source_mass, mul_div_cancel_left₀ _ (p.positive_rho x).ne']

theorem temp_eq_reconstructedMoments (p : CompactMaxwellianPath n) (hm : p.MomentsMatch)
    (x : ℝ) :
    p.temp x = (2 * p.reconstructedMoments x (some none) / p.reconstructedMoments x none -
      squaredSpeed (p.mean x)) / gasDimension n := by
  simp only [reconstructedMoments, collisionMomentIndex, p.collision_moments_of_momentsMatch hm,
    p.source_energy, p.source_mass]
  have hd : gasDimension n ≠ 0 := ne_of_gt (by linarith [gasDimension_ge_one n])
  field_simp [(p.positive_rho x).ne', hd]
  <;> ring

/-- A compact-open limit of the actual conservative moments determines a
continuous positive physical path with the same range constants. The lower
density bound is the only additional range datum, and is preserved too. -/
theorem physical_path_of_moment_limit (p : CompactMaxwellianPath n)
    (q : ℕ → CompactMaxwellianPath n) (hm : ∀ k, (q k).MomentsMatch)
    {r : ℝ} (hr : 0 < r) (hf : ∀ k x, r ≤ (q k).rho x)
    (hρ : ∀ k, (q k).densityCeiling = p.densityCeiling)
    (hu : ∀ k, (q k).speedSquaredCeiling = p.speedSquaredCeiling)
    (hl : ∀ k, (q k).temperatureFloor = p.temperatureFloor)
    (ht : ∀ k, (q k).temperatureCeiling = p.temperatureCeiling)
    (g : C(ℝ, CollisionIndex n → ℝ))
    (hg : Tendsto (fun k => (q k).reconstructedMomentMap) atTop (𝓝 g)) :
    ∃ a : CompactMaxwellianPath n,
      a.densityCeiling = p.densityCeiling ∧ a.speedSquaredCeiling = p.speedSquaredCeiling ∧
      a.temperatureFloor = p.temperatureFloor ∧ a.temperatureCeiling = p.temperatureCeiling ∧
      (∀ x, r ≤ a.rho x) ∧
      (∀ x, Tendsto (fun k => (q k).rho x) atTop (𝓝 (a.rho x))) ∧
      (∀ x, Tendsto (fun k => (q k).mean x) atTop (𝓝 (a.mean x))) ∧
      (∀ x, Tendsto (fun k => (q k).temp x) atTop (𝓝 (a.temp x))) := by
  have hgx (x : ℝ) (i : CollisionIndex n) :
      Tendsto (fun k => (q k).reconstructedMoments x i) atTop (𝓝 (g x i)) := by
    exact ((continuous_apply i).tendsto (g x)).comp
      ((continuous_eval_const x).tendsto g |>.comp hg)
  have hρlim (x : ℝ) : Tendsto (fun k => (q k).rho x) atTop (𝓝 (g x none)) := by
    simpa only [reconstructedMoments, collisionMomentIndex, kineticMoment_mass,
      (hm _).density_eq] using hgx x none
  have hρf (x : ℝ) : r ≤ g x none := ge_of_tendsto' (hρlim x) (fun k => hf k x)
  have hρpos (x : ℝ) : 0 < g x none := hr.trans_le (hρf x)
  let u : ℝ → Velocity n := fun x i => g x (some (some i)) / g x none
  have hulim (x : ℝ) : Tendsto (fun k => (q k).mean x) atTop (𝓝 (u x)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have he : (fun k => (q k).mean x i) = fun k =>
        (q k).reconstructedMoments x (some (some i)) / (q k).reconstructedMoments x none := by
      funext k
      exact (q k).mean_eq_reconstructedMoments (hm k) x i
    rw [he]
    exact (hgx x _).div (hgx x _) (hρpos x).ne'
  let T : ℝ → ℝ := fun x => (2 * g x (some none) / g x none - squaredSpeed (u x)) / gasDimension n
  have hTlim (x : ℝ) : Tendsto (fun k => (q k).temp x) atTop (𝓝 (T x)) := by
    have he : (fun k => (q k).temp x) = fun k =>
        (2 * (q k).reconstructedMoments x (some none) / (q k).reconstructedMoments x none -
          squaredSpeed ((q k).mean x)) / gasDimension n := by
      funext k
      exact (q k).temp_eq_reconstructedMoments (hm k) x
    rw [he]
    exact (((hgx x _).const_mul 2).div (hgx x _) (hρpos x).ne').sub
      (continuous_squaredSpeed.continuousAt.tendsto.comp (hulim x)) |>.div_const _
  have hcu : Continuous u := by
    apply continuous_pi
    intro i
    exact ((continuous_apply _).comp g.continuous).div
      ((continuous_apply _).comp g.continuous) (fun x => (hρpos x).ne')
  have hcT : Continuous T := by
    exact ((((continuous_apply _).comp g.continuous).const_mul 2).div
      ((continuous_apply _).comp g.continuous) (fun x => (hρpos x).ne')).sub
      (continuous_squaredSpeed.comp hcu) |>.div_const _
  let a : CompactMaxwellianPath n :=
    { rho := fun x => g x none
      mean := u
      temp := T
      continuous_rho := (continuous_apply _).comp g.continuous
      continuous_mean := hcu
      continuous_temp := hcT
      positive_rho := hρpos
      densityCeiling := p.densityCeiling
      speedSquaredCeiling := p.speedSquaredCeiling
      temperatureFloor := p.temperatureFloor
      temperatureCeiling := p.temperatureCeiling
      floor_pos := p.floor_pos
      rho_le := fun x => le_of_tendsto' (hρlim x) (fun k => by simpa only [hρ k] using (q k).rho_le x)
      speed_le := fun x => le_of_tendsto' (continuous_squaredSpeed.continuousAt.tendsto.comp (hulim x))
        (fun k => by simpa only [hu k, Function.comp_apply] using (q k).speed_le x)
      floor_le := fun x => ge_of_tendsto' (hTlim x) (fun k => by simpa only [hl k] using (q k).floor_le x)
      temp_le := fun x => le_of_tendsto' (hTlim x) (fun k => by simpa only [ht k] using (q k).temp_le x) }
  exact ⟨a, rfl, rfl, rfl, rfl, hρf, hρlim, hulim, hTlim⟩

theorem exists_physical_subsequence (p : CompactMaxwellianPath n)
    (q : ℕ → CompactMaxwellianPath n) (hm : ∀ k, (q k).MomentsMatch)
    {r : ℝ} (hr : 0 < r) (hf : ∀ k x, r ≤ (q k).rho x)
    (hρ : ∀ k, (q k).densityCeiling = p.densityCeiling)
    (hu : ∀ k, (q k).speedSquaredCeiling = p.speedSquaredCeiling)
    (hl : ∀ k, (q k).temperatureFloor = p.temperatureFloor)
    (ht : ∀ k, (q k).temperatureCeiling = p.temperatureCeiling) :
    ∃ a : CompactMaxwellianPath n, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      a.densityCeiling = p.densityCeiling ∧ a.speedSquaredCeiling = p.speedSquaredCeiling ∧
      a.temperatureFloor = p.temperatureFloor ∧ a.temperatureCeiling = p.temperatureCeiling ∧
      (∀ x, r ≤ a.rho x) ∧
      (∀ x, Tendsto (fun k => (q (φ k)).rho x) atTop (𝓝 (a.rho x))) ∧
      (∀ x, Tendsto (fun k => (q (φ k)).mean x) atTop (𝓝 (a.mean x))) ∧
      (∀ x, Tendsto (fun k => (q (φ k)).temp x) atTop (𝓝 (a.temp x))) := by
  obtain ⟨g, φ, hφ, hg⟩ := p.exists_reconstructedMoments_subsequence q hρ hu hl ht
  obtain ⟨a, ha⟩ := p.physical_path_of_moment_limit (fun k => q (φ k)) (fun k => hm (φ k)) hr
    (fun k => hf (φ k)) (fun k => hρ (φ k)) (fun k => hu (φ k)) (fun k => hl (φ k))
    (fun k => ht (φ k)) g hg
  exact ⟨a, φ, hφ, ha⟩

end CompactMaxwellianPath
end BGK

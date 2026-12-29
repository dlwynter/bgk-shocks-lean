module

public import BGK.CommonEntropyControl
public import Mathlib.Topology.Order.MonotoneConvergence

/-! # Every compact-range sonic limit has zero entropy production -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

namespace CompactMaxwellianPath
variable {n : ℕ} {p : CompactMaxwellianPath n}

theorem IsShockMomentPath.entropyFlux_oscillation {Ma : ℝ}
    (hp : p.IsShockMomentPath Ma) (hMa : 1 < Ma) (x y : ℝ) :
    |kineticEntropyFlux (p.reconstruct x) - kineticEntropyFlux (p.reconstruct y)| ≤
      shockEntropyBudget n Ma := by
  have ha := hp.entropyFlux_antitone hMa
  have hl := hp.entropyFlux_limits hMa
  have hxu := ha.ge_of_tendsto hl.1 x
  have hxl := ha.le_of_tendsto hl.2 x
  have hyu := ha.ge_of_tendsto hl.1 y
  have hyl := ha.le_of_tendsto hl.2 y
  rw [← endstate_entropy_difference hMa]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem EntropyControl.equilibrium_of_entropyFlux_constant (c : p.EntropyControl)
    (hm : p.MomentsMatch)
    (hH : ∀ a b, kineticEntropyFlux (p.reconstruct a) = kineticEntropyFlux (p.reconstruct b))
    (x : ℝ) : p.reconstruct x =ᵐ[velocityMeasure n] p.source x := by
  apply (c.dissipation_eq_zero_iff x).mp
  have he : (fun y => kineticEntropyFlux (p.reconstruct y)) = fun _ => kineticEntropyFlux (p.reconstruct 0) :=
    funext fun y => hH y 0
  have hh := c.hasDerivAt_entropyFlux hm x
  rw [he] at hh
  exact neg_eq_zero.mp (hh.unique (hasDerivAt_const x (kineticEntropyFlux (p.reconstruct 0))))

/-- Actual sonic compact limits are equilibria at every section. Both moment
consistency and entropy-flux continuity are proved by Gaussian domination. -/
theorem equilibrium_of_sonic_state_limit (p : CompactMaxwellianPath n)
    (q : ℕ → CompactMaxwellianPath n) (Ma : ℕ → ℝ)
    (hq : ∀ k, (q k).IsShockMomentPath (Ma k)) (hMa : ∀ k, 1 < Ma k)
    (hsonic : Tendsto Ma atTop (𝓝 1))
    {r : ℝ} (hr : 0 < r) (hpf : ∀ x, r ≤ p.rho x) (hf : ∀ k x, r ≤ (q k).rho x)
    (hρ : ∀ k, (q k).densityCeiling = p.densityCeiling)
    (hu : ∀ k, (q k).speedSquaredCeiling = p.speedSquaredCeiling)
    (hl : ∀ k, (q k).temperatureFloor = p.temperatureFloor)
    (ht : ∀ k, (q k).temperatureCeiling = p.temperatureCeiling)
    (hρlim : ∀ x, Tendsto (fun k => (q k).rho x) atTop (𝓝 (p.rho x)))
    (hulim : ∀ x, Tendsto (fun k => (q k).mean x) atTop (𝓝 (p.mean x)))
    (hTlim : ∀ x, Tendsto (fun k => (q k).temp x) atTop (𝓝 (p.temp x))) :
    p.MomentsMatch ∧ (∀ x, p.reconstruct x =ᵐ[velocityMeasure n] p.source x) ∧
      ∀ x y, p.rho x = p.rho y ∧ p.mean x = p.mean y ∧ p.temp x = p.temp y := by
  have he (k : ℕ) := (q k).envelope_eq_of_bounds p (hρ k) (hu k) (hl k) (ht k)
  have hm := p.momentsMatch_of_state_tendsto q (fun k => (hq k).momentsMatch) he hρlim hulim hTlim
  have hH (x : ℝ) := p.entropyFlux_tendsto_of_state_tendsto q hr hpf hf hρ hu hl ht hρlim hulim hTlim x
  have hconst (x y : ℝ) : kineticEntropyFlux (p.reconstruct x) = kineticEntropyFlux (p.reconstruct y) := by
    have hh : |kineticEntropyFlux (p.reconstruct x) - kineticEntropyFlux (p.reconstruct y)| ≤ 0 :=
      le_of_tendsto_of_tendsto' ((hH x).sub (hH y)).abs
        ((shockEntropyBudget_tendsto_sonic n).comp hsonic)
        (fun k => (hq k).entropyFlux_oscillation (hMa k) x y)
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))
  have heq := (p.entropyControl hr hpf).equilibrium_of_entropyFlux_constant hm hconst
  exact ⟨hm, heq, p.state_constant_of_equilibrium hm heq⟩

end CompactMaxwellianPath
end BGK

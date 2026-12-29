module

public import BGK.NaturalCoordinates
public import BGK.MomentProblem
public import BGK.Entropy
public import BGK.NaturalKernelMoments

/-! # Gaussian logarithmic control for actual canonical BGK profiles

A positive density floor, obtained from the shock endpoints below, places
the physical path in bounded natural coordinates. Its Gaussian lower bound
survives characteristic averaging. Thus the logarithms of both the source
and reconstruction have uniform quadratic velocity bounds.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

theorem abs_log_le_of_exp_bounds {a C : ℝ}
    (hl : Real.exp (-C) ≤ a) (hu : a ≤ Real.exp C) :
    0 < a ∧ |Real.log a| ≤ C := by
  have ha := (Real.exp_pos (-C)).trans_le hl
  exact ⟨ha, abs_le.mpr ⟨(Real.le_log_iff_exp_le ha).mpr hl,
    (Real.log_le_iff_le_exp ha).mpr hu⟩⟩

namespace CompactMaxwellianPath

variable {n : ℕ} (p : CompactMaxwellianPath n)

theorem exists_source_reconstruct_log_bound {r : ℝ} (hr : 0 < r)
    (hfloor : ∀ x, r ≤ p.rho x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ξ,
      0 < p.reconstruct x ξ ∧
      |Real.log (p.source x ξ)| ≤ C * (1 + squaredSpeed ξ) ∧
      |Real.log (p.reconstruct x ξ)| ≤ C * (1 + squaredSpeed ξ) := by
  obtain ⟨κ, _, A, _, hA⟩ := p.exists_natural_coordinates hr hfloor
  let C := (‖A‖ + 1) * (gasDimension n + 2)
  have hC : 0 < C := by dsimp [C]; positivity [gasDimension_ge_one n]
  have hb (y : ℝ) (ξ : Velocity n) :
      |naturalPhase (A y) ξ| ≤ C * (1 + squaredSpeed ξ) := by
    apply (abs_naturalPhase_le (A y) ξ).trans
    have hnorm : ‖A y‖ ≤ ‖A‖ + 1 := (A.norm_coe_le_norm y).trans (by linarith)
    simpa only [naturalPhaseWeight, C, mul_assoc] using
      mul_le_mul_of_nonneg_right hnorm (naturalPhaseWeight_pos ξ).le
  have hs (y : ℝ) (ξ : Velocity n) :
      p.source y ξ = Real.exp (naturalPhase (A y) ξ) := by
    rw [hA y]
    exact (naturalMaxwellian_physicalToNatural (p.positive_rho y) (p.temp_pos y) (p.mean y) ξ).symm
  have hlo (y : ℝ) (ξ : Velocity n) :
      Real.exp (-(C * (1 + squaredSpeed ξ))) ≤ p.source y ξ := by
    rw [hs]
    exact Real.exp_le_exp.mpr (abs_le.mp (hb y ξ)).1
  have hup (y : ℝ) (ξ : Velocity n) :
      p.source y ξ ≤ Real.exp (C * (1 + squaredSpeed ξ)) := by
    rw [hs]
    exact Real.exp_le_exp.mpr (abs_le.mp (hb y ξ)).2
  refine ⟨C, hC, fun x ξ => ?_⟩
  have hrl : Real.exp (-(C * (1 + squaredSpeed ξ))) ≤ p.reconstruct x ξ := by
    change Real.exp (-(C * (1 + squaredSpeed ξ))) ≤
      exponentialAverage (fun s => p.source (x - ξ 0 * s) ξ)
    have hh := exponentialAverage_mono (p := fun _ => Real.exp (-(C * (1 + squaredSpeed ξ))))
      (q := fun s => p.source (x - ξ 0 * s) ξ)
      continuous_const ((p.continuous_source_spatial ξ).comp
        (continuous_const.sub (continuous_const.mul continuous_id)))
      (fun _ => le_rfl) (fun s => p.abs_source_le_envelope _ _) (fun s => hlo _ ξ)
    simpa only [exponentialAverage_const] using hh
  have hru : p.reconstruct x ξ ≤ Real.exp (C * (1 + squaredSpeed ξ)) := by
    exact (le_abs_self _).trans (abs_transportAverage_le _ _ (p.continuous_source_spatial ξ)
      (fun y => by rw [abs_of_pos (p.source_pos y ξ)]; exact hup y ξ))
  have hlog := abs_log_le_of_exp_bounds hrl hru
  exact ⟨hlog.1, (abs_log_le_of_exp_bounds (hlo x ξ) (hup x ξ)).2, hlog.2⟩

theorem polynomial_envelope_integrable (k : ℕ) :
    Integrable (fun ξ => (1 + squaredSpeed ξ) ^ k * p.envelope ξ) (velocityMeasure n) := by
  convert (polynomial_gaussian_integrable p.envelopeRate_pos k).const_mul p.envelopeCoefficient using 1
  funext ξ
  unfold envelope
  ring

theorem IsShockMomentPath.density_floor {p : CompactMaxwellianPath n} {Ma : ℝ}
    (hp : p.IsShockMomentPath Ma) (hMa : 1 < Ma) :
    ∃ r : ℝ, 0 < r ∧ ∀ x, r ≤ p.rho x := by
  obtain ⟨r, hr, h⟩ := (hp.admissible hMa).density_positive_lower_bound hMa
  exact ⟨r, hr, fun x => by simpa only [hp.momentsMatch.density_eq] using h x⟩

theorem IsShockMomentPath.exists_log_bound {p : CompactMaxwellianPath n} {Ma : ℝ}
    (hp : p.IsShockMomentPath Ma) (hMa : 1 < Ma) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ξ,
      0 < p.reconstruct x ξ ∧
      |Real.log (p.source x ξ)| ≤ C * (1 + squaredSpeed ξ) ∧
      |Real.log (p.reconstruct x ξ)| ≤ C * (1 + squaredSpeed ξ) := by
  obtain ⟨r, hr, hfloor⟩ := hp.density_floor hMa
  exact p.exists_source_reconstruct_log_bound hr hfloor

end CompactMaxwellianPath

end BGK

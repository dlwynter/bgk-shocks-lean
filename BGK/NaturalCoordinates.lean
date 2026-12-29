module

public import BGK.NaturalMomentMap
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Coverage of compact physical Maxwellian paths by the natural chart

Every compact physical path with a uniform positive density floor lies
in one of the open natural-coordinate Gaussian domains. Thus the analytic
construction applies to the physical paths used in the shock problem.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology ContDiff BoundedContinuousFunction

theorem contDiffAt_physicalToNatural {n : ℕ} {a : NaturalState n}
    (hρ : 0 < a.1) (hT : 0 < a.2.2) :
    ContDiffAt ℝ ∞ (fun b : NaturalState n => physicalToNatural b.1 b.2.1 b.2.2) a := by
  unfold physicalToNatural squaredSpeed
  fun_prop (disch := positivity)

theorem naturalPath_of_positive_physicalPath {n : ℕ} (P : NaturalPath n)
    {ρ₀ T₀ : ℝ} (hρ₀ : 0 < ρ₀) (hT₀ : 0 < T₀)
    (hρ : ∀ x, ρ₀ ≤ (P x).1) (hT : ∀ x, T₀ ≤ (P x).2.2) :
    ∃ A : NaturalPath n, ∀ x, A x = physicalToNatural (P x).1 (P x).2.1 (P x).2.2 := by
  let K : Set (NaturalState n) :=
    Metric.closedBall 0 ‖P‖ ∩ {a | ρ₀ ≤ a.1} ∩ {a | T₀ ≤ a.2.2}
  have hK : IsCompact K := ((isCompact_closedBall (0 : NaturalState n) ‖P‖).inter_right
    (isClosed_le continuous_const continuous_fst)).inter_right
    (isClosed_le continuous_const continuous_snd.snd)
  have hmem (x : ℝ) : P x ∈ K :=
    ⟨⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using P.norm_coe_le_norm x, hρ x⟩, hT x⟩
  have hc : ContinuousOn (fun a : NaturalState n => physicalToNatural a.1 a.2.1 a.2.2) K :=
    fun a ha => (contDiffAt_physicalToNatural (hρ₀.trans_le ha.1.2) (hT₀.trans_le ha.2)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  have hf : Continuous (fun x => physicalToNatural (P x).1 (P x).2.1 (P x).2.2) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (contDiffAt_physicalToNatural (hρ₀.trans_le (hρ x)) (hT₀.trans_le (hT x))).continuousAt.comp P.continuous.continuousAt
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hf C (fun x => hC _ (hmem x)), fun _ => rfl⟩

theorem physicalNaturalPath_interior {n : ℕ} {P A : NaturalPath n} {T₁ : ℝ}
    (hT : ∀ x, 0 < (P x).2.2) (hT₁ : 0 < T₁) (hupper : ∀ x, (P x).2.2 ≤ T₁)
    (hcoord : ∀ x, A x = physicalToNatural (P x).1 (P x).2.1 (P x).2.2) :
    A ∈ NaturalPathInterior (1 / (8 * T₁)) := by
  refine ⟨1 / (8 * T₁), by positivity, fun x => ?_⟩
  rw [hcoord x]
  change 2 * (1 / (8 * T₁)) + 1 / (8 * T₁) ≤ 1 / (2 * (P x).2.2)
  have hc := one_div_le_one_div_of_le (show 0 < 2 * (P x).2.2 by positivity [hT x])
    (mul_le_mul_of_nonneg_left (hupper x) (by norm_num : (0 : ℝ) ≤ 2))
  have hleft : 2 * (1 / (8 * T₁)) + 1 / (8 * T₁) ≤ 1 / (2 * T₁) := by
    have hden : 0 < 8 * T₁ := by positivity
    field_simp
    nlinarith
  exact hleft.trans hc

namespace CompactMaxwellianPath

theorem exists_natural_coordinates {n : ℕ} (p : CompactMaxwellianPath n)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hfloor : ∀ x, ρ₀ ≤ p.rho x) :
    ∃ κ > 0, ∃ A : NaturalPath n, A ∈ NaturalPathInterior κ ∧
      ∀ x, A x = physicalToNatural (p.rho x) (p.mean x) (p.temp x) := by
  let C := p.densityCeiling + (1 + p.speedSquaredCeiling) + p.temperatureCeiling
  have hCρ : p.densityCeiling ≤ C := by
    dsimp [C]
    linarith [p.speedSquaredCeiling_nonneg, p.temperatureCeiling_pos]
  have hCu : 1 + p.speedSquaredCeiling ≤ C := by
    dsimp [C]
    linarith [p.densityCeiling_pos, p.temperatureCeiling_pos]
  have hCT : p.temperatureCeiling ≤ C := by
    dsimp [C]
    linarith [p.densityCeiling_pos, p.speedSquaredCeiling_nonneg]
  have hbound (x : ℝ) : ‖(p.rho x, (p.mean x, p.temp x))‖ ≤ C := by
    rw [Prod.norm_def, Prod.norm_def]
    apply max_le
    · rw [Real.norm_eq_abs, abs_of_pos (p.positive_rho x)]
      exact (p.rho_le x).trans hCρ
    · apply max_le
      · apply (pi_norm_le_iff_of_nonneg (by linarith [p.densityCeiling_pos, p.speedSquaredCeiling_nonneg,
          p.temperatureCeiling_pos] : 0 ≤ C)).2
        intro i
        rw [Real.norm_eq_abs]
        exact ((abs_coordinate_le_one_add_sq (p.mean x) i).trans
          (add_le_add le_rfl ((coordinate_square_le_squaredSpeed (p.mean x) i).trans (p.speed_le x)))).trans hCu
      · rw [Real.norm_eq_abs, abs_of_pos (p.temp_pos x)]
        exact (p.temp_le x).trans hCT
  let P : NaturalPath n := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => (p.rho x, (p.mean x, p.temp x)))
    (p.continuous_rho.prodMk (p.continuous_mean.prodMk p.continuous_temp)) C hbound
  obtain ⟨A, hA⟩ := naturalPath_of_positive_physicalPath P hρ₀ p.floor_pos hfloor p.floor_le
  refine ⟨1 / (8 * p.temperatureCeiling), by positivity [p.temperatureCeiling_pos], A, ?_, hA⟩
  exact physicalNaturalPath_interior p.temp_pos p.temperatureCeiling_pos p.temp_le hA

end CompactMaxwellianPath

end BGK

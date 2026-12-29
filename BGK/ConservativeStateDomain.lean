module

public import BGK.PhysicalBoundarySeparation

/-! # The full conservative physical domain for continuation -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter
open scoped Topology ContDiff

def conservativeTemperature (n : ℕ) (U : ConservativeState) : ℝ :=
  (2 * U.2.2 / U.1 - (U.2.1 / U.1) ^ 2) / gasDimension n

def conservativeToPhysical (n : ℕ) (U : ConservativeState) : NaturalState n :=
  (U.1, (normalMean n (U.2.1 / U.1), conservativeTemperature n U))

theorem conservativeTemperature_pos {n : ℕ} {U : ConservativeState}
    (hU : U ∈ conservativePhysicalDomain) : 0 < conservativeTemperature n U := by
  have hd : 0 < gasDimension n := lt_of_lt_of_le zero_lt_one (gasDimension_ge_one n)
  apply div_pos _ hd
  have he : 2 * U.2.2 / U.1 - (U.2.1 / U.1) ^ 2 =
      (2 * U.1 * U.2.2 - U.2.1 ^ 2) / U.1 ^ 2 := by field_simp <;> ring
  rw [he]
  exact div_pos (sub_pos.mpr hU.2) (sq_pos_of_pos hU.1)

theorem conservativePhysicalState_conservativeToPhysical (n : ℕ) {U : ConservativeState}
    (hU : 0 < U.1) : conservativePhysicalState (conservativeToPhysical n U) = U := by
  have hd : gasDimension n ≠ 0 := (lt_of_lt_of_le zero_lt_one (gasDimension_ge_one n)).ne'
  unfold conservativePhysicalState conservativeToPhysical
  simp only [squaredSpeed_normalMean, normalMean, ite_true]
  apply Prod.ext
  · rfl
  apply Prod.ext
  · exact mul_div_cancel₀ _ hU.ne'
  · unfold conservativeTemperature
    field_simp
    <;> ring

theorem conservativeToPhysical_conservativePhysicalState (n : ℕ) {ρ u T : ℝ} (hρ : 0 < ρ) :
    conservativeToPhysical n (conservativePhysicalState (ρ, (normalMean n u, T))) =
      (ρ, (normalMean n u, T)) := by
  have hd : gasDimension n ≠ 0 := (lt_of_lt_of_le zero_lt_one (gasDimension_ge_one n)).ne'
  unfold conservativeToPhysical conservativePhysicalState conservativeTemperature
  simp only [squaredSpeed_normalMean, normalMean, ite_true]
  have hj : ρ * u / ρ = u := mul_div_cancel_left₀ u hρ.ne'
  rw [hj]
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  field_simp
  <;> ring

theorem contDiffAt_conservativeToPhysical (n : ℕ) {U : ConservativeState} (hU : 0 < U.1) :
    ContDiffAt ℝ ∞ (conservativeToPhysical n) U := by
  unfold conservativeToPhysical
  apply contDiffAt_fst.prodMk
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro i
    by_cases hi : i = 0
    · simp only [normalMean, hi, ite_true]
      fun_prop (disch := exact hU.ne')
    · simp only [normalMean, hi, ite_false]
      exact contDiffAt_const
  · unfold conservativeTemperature
    fun_prop (disch := exact hU.ne')

theorem conservativePhysicalDomain_iff_quadratic {U : ConservativeState} :
    U ∈ conservativePhysicalDomain ↔
      0 < U.1 ∧ ∀ t : ℝ, 0 < U.1 * t ^ 2 + 2 * U.2.1 * t + 2 * U.2.2 := by
  constructor
  · intro hU
    refine ⟨hU.1, fun t => ?_⟩
    have hdisc : 0 < 2 * U.1 * U.2.2 - U.2.1 ^ 2 := sub_pos.mpr hU.2
    have hq : 0 < U.1 * (U.1 * t ^ 2 + 2 * U.2.1 * t + 2 * U.2.2) := by
      nlinarith [sq_nonneg (U.1 * t + U.2.1)]
    exact (mul_pos_iff_of_pos_left hU.1).mp hq
  · rintro ⟨hρ, hq⟩
    refine ⟨hρ, ?_⟩
    have hh := hq (-U.2.1 / U.1)
    have he : U.1 * (-U.2.1 / U.1) ^ 2 + 2 * U.2.1 * (-U.2.1 / U.1) + 2 * U.2.2 =
        (2 * U.1 * U.2.2 - U.2.1 ^ 2) / U.1 := by field_simp <;> ring
    rw [he] at hh
    exact sub_pos.mp ((div_pos_iff_of_pos_right hρ).mp hh)

theorem convex_conservativePhysicalDomain : Convex ℝ conservativePhysicalDomain := by
  intro U hU V hV a b ha hb hab
  have hu := conservativePhysicalDomain_iff_quadratic.mp hU
  have hv := conservativePhysicalDomain_iff_quadratic.mp hV
  apply conservativePhysicalDomain_iff_quadratic.mpr
  have hpos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < a * u + b * v := by
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      simpa only [ha0, hb1, zero_mul, one_mul, zero_add] using hv
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hu) (mul_nonneg hb hv.le)
  constructor
  · exact hpos hu.1 hv.1
  · intro t
    have hh := hpos (hu.2 t) (hv.2 t)
    change 0 < (a * U.1 + b * V.1) * t ^ 2 + 2 * (a * U.2.1 + b * V.2.1) * t +
      2 * (a * U.2.2 + b * V.2.2)
    nlinarith [hh]

theorem conservative_endstates_mem_domain (n : ℕ) {Ma : ℝ} (hMa : 1 < Ma) :
    conservativePhysicalState (upstreamPhysicalState n Ma) ∈ conservativePhysicalDomain ∧
      conservativePhysicalState (downstreamPhysicalState n Ma) ∈ conservativePhysicalDomain := by
  have hm := upstream_supersonic n hMa
  have hd := gasDimension_ge_one n
  exact ⟨conservativePhysicalState_mem_domain _ zero_lt_one zero_lt_one,
    conservativePhysicalState_mem_domain _ (one_div_pos.mpr (downstream_volume_pos hd hm.1))
      (zero_lt_one.trans (downstream_temperature_gt_one hd hm.1 hm.2))⟩

theorem conservativeReference_mem_domain (n : ℕ) {Ma : ℝ} (hMa : 1 < Ma) (x : ℝ) :
    conservativeReference n Ma x ∈ conservativePhysicalDomain := by
  have hw := referenceWeight_bounds x
  have he := conservative_endstates_mem_domain n hMa
  exact convex_conservativePhysicalDomain he.1 he.2 (sub_nonneg.mpr hw.2) hw.1 (by ring)

end BGK

module

public import BGK.PhasedZeroSetCompactness
public import Mathlib.Topology.MetricSpace.Thickening

/-! # Uniform separation of all finite-Mach shocks from the physical boundary -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology ZeroAtInfty

/-- The open conservative state domain: positive density and internal energy. -/
def conservativePhysicalDomain : Set ConservativeState :=
  {U | 0 < U.1 ∧ U.2.1 ^ 2 < 2 * U.1 * U.2.2}

theorem isOpen_conservativePhysicalDomain : IsOpen conservativePhysicalDomain :=
  (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt (continuous_snd.fst.pow 2) ((continuous_const.mul continuous_fst).mul continuous_snd.snd))

theorem conservativePhysicalState_mem_domain {n : ℕ} (a : NaturalState n)
    (hρ : 0 < a.1) (hT : 0 < a.2.2) :
    conservativePhysicalState a ∈ conservativePhysicalDomain := by
  have hd : 0 < gasDimension n := lt_of_lt_of_le zero_lt_one (gasDimension_ge_one n)
  have hu := coordinate_square_le_squaredSpeed a.2.1 0
  have hpos : 0 < squaredSpeed a.2.1 + gasDimension n * a.2.2 - (a.2.1 0) ^ 2 := by
    linarith [mul_pos hd hT]
  change 0 < a.1 ∧ (a.1 * a.2.1 0) ^ 2 <
    2 * a.1 * (a.1 * (squaredSpeed a.2.1 + gasDimension n * a.2.2) / 2)
  exact ⟨hρ, by nlinarith [mul_pos (sq_pos_of_pos hρ) hpos]⟩

/-- A single positive conservative-state margin applies to every original
admissible profile in the interval, without any phase restriction. -/
theorem exists_uniform_finiteMach_physical_margin (n : ℕ) {Ma₀ Ma₁ : ℝ}
    (hMa₀ : 1 < Ma₀) (horder : Ma₀ ≤ Ma₁) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Ma ∈ Icc Ma₀ Ma₁, ∀ f : ℝ → Velocity n → ℝ,
      AdmissibleProfile n Ma f → ∀ x,
        Metric.closedBall (profileConservativeState f x) ε ⊆ conservativePhysicalDomain := by
  obtain ⟨H, θ, A, _, hθ, _, hc⟩ := exists_uniform_finiteMach_canonical_paths n hMa₀ horder
  let B := H + (1 + A) + A
  let K : Set (NaturalState n) :=
    Metric.closedBall 0 B ∩ {a | (1 : ℝ) / 2 ≤ a.1} ∩ {a | θ ≤ a.2.2}
  have hK : IsCompact K := ((isCompact_closedBall (0 : NaturalState n) B).inter_right
    (isClosed_le continuous_const continuous_fst)).inter_right
    (isClosed_le continuous_const continuous_snd.snd)
  have hC : IsCompact (conservativePhysicalState '' K) :=
    hK.image (continuous_conservativePhysicalState n)
  have hsub : conservativePhysicalState '' K ⊆ conservativePhysicalDomain := by
    rintro U ⟨a, ha, rfl⟩
    exact conservativePhysicalState_mem_domain a (lt_of_lt_of_le (by norm_num) ha.1.2)
      (hθ.trans_le ha.2)
  obtain ⟨ε, hε, he⟩ := hC.exists_cthickening_subset_open isOpen_conservativePhysicalDomain hsub
  refine ⟨ε, hε, fun Ma hMI f hf x => ?_⟩
  obtain ⟨p, hp, hρ, hu, hl, ht, hfloor, hae⟩ := hc Ma hMI f hf
  have hmem : p.physicalState x ∈ K := by
    refine ⟨⟨?_, hfloor x⟩, ?_⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right, CompactMaxwellianPath.physicalState,
        B, hρ, hu, ht] using p.physical_state_norm_bound x
    · change θ ≤ p.temp x
      simpa only [hl] using p.floor_le x
  have hU : profileConservativeState f x ∈ conservativePhysicalState '' K := by
    rw [profileConservativeState_eq_of_ae hp hae]
    exact mem_image_of_mem _ hmem
  intro U hdist
  exact he (Metric.mem_cthickening_of_dist_le U (profileConservativeState f x) ε _ hU hdist)

/-- Uniform positive separation in the actual reference-path coordinates. -/
theorem completePhasedBGKZeroSet_uniform_separation (n : ℕ) {Ma₀ Ma₁ : ℝ}
    (hMa₀ : 1 < Ma₀) (horder : Ma₀ ≤ Ma₁) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ completePhasedBGKZeroSet n Ma₀ Ma₁, ∀ x,
      Metric.closedBall (conservativeReference n z.1 x + z.2 x) ε ⊆ conservativePhysicalDomain := by
  obtain ⟨ε, hε, he⟩ := exists_uniform_finiteMach_physical_margin n hMa₀ horder
  refine ⟨ε, hε, fun z hz x => ?_⟩
  obtain ⟨hI, f, hf, _, hpath⟩ := hz
  rw [hpath x, add_sub_cancel]
  exact he z.1 hI f hf x

/-- The same margin permits arbitrary C₀ perturbations of that size in
the uniform norm while keeping every spatial state physical. -/
theorem completePhasedBGKZeroSet_uniform_C0_margin (n : ℕ) {Ma₀ Ma₁ : ℝ}
    (hMa₀ : 1 < Ma₀) (horder : Ma₀ ≤ Ma₁) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ completePhasedBGKZeroSet n Ma₀ Ma₁,
      ∀ w : ConservativeDeviation, dist w z.2 ≤ ε → ∀ x,
        conservativeReference n z.1 x + w x ∈ conservativePhysicalDomain := by
  obtain ⟨ε, hε, he⟩ := completePhasedBGKZeroSet_uniform_separation n hMa₀ horder
  refine ⟨ε, hε, fun z hz w hw x => he z hz x ?_⟩
  rw [Metric.mem_closedBall, dist_add_left]
  exact (BoundedContinuousFunction.dist_coe_le_dist (f := w.toBCF) (g := z.2.toBCF) x).trans hw

/-- The concrete finite-interval compactness milestone, with its physical
boundary margin. Its only hypotheses are the dimension and interval endpoints. -/
theorem finiteMach_phased_BGK_compactness (n : ℕ) {Ma₀ Ma₁ : ℝ}
    (hMa₀ : 1 < Ma₀) (horder : Ma₀ ≤ Ma₁) :
    IsCompact (completePhasedBGKZeroSet n Ma₀ Ma₁) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ completePhasedBGKZeroSet n Ma₀ Ma₁, ∀ x,
        Metric.closedBall (conservativeReference n z.1 x + z.2 x) ε ⊆ conservativePhysicalDomain :=
  ⟨isCompact_completePhasedBGKZeroSet n hMa₀ horder,
    completePhasedBGKZeroSet_uniform_separation n hMa₀ horder⟩

end BGK

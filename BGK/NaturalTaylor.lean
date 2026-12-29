module

public import BGK.NaturalMaxwellian

/-! # Uniform Taylor estimates for the actual Maxwellian and all its derivatives -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology

theorem exp_segment_lipschitz {a b E : ℝ}
    (hE : ∀ t ∈ Icc (0 : ℝ) 1, Real.exp (a + t * b) ≤ E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |Real.exp (a + t * b) - Real.exp a| ≤ (E * |b|) * t := by
  have hD (s : ℝ) : HasDerivAt (fun r => Real.exp (a + r * b))
      (b * Real.exp (a + s * b)) s := by
    convert (((hasDerivAt_id s).mul_const b).const_add a).exp using 1
    · rfl
    · simp only [id_eq, one_mul]
      ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := (0 : ℝ)) (b := 1) (C := E * |b|) (fun s _ => (hD s).hasDerivWithinAt) ?_ t ht
  · simpa only [zero_mul, add_zero, sub_zero, Real.norm_eq_abs] using h
  intro s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hE s ⟨hs.1, hs.2.le⟩) (abs_nonneg b)

theorem exp_segment_taylor {a b E : ℝ}
    (hE : ∀ t ∈ Icc (0 : ℝ) 1, Real.exp (a + t * b) ≤ E) :
    |Real.exp (a + b) - Real.exp a - Real.exp a * b| ≤ E * b ^ 2 := by
  have hE0 : 0 ≤ E := (Real.exp_pos a).le.trans (by simpa using hE 0 ⟨le_rfl, zero_le_one⟩)
  have hD (t : ℝ) : HasDerivAt
      (fun s => Real.exp (a + s * b) - Real.exp a - s * (Real.exp a * b))
      (b * (Real.exp (a + t * b) - Real.exp a)) t := by
    convert (((((hasDerivAt_id t).mul_const b).const_add a).exp).sub_const (Real.exp a)).sub
      ((hasDerivAt_id t).mul_const (Real.exp a * b)) using 1
    · rfl
    · simp only [id_eq, one_mul]
      ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (C := E * b ^ 2) (fun t _ => (hD t).hasDerivWithinAt) ?_
  · simpa only [one_mul, zero_mul, add_zero, sub_self, sub_zero, Real.norm_eq_abs] using h
  intro t ht
  rw [Real.norm_eq_abs, abs_mul]
  have hsub := exp_segment_lipschitz hE ⟨ht.1, ht.2.le⟩
  calc
    _ ≤ |b| * ((E * |b|) * t) := mul_le_mul_of_nonneg_left hsub (abs_nonneg b)
    _ = (E * b ^ 2) * t := by rw [← sq_abs b]; ring
    _ ≤ E * b ^ 2 := mul_le_of_le_one_right (mul_nonneg hE0 (sq_nonneg _)) ht.2.le

def naturalBand (n : ℕ) (κ H : ℝ) : Set (NaturalState n) :=
  {a | ‖a‖ ≤ H ∧ 2 * κ ≤ a.2.2}

theorem naturalBand_segment {n : ℕ} {κ H : ℝ} {a b : NaturalState n}
    (ha : a ∈ naturalBand n κ H) (hb : b ∈ naturalBand n κ H) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    a + t • (b - a) ∈ naturalBand n κ H := by
  have he : a + t • (b - a) = (1 - t) • a + t • b := by module
  rw [he]
  constructor
  · calc
      _ ≤ ‖(1 - t) • a‖ + ‖t • b‖ := norm_add_le _ _
      _ = (1 - t) * ‖a‖ + t * ‖b‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
      _ ≤ (1 - t) * H + t * H := add_le_add
        (mul_le_mul_of_nonneg_left ha.1 (by linarith [ht.2])) (mul_le_mul_of_nonneg_left hb.1 ht.1)
      _ = H := by ring
  · change 2 * κ ≤ (1 - t) * a.2.2 + t * b.2.2
    have h1 := mul_le_mul_of_nonneg_left ha.2 (show 0 ≤ 1 - t by linarith [ht.2])
    have h2 := mul_le_mul_of_nonneg_left hb.2 ht.1
    nlinarith

theorem naturalPhase_segment {n : ℕ} (a b : NaturalState n) (ξ : Velocity n) (t : ℝ) :
    naturalPhase (a + t • (b - a)) ξ = naturalPhase a ξ + t * naturalPhase (b - a) ξ := by
  change naturalPhaseL ξ (a + t • (b - a)) = naturalPhaseL ξ a + t * naturalPhaseL ξ (b - a)
  rw [map_add, map_smul, smul_eq_mul]

theorem naturalPhase_sub {n : ℕ} (a b : NaturalState n) (ξ : Velocity n) :
    naturalPhase (a - b) ξ = naturalPhase a ξ - naturalPhase b ξ :=
  (naturalPhaseL ξ).map_sub a b

theorem natural_segment_exp_bound {n : ℕ} {κ H : ℝ} (hκ : 0 < κ) {a b : NaturalState n}
    (ha : a ∈ naturalBand n κ H) (hb : b ∈ naturalBand n κ H) (ξ : Velocity n) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      Real.exp ((naturalPhase a ξ + κ * squaredSpeed ξ) + t * naturalPhase (b - a) ξ) ≤
        naturalGaussianConstant n κ H * Real.exp (-(κ / 2) * squaredSpeed ξ) := by
  intro t ht
  have htband := naturalBand_segment ha hb ht
  have h := naturalMaxwellian_gaussian_bound hκ htband.1 htband.2 ξ
  unfold naturalMaxwellian at h
  rw [← Real.exp_add, naturalPhase_segment] at h
  convert h using 1
  congr 1
  ring

def weightedNaturalDifferential {n : ℕ} (κ : ℝ) (q : ℕ) (a : NaturalState n)
    (h : Fin q → NaturalState n) (ξ : Velocity n) : ℝ :=
  naturalDifferential q a h ξ * Real.exp (κ * squaredSpeed ξ)

theorem weightedNaturalDifferential_lipschitz {n : ℕ} {κ H : ℝ} (hκ : 0 < κ)
    {a b : NaturalState n} (ha : a ∈ naturalBand n κ H) (hb : b ∈ naturalBand n κ H)
    (q : ℕ) (h : Fin q → NaturalState n) (ξ : Velocity n) :
    |weightedNaturalDifferential κ q b h ξ - weightedNaturalDifferential κ q a h ξ| ≤
      naturalDerivativeBound n κ H (q + 1) * ‖b - a‖ * ∏ j, ‖h j‖ := by
  let A := naturalPhase a ξ + κ * squaredSpeed ξ
  let B := naturalPhase (b - a) ξ
  let E := naturalGaussianConstant n κ H * Real.exp (-(κ / 2) * squaredSpeed ξ)
  have hexp : |Real.exp (A + B) - Real.exp A| ≤ E * |B| := by
    simpa only [one_mul, mul_one] using exp_segment_lipschitz
      (natural_segment_exp_bound hκ ha hb ξ) (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
  have hphase : A + B = naturalPhase b ξ + κ * squaredSpeed ξ := by
    dsimp [A, B]
    rw [naturalPhase_sub]
    ring
  have he : weightedNaturalDifferential κ q b h ξ - weightedNaturalDifferential κ q a h ξ =
      (Real.exp (A + B) - Real.exp A) * ∏ j, naturalPhase (h j) ξ := by
    rw [hphase]
    simp only [weightedNaturalDifferential, naturalDifferential, naturalMaxwellian, A, Real.exp_add]
    ring
  rw [he, abs_mul, Finset.abs_prod]
  calc
    _ ≤ (E * |B|) * ∏ j, |naturalPhase (h j) ξ| :=
      mul_le_mul_of_nonneg_right hexp (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
    _ ≤ _ := by
      have hbound := naturalPhase_product_gaussian_bound (H := H) hκ (q + 1) (Fin.cons (b - a) h) ξ
      simpa only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, E, B, mul_assoc] using hbound

theorem weightedNaturalDifferential_taylor {n : ℕ} {κ H : ℝ} (hκ : 0 < κ)
    {a b : NaturalState n} (ha : a ∈ naturalBand n κ H) (hb : b ∈ naturalBand n κ H)
    (q : ℕ) (h : Fin q → NaturalState n) (ξ : Velocity n) :
    |weightedNaturalDifferential κ q b h ξ - weightedNaturalDifferential κ q a h ξ -
      weightedNaturalDifferential κ (q + 1) a (Fin.cons (b - a) h) ξ| ≤
      naturalDerivativeBound n κ H (q + 2) * ‖b - a‖ ^ 2 * ∏ j, ‖h j‖ := by
  let A := naturalPhase a ξ + κ * squaredSpeed ξ
  let B := naturalPhase (b - a) ξ
  let E := naturalGaussianConstant n κ H * Real.exp (-(κ / 2) * squaredSpeed ξ)
  have hexp : |Real.exp (A + B) - Real.exp A - Real.exp A * B| ≤ E * B ^ 2 :=
    exp_segment_taylor (natural_segment_exp_bound hκ ha hb ξ)
  have hphase : A + B = naturalPhase b ξ + κ * squaredSpeed ξ := by
    dsimp [A, B]
    rw [naturalPhase_sub]
    ring
  have he : weightedNaturalDifferential κ q b h ξ - weightedNaturalDifferential κ q a h ξ -
      weightedNaturalDifferential κ (q + 1) a (Fin.cons (b - a) h) ξ =
      (Real.exp (A + B) - Real.exp A - Real.exp A * B) * ∏ j, naturalPhase (h j) ξ := by
    rw [hphase]
    simp only [weightedNaturalDifferential, naturalDifferential, naturalMaxwellian, A, B, Real.exp_add,
      Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring
  rw [he, abs_mul, Finset.abs_prod]
  calc
    _ ≤ (E * B ^ 2) * ∏ j, |naturalPhase (h j) ξ| :=
      mul_le_mul_of_nonneg_right hexp (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
    _ ≤ _ := by
      have hbound := naturalPhase_product_gaussian_bound (H := H) hκ (q + 2)
        (Fin.cons (b - a) (Fin.cons (b - a) h)) ξ
      simpa only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, E, B, ← mul_assoc,
        ← sq, sq_abs] using hbound

end BGK

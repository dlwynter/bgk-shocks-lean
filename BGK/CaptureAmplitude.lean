module

public import BGK.CaptureRelativeBurgers
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Amplitude capture of every original weak BGK shock -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology BoundedContinuousFunction

theorem norm_le_two_amplitude_of_burgers_error (α α' : ScalarPath) {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c)
    (hl : Tendsto α atBot (𝓝 a)) (hr : Tendsto α atTop (𝓝 (-a)))
    (hd : ∀ x, HasDerivAt α (α' x) x)
    (he : ‖α' + c • (BoundedContinuousFunction.const ℝ (a ^ 2) - α * α)‖ ≤
      (c / 4) * (a ^ 2 + ‖α‖ ^ 2)) : ‖α‖ ≤ 2 * a := by
  by_contra hle
  have hn : 2 * a < ‖α‖ := lt_of_not_ge hle
  have hex : ∃ x, 2 * a < ‖α x‖ := by
    by_contra! hh
    exact hle ((BoundedContinuousFunction.norm_le (by positivity)).mpr hh)
  obtain ⟨x₀, hx₀⟩ := hex
  have hx : a ^ 2 < α x₀ ^ 2 := by
    have hh : a < |α x₀| := by change 2 * a < |α x₀| at hx₀; linarith
    simpa only [sq_abs] using (sq_lt_sq₀ ha.le (abs_nonneg _)).mpr hh
  have hgr : Tendsto (fun x => α x ^ 2) atTop (𝓝 (a ^ 2)) := by
    simpa only [neg_sq] using hr.pow 2
  obtain ⟨t, ht⟩ := maximum_attained_above_two_limits (α.continuous.pow 2) (hl.pow 2) hgr hx hx
  have hnorm : ‖α‖ = |α t| := by
    apply le_antisymm
    · apply (BoundedContinuousFunction.norm_le (abs_nonneg _)).mpr
      intro x
      exact sq_le_sq.mp (ht x)
    · exact α.norm_coe_le_norm t
  have hsq : ‖α‖ ^ 2 = α t ^ 2 := by rw [hnorm, sq_abs]
  have hat : α t ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at hnorm
    linarith
  have hmax : IsLocalMax (fun x => α x ^ 2) t := Eventually.of_forall ht
  have hcrit := hmax.hasDerivAt_eq_zero ((hd t).pow 2)
  have hdt : α' t = 0 := by
    have hh : (2 * α t) * α' t = 0 := by norm_num at hcrit ⊢; exact hcrit
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) hat)
  have hp := ((α' + c • (BoundedContinuousFunction.const ℝ (a ^ 2) - α * α)).norm_coe_le_norm t).trans he
  change |α' t + c * (a ^ 2 - α t * α t)| ≤ (c / 4) * (a ^ 2 + ‖α‖ ^ 2) at hp
  rw [hdt, zero_add] at hp
  have hineq : c * (‖α‖ ^ 2 - a ^ 2) ≤ c * ((a ^ 2 + ‖α‖ ^ 2) / 4) := by
    have habs := neg_le_abs (c * (a ^ 2 - α t * α t))
    nlinarith [hsq]
  have hcancel := le_of_mul_le_mul_left hineq hc
  have hlarge : (2 * a) ^ 2 < ‖α‖ ^ 2 := (sq_lt_sq₀ (by positivity) (norm_nonneg α)).mpr hn
  nlinarith [sq_nonneg a]

namespace CompactMaxwellianPath
variable {n : ℕ} {p : CompactMaxwellianPath n} {Ma : ℝ}

theorem IsShockMomentPath.captureCenter_limits (hp : p.IsShockMomentPath Ma) (hMa : 1 < Ma) :
    let α := (p.captureFluxPath - sonicFluxPath n (upstreamSpeed n Ma)).1
    Tendsto α atBot (𝓝 (amplitude (gasDimension n) (upstreamSpeed n Ma))) ∧
      Tendsto α atTop (𝓝 (-amplitude (gasDimension n) (upstreamSpeed n Ma))) := by
  obtain ⟨hl, hr⟩ := hp.captureFluxPath_limits hMa
  constructor
  · convert hl.fst_nhds.sub_const (sonicVolume (gasDimension n) (upstreamSpeed n Ma)) using 1
    · rfl
    · congr 1
      unfold amplitude sonicVolume
      ring
  · convert hr.fst_nhds.sub_const (sonicVolume (gasDimension n) (upstreamSpeed n Ma)) using 1
    · rfl
    · congr 1
      unfold amplitude sonicVolume
      ring

end CompactMaxwellianPath

/-- Every original admissible weak-shock path lies in the O(a) center
amplitude range. Neither monotonicity nor an amplitude bound is assumed. -/
theorem exists_uniform_weak_amplitude_bound (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Ma : ℝ, 1 < Ma → Ma < 1 + δ →
      ∀ p : CompactMaxwellianPath n, p.IsShockMomentPath Ma →
        ‖(p.captureFluxPath - sonicFluxPath n (upstreamSpeed n Ma)).1‖ ≤
          2 * amplitude (gasDimension n) (upstreamSpeed n Ma) := by
  let m₀ : SonicParameter := ⟨upstreamSpeed n 1, (upstreamSpeed_sonic n).1⟩
  let c := fun s : SonicParameter => weakBurgersSpeed (gasDimension n) s.val
  have hc : 0 < c m₀ := weakBurgersSpeed_pos (gasDimension_ge_one n) m₀.property
  have hcont : Continuous c := (continuous_weakBurgersSpeed (gasDimension_ge_one n)).comp continuous_subtype_val
  obtain ⟨δR, hδR, hR⟩ := exists_uniform_weak_relative_burgers_error n (by positivity : 0 < c m₀ / 8)
  have hev : ∀ᶠ s : SonicParameter in 𝓝 m₀, c m₀ / 2 < c s :=
    hcont.continuousAt.eventually (lt_mem_nhds (by linarith : c m₀ / 2 < c m₀))
  obtain ⟨δc, hδc, hI⟩ := sonic_eventually_closed_interval m₀ _ hev
  refine ⟨min δR (δc / m₀.val), lt_min hδR (div_pos hδc m₀.property), fun Ma hMa hMδ p hp => ?_⟩
  obtain ⟨W', hd, _, hx, he⟩ := hR Ma hMa (hMδ.trans_le (add_le_add le_rfl (min_le_left _ _))) p hp
  have hmI := upstreamSpeed_mem_sonic_interval hMa.le
    (hMδ.le.trans (add_le_add le_rfl (min_le_right _ _)))
  have hcm := (hI (upstreamSpeed n Ma) hmI).2
  obtain ⟨hleft, hright⟩ := hp.captureCenter_limits hMa
  have hm := upstream_supersonic n hMa
  apply norm_le_two_amplitude_of_burgers_error _ W'.1
    (amplitude_pos (gasDimension_ge_one n) hm.1 hm.2)
    (weakBurgersSpeed_pos (gasDimension_ge_one n) hm.1) hleft hright (fun x => (hx x).fst)
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change c m₀ / 8 ≤ c ⟨upstreamSpeed n Ma, hm.1⟩ / 4
  linarith

end BGK

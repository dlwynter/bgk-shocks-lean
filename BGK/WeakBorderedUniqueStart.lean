module

public import BGK.WeakBorderedRegularity
public import BGK.WeakShockUniqueness

/-! # The complete weak bordered fibre is a single regular zero -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology BoundedContinuousFunction ZeroAtInfty

theorem CompactMaxwellianPath.IsShockMomentPath.capture_phase_of_volume
    {n : ℕ} {Ma : ℝ} {p : CompactMaxwellianPath n} (hp : p.IsShockMomentPath Ma)
    (hMa : 1 < Ma) (hphase : 1 / p.rho 0 = sonicVolume (gasDimension n) (upstreamSpeed n Ma)) :
    (p.captureFluxPath - sonicFluxPath n (upstreamSpeed n Ma)).1 0 = 0 := by
  obtain ⟨r, hr, hf⟩ := hp.density_floor hMa
  have he := congrArg Prod.fst (p.captureFluxPath_apply hr hf 0)
  change p.captureFluxPath.1 0 = 1 / p.rho 0 at he
  change p.captureFluxPath.1 0 - sonicVolume (gasDimension n) (upstreamSpeed n Ma) = 0
  rw [he, hphase, sub_self]

theorem exists_uniform_weak_bordered_uniqueness (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Ma : ℝ, 1 < Ma → Ma < 1 + δ →
      ∀ u v : ConservativeDeviation,
        (Ma, u) ∈ ConservativeContinuationDomain n → (Ma, v) ∈ ConservativeContinuationDomain n →
        borderedBGKMap n (Ma, u) = 0 → borderedBGKMap n (Ma, v) = 0 → u = v := by
  obtain ⟨δ, hδ, huniq⟩ := exists_uniform_weak_phase_uniqueness n
  refine ⟨δ, hδ, fun Ma hMa hMδ u v hu hv hzu hzv => ?_⟩
  obtain ⟨hp, hpp⟩ := (borderedBGKMap_zero_iff hu).mp hzu
  obtain ⟨hq, hqp⟩ := (borderedBGKMap_zero_iff hv).mp hzv
  have hcap := huniq Ma hMa hMδ _ _ hp hq
    (hp.capture_phase_of_volume hMa hpp) (hq.capture_phase_of_volume hMa hqp)
  apply ZeroAtInftyContinuousMap.ext
  intro x
  have he := congrArg conservativePhysicalState (hp.physicalState_eq_of_capture_eq hq hMa hcap x)
  rw [continuationSourcePath_conservativeState hu x, continuationSourcePath_conservativeState hv x] at he
  change conservativeReference n Ma x + u x = conservativeReference n Ma x + v x at he
  exact add_left_cancel he

/-- The initial fibre is exhaustive: every physical bordered zero is the
same regular weak starting shock. This supplies the single initial zero
needed by the compact continuation argument. -/
theorem exists_uniform_weak_bordered_unique_regular (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Ma : ℝ, 1 < Ma → Ma < 1 + δ →
      ∃ w : ConservativeDeviation,
        (Ma, w) ∈ ConservativeContinuationDomain n ∧
        borderedBGKMap n (Ma, w) = 0 ∧
        (∃ e : ConservativeDeviation ≃L[ℝ] (ConservativeDeviation × ℝ),
          borderedBGKDerivative n (Ma, w) = e.toContinuousLinearMap) ∧
        ∀ v : ConservativeDeviation, (Ma, v) ∈ ConservativeContinuationDomain n →
          borderedBGKMap n (Ma, v) = 0 → v = w := by
  obtain ⟨δR, hδR, hR⟩ := exists_uniform_weak_bordered_isomorphism n
  obtain ⟨δU, hδU, hU⟩ := exists_uniform_weak_bordered_uniqueness n
  refine ⟨min δR δU, lt_min hδR hδU, fun Ma hMa hMδ => ?_⟩
  obtain ⟨w, hw, hz, he⟩ := hR Ma hMa (hMδ.trans_le (add_le_add le_rfl (min_le_left _ _)))
  refine ⟨w, hw, hz, he, fun v hv hzv => ?_⟩
  exact hU Ma hMa (hMδ.trans_le (add_le_add le_rfl (min_le_right _ _))) v w hv hw hzv hz

end BGK

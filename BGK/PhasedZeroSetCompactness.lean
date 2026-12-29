module

public import BGK.ConservativeUniformConvergence

/-! # Compactness of the complete phased admissible BGK zero set -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology ZeroAtInfty

def profileConservativeState {n : ℕ} (f : ℝ → Velocity n → ℝ) (x : ℝ) : ConservativeState :=
  conservativePhysicalState (density (f x), (meanVelocity (f x), temperature (f x)))

/-- These are the actual three conservative kinetic integrals, including
total energy in all velocity dimensions. -/
theorem AdmissibleProfile.profileConservativeState_eq_moments {n : ℕ} {Ma : ℝ}
    {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (x : ℝ) :
    profileConservativeState f x =
      (kineticMoment .mass (f x), (kineticMoment (.momentum 0) (f x), kineticMoment .energy (f x))) := by
  have hρ := hf.positive_density x
  have hd : 0 < gasDimension n := lt_of_lt_of_le zero_lt_one (gasDimension_ge_one n)
  have hE := (eq_div_iff (mul_pos hd hρ).ne').mp
    (temperature_eq_conservative_moments (hf.finite_mass x) hρ)
  unfold profileConservativeState conservativePhysicalState
  refine Prod.ext (kineticMoment_mass (f x)).symm (Prod.ext ?_ ?_)
  · change density (f x) * meanVelocity (f x) 0 = kineticMoment (.momentum 0) (f x)
    unfold meanVelocity kineticMoment momentWeight
    exact mul_div_cancel₀ _ hρ.ne'
  · dsimp only
    nlinarith [hE]

/-- The complete phased set, defined using the original admissible kinetic
class. The second component is the conservative path minus the manuscript's
tanh reference, in the global uniform-norm C₀ space. -/
def completePhasedBGKZeroSet (n : ℕ) (Ma₀ Ma₁ : ℝ) : Set (ℝ × ConservativeDeviation) :=
  {z | z.1 ∈ Icc Ma₀ Ma₁ ∧ ∃ f : ℝ → Velocity n → ℝ,
    AdmissibleProfile n z.1 f ∧
    profileSpecificVolume f 0 = sonicVolume (gasDimension n) (upstreamSpeed n z.1) ∧
    ∀ x, z.2 x = profileConservativeState f x - conservativeReference n z.1 x}

theorem profileConservativeState_eq_of_ae {n : ℕ} {f : ℝ → Velocity n → ℝ}
    {p : CompactMaxwellianPath n} {Ma : ℝ} (hp : p.IsShockMomentPath Ma)
    (he : ∀ x, f x =ᵐ[velocityMeasure n] p.reconstruct x) (x : ℝ) :
    profileConservativeState f x = conservativePhysicalState (p.physicalState x) := by
  simp only [profileConservativeState, CompactMaxwellianPath.physicalState,
    density_congr_ae (he x), meanVelocity_congr_ae (he x), temperature_congr_ae (he x),
    hp.momentsMatch.density_eq, hp.momentsMatch.mean_eq, hp.momentsMatch.temperature_eq]

/-- Every phased admissible profile has its deviation in this C₀ set; the
definition imposes no extra decay or uniform-tail condition on profiles. -/
theorem AdmissibleProfile.exists_completePhasedBGKZeroSet {n : ℕ} {Ma₀ Ma₁ Ma : ℝ}
    {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f)
    (hMa₀ : 1 < Ma₀) (hI : Ma ∈ Icc Ma₀ Ma₁)
    (hphase : profileSpecificVolume f 0 = sonicVolume (gasDimension n) (upstreamSpeed n Ma)) :
    ∃ w : ConservativeDeviation, (Ma, w) ∈ completePhasedBGKZeroSet n Ma₀ Ma₁ ∧
      ∀ x, w x = profileConservativeState f x - conservativeReference n Ma x := by
  obtain ⟨p, hp, hae⟩ := hf.exists_shockMomentPath (hMa₀.trans_le hI.1)
  have he (x : ℝ) : hp.conservativeDeviation x =
      profileConservativeState f x - conservativeReference n Ma x := by
    rw [profileConservativeState_eq_of_ae hp hae]
    rfl
  exact ⟨hp.conservativeDeviation, ⟨hI, f, hf, hphase, he⟩, he⟩

/-- This is also exactly the phased zero set of the actual moment operator,
including every transverse moment equation and both original endpoints. -/
theorem mem_completePhasedBGKZeroSet_iff_moment {n : ℕ} {Ma₀ Ma₁ : ℝ}
    (hMa₀ : 1 < Ma₀) (z : ℝ × ConservativeDeviation) :
    z ∈ completePhasedBGKZeroSet n Ma₀ Ma₁ ↔
      z.1 ∈ Icc Ma₀ Ma₁ ∧ ∃ p : CompactMaxwellianPath n, ∃ hp : p.IsShockMomentPath z.1,
        1 / p.rho 0 = sonicVolume (gasDimension n) (upstreamSpeed n z.1) ∧
        z.2 = hp.conservativeDeviation := by
  constructor
  · rintro ⟨hI, f, hf, hphase, he⟩
    obtain ⟨p, hp, hae⟩ := hf.exists_shockMomentPath (hMa₀.trans_le hI.1)
    refine ⟨hI, p, hp, ?_, ?_⟩
    · simpa only [profileSpecificVolume, density_congr_ae (hae 0), hp.momentsMatch.density_eq] using hphase
    · apply ZeroAtInftyContinuousMap.ext
      intro x
      change z.2 x = conservativePhysicalState (p.physicalState x) - conservativeReference n z.1 x
      simpa only [profileConservativeState_eq_of_ae hp hae x] using he x
  · rintro ⟨hI, p, hp, hphase, he⟩
    refine ⟨hI, p.reconstruct, hp.admissible (hMa₀.trans_le hI.1), ?_, ?_⟩
    · simpa only [profileSpecificVolume, hp.momentsMatch.density_eq] using hphase
    · intro x
      rw [he, profileConservativeState_eq_of_ae hp (fun _ => Filter.EventuallyEq.rfl)]
      rfl

/-- No individual branch or perturbative neighbourhood is selected. The
common physical bounds, complete-limit classification and uniform tail
exclusion have all been proved for the original admissible class. -/
theorem isCompact_completePhasedBGKZeroSet (n : ℕ) {Ma₀ Ma₁ : ℝ}
    (hMa₀ : 1 < Ma₀) (horder : Ma₀ ≤ Ma₁) :
    IsCompact (completePhasedBGKZeroSet n Ma₀ Ma₁) := by
  apply isCompact_iff_isSeqCompact.mpr
  intro z hz
  have hMI (k : ℕ) : (z k).1 ∈ Icc Ma₀ Ma₁ := (hz k).1
  choose f hf hphase he using fun k => (hz k).2
  obtain ⟨H, θ, A, _, _, _, hc⟩ := exists_uniform_finiteMach_canonical_paths n hMa₀ horder
  choose q hq hρ hu hl ht hfloor hae using fun k => hc (z k).1 (hMI k) (f k) (hf k)
  have hqp (k : ℕ) : 1 / (q k).rho 0 =
      sonicVolume (gasDimension n) (upstreamSpeed n (z k).1) := by
    simpa only [profileSpecificVolume, density_congr_ae (hae k 0), (hq k).momentsMatch.density_eq] using hphase k
  have hdev (k : ℕ) : (z k).2 = (hq k).conservativeDeviation := by
    apply ZeroAtInftyContinuousMap.ext
    intro x
    change (z k).2 x = conservativePhysicalState ((q k).physicalState x) - conservativeReference n (z k).1 x
    simpa only [profileConservativeState_eq_of_ae (hq k) (hae k) x] using he k x
  obtain ⟨m, hmI, p, φ, hφ, hM, hpρ, hpu, hpl, hpt, hpf, hp, hpp, hr, hv, hT⟩ :=
    CompactMaxwellianPath.exists_phased_physical_subsequence q (fun k => (z k).1) hMa₀ hMI hq hqp
      (by norm_num : (0 : ℝ) < 1 / 2) hfloor (fun k => (hρ k).trans (hρ 0).symm)
      (fun k => (hu k).trans (hu 0).symm) (fun k => (hl k).trans (hl 0).symm)
      (fun k => (ht k).trans (ht 0).symm)
  have hqρ (k : ℕ) : (q (φ k)).densityCeiling = p.densityCeiling :=
    ((hρ _).trans (hρ 0).symm).trans hpρ.symm
  have hqu (k : ℕ) : (q (φ k)).speedSquaredCeiling = p.speedSquaredCeiling :=
    ((hu _).trans (hu 0).symm).trans hpu.symm
  have hql (k : ℕ) : (q (φ k)).temperatureFloor = p.temperatureFloor :=
    ((hl _).trans (hl 0).symm).trans hpl.symm
  have hqt (k : ℕ) : (q (φ k)).temperatureCeiling = p.temperatureCeiling :=
    ((ht _).trans (ht 0).symm).trans hpt.symm
  have hglobal := p.tendstoUniformly_physicalState (fun k => q (φ k)) (fun k => (z (φ k)).1)
    hp (hMa₀.trans_le hmI.1) (fun k => hq _) (fun k => hMa₀.trans_le (hMI _).1) hM
    (by norm_num : (0 : ℝ) < 1 / 2) hpf (fun k => hfloor _) hqρ hqu hql hqt hr hv hT
  have hC := hp.conservativeDeviation_tendsto (fun k => q (φ k)) (fun k => (z (φ k)).1)
    (fun k => hq _) (hMa₀.trans_le hmI.1) hM hqρ hqu hqt hglobal
  refine ⟨(m, hp.conservativeDeviation), ?_, φ, hφ, ?_⟩
  · exact (mem_completePhasedBGKZeroSet_iff_moment hMa₀ _).mpr ⟨hmI, p, hp, hpp, rfl⟩
  · have hh : Tendsto (fun k => (z (φ k)).2) atTop (𝓝 hp.conservativeDeviation) := by
      simpa only [hdev] using hC
    exact hM.prodMk_nhds hh

end BGK

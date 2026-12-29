module

public import BGK.CompleteEntropyClassification

/-! # Actual phased shock limits on a finite Mach interval -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

theorem continuousAt_sonicVolume_parameter {n : ℕ} {Ma : ℝ} (hMa : 1 < Ma) :
    ContinuousAt (fun q => sonicVolume (gasDimension n) (upstreamSpeed n q)) Ma := by
  have hm := (upstream_supersonic n hMa).1
  have hd := gasDimension_ge_one n
  have hn : (gasDimension n + 1) * upstreamSpeed n Ma ^ 2 ≠ 0 := by positivity
  unfold sonicVolume downstreamVolume upstreamSpeed
  fun_prop (disch := exact hn)

namespace CompactMaxwellianPath
variable {n : ℕ}

theorem exists_phased_physical_subsequence (q : ℕ → CompactMaxwellianPath n)
    (Ma : ℕ → ℝ) {Ma₀ Ma₁ : ℝ} (hMa₀ : 1 < Ma₀)
    (hMI : ∀ k, Ma k ∈ Icc Ma₀ Ma₁) (hq : ∀ k, (q k).IsShockMomentPath (Ma k))
    (hphase : ∀ k, 1 / (q k).rho 0 = sonicVolume (gasDimension n) (upstreamSpeed n (Ma k)))
    {r : ℝ} (hr : 0 < r) (hf : ∀ k x, r ≤ (q k).rho x)
    (hρ : ∀ k, (q k).densityCeiling = (q 0).densityCeiling)
    (hu : ∀ k, (q k).speedSquaredCeiling = (q 0).speedSquaredCeiling)
    (hl : ∀ k, (q k).temperatureFloor = (q 0).temperatureFloor)
    (ht : ∀ k, (q k).temperatureCeiling = (q 0).temperatureCeiling) :
    ∃ m ∈ Icc Ma₀ Ma₁, ∃ p : CompactMaxwellianPath n, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => Ma (φ k)) atTop (𝓝 m) ∧
      p.densityCeiling = (q 0).densityCeiling ∧ p.speedSquaredCeiling = (q 0).speedSquaredCeiling ∧
      p.temperatureFloor = (q 0).temperatureFloor ∧ p.temperatureCeiling = (q 0).temperatureCeiling ∧
      (∀ x, r ≤ p.rho x) ∧ p.IsShockMomentPath m ∧
      1 / p.rho 0 = sonicVolume (gasDimension n) (upstreamSpeed n m) ∧
      (∀ x, Tendsto (fun k => (q (φ k)).rho x) atTop (𝓝 (p.rho x))) ∧
      (∀ x, Tendsto (fun k => (q (φ k)).mean x) atTop (𝓝 (p.mean x))) ∧
      (∀ x, Tendsto (fun k => (q (φ k)).temp x) atTop (𝓝 (p.temp x))) := by
  obtain ⟨m, hmI, ψ, hψ, hm⟩ := isCompact_Icc.tendsto_subseq hMI
  have hmpos : 1 < m := hMa₀.trans_le hmI.1
  obtain ⟨p, φ, hφ, hpρ, hpu, hpl, hpt, hpf, hpc, hρlim, hulim, hTlim⟩ :=
    exists_complete_physical_subsequence (fun k => q (ψ k)) (fun k => Ma (ψ k))
      (fun k => (hq (ψ k)).isComplete) hm hr (fun k => hf (ψ k))
      (fun k => (hρ _).trans (hρ _).symm) (fun k => (hu _).trans (hu _).symm)
      (fun k => (hl _).trans (hl _).symm) (fun k => (ht _).trans (ht _).symm)
  have hM := hm.comp hφ.tendsto_atTop
  have hpρ' := hpρ.trans (hρ (ψ 0))
  have hpu' := hpu.trans (hu (ψ 0))
  have hpl' := hpl.trans (hl (ψ 0))
  have hpt' := hpt.trans (ht (ψ 0))
  have hb := p.shockEntropyBounds_of_state_tendsto (fun k => q (ψ (φ k)))
    (fun k => Ma (ψ (φ k))) (fun k => (hq _).shockEntropyBounds (hMa₀.trans_le (hMI _).1))
    hmpos hM hr hpf (fun k => hf _) (fun k => (hρ _).trans hpρ'.symm)
    (fun k => (hu _).trans hpu'.symm) (fun k => (hl _).trans hpl'.symm)
    (fun k => (ht _).trans hpt'.symm) hρlim hulim hTlim
  have hpPhase : 1 / p.rho 0 = sonicVolume (gasDimension n) (upstreamSpeed n m) := by
    have hx := (tendsto_const_nhds (x := (1 : ℝ))).div (hρlim 0) (p.positive_rho 0).ne'
    change Tendsto (fun k => 1 / (q (ψ (φ k))).rho 0) atTop (𝓝 (1 / p.rho 0)) at hx
    have he : (fun k => 1 / (q (ψ (φ k))).rho 0) =
        fun k => sonicVolume (gasDimension n) (upstreamSpeed n (Ma (ψ (φ k)))) :=
      funext fun k => hphase _
    rw [he] at hx
    exact tendsto_nhds_unique hx ((continuousAt_sonicVolume_parameter hmpos).tendsto.comp hM)
  exact ⟨m, hmI, p, ψ ∘ φ, hψ.comp hφ, hM, hpρ', hpu', hpl', hpt', hpf,
    hpc.isShock_of_phase hmpos hb hr hpf hpPhase, hpPhase, hρlim, hulim, hTlim⟩

end CompactMaxwellianPath

/-- Concrete compactness for all original admissible phased profiles.
The common physical bounds, actual limit equation and endpoints of the
complete limit are proved, rather than assumed. -/
theorem exists_finiteMach_phased_subsequence (n : ℕ) {Ma₀ Ma₁ : ℝ}
    (hMa₀ : 1 < Ma₀) (horder : Ma₀ ≤ Ma₁) (Ma : ℕ → ℝ)
    (hMI : ∀ k, Ma k ∈ Icc Ma₀ Ma₁) (f : ℕ → ℝ → Velocity n → ℝ)
    (hf : ∀ k, AdmissibleProfile n (Ma k) (f k))
    (hphase : ∀ k, profileSpecificVolume (f k) 0 =
      sonicVolume (gasDimension n) (upstreamSpeed n (Ma k))) :
    ∃ m ∈ Icc Ma₀ Ma₁, ∃ p : CompactMaxwellianPath n, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (fun k => Ma (φ k)) atTop (𝓝 m) ∧ p.IsShockMomentPath m ∧
      1 / p.rho 0 = sonicVolume (gasDimension n) (upstreamSpeed n m) ∧
      ∀ x, Tendsto (fun k => (density (f (φ k) x),
        (meanVelocity (f (φ k) x), temperature (f (φ k) x)))) atTop (𝓝 (p.physicalState x)) := by
  obtain ⟨H, θ, A, _, _, _, hc⟩ := exists_uniform_finiteMach_canonical_paths n hMa₀ horder
  choose q hq hρ hu hl ht hfloor he using fun k => hc (Ma k) (hMI k) (f k) (hf k)
  have hstate (k : ℕ) (x : ℝ) :
      (density (f k x), (meanVelocity (f k x), temperature (f k x))) = (q k).physicalState x := by
    simp only [CompactMaxwellianPath.physicalState, density_congr_ae (he k x),
      meanVelocity_congr_ae (he k x), temperature_congr_ae (he k x),
      (hq k).momentsMatch.density_eq, (hq k).momentsMatch.mean_eq, (hq k).momentsMatch.temperature_eq]
  have hqp (k : ℕ) : 1 / (q k).rho 0 = sonicVolume (gasDimension n) (upstreamSpeed n (Ma k)) := by
    have hρx := congrArg Prod.fst (hstate k 0)
    change density (f k 0) = (q k).rho 0 at hρx
    simpa only [profileSpecificVolume, hρx] using hphase k
  obtain ⟨m, hm, p, φ, hφ, hM, _, _, _, _, _, hp, hpp, hr, hv, hT⟩ :=
    CompactMaxwellianPath.exists_phased_physical_subsequence q Ma hMa₀ hMI hq hqp
      (by norm_num : (0 : ℝ) < 1 / 2) hfloor (fun k => (hρ k).trans (hρ 0).symm)
      (fun k => (hu k).trans (hu 0).symm) (fun k => (hl k).trans (hl 0).symm)
      (fun k => (ht k).trans (ht 0).symm)
  refine ⟨m, hm, p, φ, hφ, hM, hp, hpp, fun x => ?_⟩
  simp only [hstate]
  exact (hr x).prodMk_nhds ((hv x).prodMk_nhds (hT x))

end BGK

module

public import BGK.MomentProblem
public import Mathlib.Topology.Order.IntermediateValue

/-! # Phase selection for every admissible shock

The existence of a sonic-volume crossing is proved directly from the
prescribed endstates. Translating the canonical moment path gives an
admissible phase-fixed representative. No monotonicity, smallness, or capture
estimate is assumed; uniqueness of the crossing is not asserted.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology

def profileSpecificVolume {n : ℕ} (f : ℝ → Velocity n → ℝ) (x : ℝ) : ℝ :=
  1 / density (f x)

theorem AdmissibleProfile.continuous_specificVolume {n : ℕ} {Ma : ℝ}
    {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) : Continuous (profileSpecificVolume f) :=
  continuous_const.div hf.continuous_density (fun x => (hf.positive_density x).ne')

theorem AdmissibleProfile.specificVolume_limits {n : ℕ} {Ma : ℝ}
    {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma) :
    Tendsto (profileSpecificVolume f) atBot (𝓝 1) ∧
      Tendsto (profileSpecificVolume f) atTop (𝓝 (downstreamVolume (gasDimension n) (upstreamSpeed n Ma))) := by
  have hlim := hf.density_limits hMa
  have hy := downstream_volume_pos (gasDimension_ge_one n) (upstream_supersonic n hMa).1
  constructor
  · change Tendsto (fun x => 1 / density (f x)) _ _
    simpa only [one_div, inv_one] using hlim.1.inv₀ one_ne_zero
  · change Tendsto (fun x => 1 / density (f x)) _ _
    simpa only [one_div, inv_inv] using hlim.2.inv₀ (one_div_ne_zero hy.ne')

/-- Every admissible shock has at least one crossing of the sonic volume.
This establishes phase existence before the quantitative capture argument. -/
theorem AdmissibleProfile.exists_sonic_crossing {n : ℕ} {Ma : ℝ}
    {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma) :
    ∃ x, profileSpecificVolume f x = sonicVolume (gasDimension n) (upstreamSpeed n Ma) := by
  have hlim := hf.specificVolume_limits hMa
  obtain ⟨hm, hshock⟩ := upstream_supersonic n hMa
  have hy := downstream_volume_lt_one (gasDimension_ge_one n) hm hshock
  have hlow : downstreamVolume (gasDimension n) (upstreamSpeed n Ma) <
      sonicVolume (gasDimension n) (upstreamSpeed n Ma) := by unfold sonicVolume; linarith
  have hhigh : sonicVolume (gasDimension n) (upstreamSpeed n Ma) < 1 := by unfold sonicVolume; linarith
  apply intermediate_value_univ₂_eventually₂ (l₁ := atTop) (l₂ := atBot)
    hf.continuous_specificVolume continuous_const
  · exact (hlim.2.eventually (gt_mem_nhds hlow)).mono (fun x hx => hx.le)
  · exact (hlim.1.eventually (lt_mem_nhds hhigh)).mono (fun x hx => hx.le)

namespace CompactMaxwellianPath

variable {n : ℕ} (p : CompactMaxwellianPath n)

def translated (s : ℝ) : CompactMaxwellianPath n where
  rho x := p.rho (x + s)
  mean x := p.mean (x + s)
  temp x := p.temp (x + s)
  continuous_rho := p.continuous_rho.comp (continuous_id.add continuous_const)
  continuous_mean := p.continuous_mean.comp (continuous_id.add continuous_const)
  continuous_temp := p.continuous_temp.comp (continuous_id.add continuous_const)
  positive_rho x := p.positive_rho (x + s)
  densityCeiling := p.densityCeiling
  speedSquaredCeiling := p.speedSquaredCeiling
  temperatureFloor := p.temperatureFloor
  temperatureCeiling := p.temperatureCeiling
  floor_pos := p.floor_pos
  rho_le x := p.rho_le (x + s)
  speed_le x := p.speed_le (x + s)
  floor_le x := p.floor_le (x + s)
  temp_le x := p.temp_le (x + s)

theorem translated_translateEq (s : ℝ) : (p.translated s).TranslateEq p s :=
  fun _ => ⟨rfl, rfl, rfl⟩

theorem translated_reconstruct (s x : ℝ) :
    (p.translated s).reconstruct x = p.reconstruct (x + s) :=
  funext ((p.translated s).reconstruct_eq_of_translateEq (p.translated_translateEq s) x)

theorem translated_momentOperator (s x : ℝ) (J : MomentIndex n → ℝ) (i : MomentIndex n) :
    (p.translated s).momentOperator J x i = p.momentOperator J (x + s) i := by
  unfold momentOperator
  rw [p.translated_reconstruct]
  rfl

theorem ShockEndpoints.translated {p : CompactMaxwellianPath n} {Ma : ℝ}
    (hp : p.ShockEndpoints Ma) (s : ℝ) : (p.translated s).ShockEndpoints Ma := by
  have hm : Tendsto (fun x : ℝ => x + s) atBot atBot := by
    apply tendsto_atBot.mpr
    intro b
    exact eventually_atBot.mpr ⟨b - s, fun x hx => by linarith⟩
  have ht : Tendsto (fun x : ℝ => x + s) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact eventually_atTop.mpr ⟨b - s, fun x hx => by linarith⟩
  exact ⟨hp.rho_minus.comp hm, hp.mean_minus.comp hm, hp.temp_minus.comp hm,
    hp.rho_plus.comp ht, hp.mean_plus.comp ht, hp.temp_plus.comp ht⟩

theorem IsShockMomentPath.translated {p : CompactMaxwellianPath n} {Ma : ℝ}
    (hp : p.IsShockMomentPath Ma) (s : ℝ) : (p.translated s).IsShockMomentPath Ma := by
  refine ⟨hp.1.translated s, fun x i => ?_⟩
  rw [p.translated_momentOperator]
  exact hp.2 (x + s) i

end CompactMaxwellianPath

/-- Every existing admissible shock has an admissible translated
representative whose reciprocal density at zero is exactly sonic. -/
theorem AdmissibleProfile.exists_phase_fixed_representative {n : ℕ} {Ma : ℝ}
    {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma) :
    ∃ g : ℝ → Velocity n → ℝ, AdmissibleProfile n Ma g ∧ ProfilesTranslateEquivalent g f ∧
      profileSpecificVolume g 0 = sonicVolume (gasDimension n) (upstreamSpeed n Ma) := by
  obtain ⟨s, hs⟩ := hf.exists_sonic_crossing hMa
  obtain ⟨p, hp, he⟩ := hf.exists_shockMomentPath hMa
  refine ⟨(p.translated s).reconstruct, (hp.translated s).admissible hMa, ⟨s, ?_⟩, ?_⟩
  · intro x
    rw [p.translated_reconstruct]
    exact (he (x + s)).symm
  · have hd : density ((p.translated s).reconstruct 0) = density (f s) := by
      rw [p.translated_reconstruct, zero_add]
      exact (density_congr_ae (he s)).symm
    simpa only [profileSpecificVolume, hd] using hs

end BGK

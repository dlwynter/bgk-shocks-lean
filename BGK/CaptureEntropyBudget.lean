module

public import BGK.CaptureEntropyIdentity
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The finite entropy-dissipation budget

Entropy flux converges to the prescribed Maxwellian entropy fluxes. The
nonnegative derivative version of the improper fundamental theorem proves
integrability in space and the exact total dissipation, without assuming
spatial decay of a profile.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology

theorem integrable_nonnegative_derivative_of_two_limits {F D : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x, HasDerivAt F (D x) x) (hD : ∀ x, 0 ≤ D x)
    (hm : Tendsto F atBot (𝓝 a)) (hp : Tendsto F atTop (𝓝 b)) : Integrable D := by
  have hi : IntegrableOn D (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hd x) (fun x _ => hD x) hp
  have hr (x : ℝ) : HasDerivAt (fun y => -F (-y)) (D (-x)) x := by
    have hh := ((hd (-x)).comp x (hasDerivAt_neg x)).neg
    change HasDerivAt (fun y => -F (-y)) (-(D (-x) * -1)) x at hh
    simpa only [mul_neg_one, neg_neg] using hh
  have hri : IntegrableOn (fun x => D (-x)) (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hr x) (fun x _ => hD (-x))
      (hm.comp tendsto_neg_atTop_atBot).neg
  have hlo : IntegrableOn D (Iio (0 : ℝ)) := by
    apply ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mp
    change IntegrableOn (fun x => D (-x)) ((fun x : ℝ => -x) ⁻¹' Iio 0)
    have hs : ((fun x : ℝ => -x) ⁻¹' Iio 0) = Ioi 0 := by ext x; simp
    rw [hs]
    exact hri
  have hl : IntegrableOn D (Iic (0 : ℝ)) := (integrableOn_Iic_iff_integrableOn_Iio (b := 0)).mpr hlo
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨hl, hi⟩

namespace CompactMaxwellianPath

variable {n : ℕ} {p : CompactMaxwellianPath n}

namespace EntropyControl

variable (c : p.EntropyControl)
include c

theorem entropyFlux_bound (x : ℝ) (ξ : Velocity n) :
    |ξ 0 * p.reconstruct x ξ * Real.log (p.reconstruct x ξ)| ≤
      c.constant * ((1 + squaredSpeed ξ) ^ 2 * p.envelope ξ) := by
  simp only [abs_mul]
  calc
    _ ≤ ((1 + squaredSpeed ξ) * p.envelope ξ) *
        (c.constant * (1 + squaredSpeed ξ)) :=
      mul_le_mul (mul_le_mul (abs_coordinate_le_one_add_squaredSpeed ξ 0)
        (p.abs_reconstruct_le_envelope x ξ) (abs_nonneg _) (by positivity [squaredSpeed_nonneg ξ]))
        (c.reconstruct_log_bound x ξ) (abs_nonneg _) (by positivity [p.envelope_pos ξ, squaredSpeed_nonneg ξ])
    _ = _ := by ring

theorem entropyFlux_tendsto {l : Filter ℝ} [l.IsCountablyGenerated]
    {g : Velocity n → ℝ} (hg : ∀ ξ, 0 < g ξ)
    (hl : ∀ ξ, Tendsto (fun x => p.reconstruct x ξ) l (𝓝 (g ξ))) :
    Tendsto (fun x => kineticEntropyFlux (p.reconstruct x)) l (𝓝 (kineticEntropyFlux g)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun ξ => c.constant * ((1 + squaredSpeed ξ) ^ 2 * p.envelope ξ))
  · exact Eventually.of_forall fun x => (c.entropyFlux_integrable x).aestronglyMeasurable
  · exact Eventually.of_forall fun x => Eventually.of_forall fun ξ => c.entropyFlux_bound x ξ
  · exact (p.polynomial_envelope_integrable 2).const_mul c.constant
  · exact Eventually.of_forall fun ξ => (tendsto_const_nhds.mul (hl ξ)).mul
      ((Real.continuousAt_log (hg ξ).ne').tendsto.comp (hl ξ))

end EntropyControl

theorem IsShockMomentPath.entropyFlux_limits {Ma : ℝ} (hp : p.IsShockMomentPath Ma) (hMa : 1 < Ma) :
    Tendsto (fun x => kineticEntropyFlux (p.reconstruct x)) atBot
        (𝓝 (kineticEntropyFlux (upstreamMaxwellian n Ma))) ∧
      Tendsto (fun x => kineticEntropyFlux (p.reconstruct x)) atTop
        (𝓝 (kineticEntropyFlux (downstreamMaxwellian n Ma))) := by
  obtain ⟨r, hr, hf⟩ := hp.density_floor hMa
  let c := p.entropyControl hr hf
  obtain ⟨hm, hshock⟩ := upstream_supersonic n hMa
  have hy := downstream_volume_pos (gasDimension_ge_one n) hm
  have hT : 0 < fluxTemperature (upstreamSpeed n Ma)
      (downstreamVolume (gasDimension n) (upstreamSpeed n Ma)) := by
    linarith [downstream_temperature_gt_one (gasDimension_ge_one n) hm hshock]
  constructor
  · apply c.entropyFlux_tendsto (maxwellian_pos (by norm_num) (by norm_num) _)
    intro ξ
    exact tendsto_transportAverage_atBot _ (p.continuous_source_spatial ξ)
      (fun y => p.abs_source_le_envelope y ξ)
      (p.source_tendsto (by norm_num) hp.1.rho_minus hp.1.mean_minus hp.1.temp_minus ξ)
  · apply c.entropyFlux_tendsto (maxwellian_pos (one_div_pos.mpr hy) hT _)
    intro ξ
    exact tendsto_transportAverage_atTop _ (p.continuous_source_spatial ξ)
      (fun y => p.abs_source_le_envelope y ξ)
      (p.source_tendsto hT hp.1.rho_plus hp.1.mean_plus hp.1.temp_plus ξ)

end CompactMaxwellianPath

theorem AdmissibleProfile.entropyFlux_limits {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ}
    (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma) :
    Tendsto (fun x => kineticEntropyFlux (f x)) atBot
        (𝓝 (kineticEntropyFlux (upstreamMaxwellian n Ma))) ∧
      Tendsto (fun x => kineticEntropyFlux (f x)) atTop
        (𝓝 (kineticEntropyFlux (downstreamMaxwellian n Ma))) := by
  obtain ⟨p, hp, he⟩ := hf.exists_shockMomentPath hMa
  have hH : (fun y => kineticEntropyFlux (f y)) = fun y => kineticEntropyFlux (p.reconstruct y) :=
    funext fun y => kineticEntropyFlux_congr_ae (he y)
  rw [hH]
  exact hp.entropyFlux_limits hMa

theorem AdmissibleProfile.dissipation_spatial_integrable {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ}
    (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma) :
    Integrable (fun x => kineticDissipation (f x) (maxwellianSource f x)) := by
  have hd (x : ℝ) : HasDerivAt (fun y => -kineticEntropyFlux (f y))
      (kineticDissipation (f x) (maxwellianSource f x)) x := by
    have hh := (hf.entropy_identity hMa x).1.neg
    change HasDerivAt (fun y => -kineticEntropyFlux (f y))
      (- -kineticDissipation (f x) (maxwellianSource f x)) x at hh
    simpa only [neg_neg] using hh
  exact integrable_nonnegative_derivative_of_two_limits hd
    (fun x => (hf.entropy_identity hMa x).2.1)
    (hf.entropyFlux_limits hMa).1.neg (hf.entropyFlux_limits hMa).2.neg

/-- The exact finite entropy budget for every admissible shock. No rate
of approach to the end states or spatial integrability is assumed. -/
theorem AdmissibleProfile.entropy_budget {n : ℕ} {Ma : ℝ} {f : ℝ → Velocity n → ℝ}
    (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma) :
    (∫ x, kineticDissipation (f x) (maxwellianSource f x)) =
      kineticEntropyFlux (upstreamMaxwellian n Ma) - kineticEntropyFlux (downstreamMaxwellian n Ma) := by
  have hd (x : ℝ) : HasDerivAt (fun y => -kineticEntropyFlux (f y))
      (kineticDissipation (f x) (maxwellianSource f x)) x := by
    have hh := (hf.entropy_identity hMa x).1.neg
    change HasDerivAt (fun y => -kineticEntropyFlux (f y))
      (- -kineticDissipation (f x) (maxwellianSource f x)) x at hh
    simpa only [neg_neg] using hh
  have hh := integral_of_hasDerivAt_of_tendsto hd (hf.dissipation_spatial_integrable hMa)
    (hf.entropyFlux_limits hMa).1.neg (hf.entropyFlux_limits hMa).2.neg
  convert hh using 1
  ring

end BGK

module

public import BGK.CapturePhase
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Rigidity of complete Maxwellian equilibria

The transport equation forces a compact-range reconstruction that equals
its local Maxwellian at every section to be spatially constant. In particular
an admissible shock at Mach number greater than one must have a section
which is not a Maxwellian. Deriving equilibrium from the sonic entropy
budget in the limiting compactness argument remains separate.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology

namespace CompactMaxwellianPath

variable {n : ℕ} (p : CompactMaxwellianPath n)

theorem reconstruct_constant_of_equilibrium
    (heq : ∀ x, p.reconstruct x =ᵐ[velocityMeasure n] p.source x) (a b : ℝ) :
    p.reconstruct a = p.reconstruct b := by
  let : Measure.IsOpenPosMeasure (velocityMeasure n) := by unfold velocityMeasure; infer_instance
  have hpoint (x : ℝ) : p.reconstruct x = p.source x := Measure.eq_of_ae_eq (heq x)
    (p.continuous_reconstruct.comp (continuous_const.prodMk continuous_id))
    (p.continuous_source.comp (continuous_const.prodMk continuous_id))
  have hae : p.reconstruct a =ᵐ[velocityMeasure n] p.reconstruct b := by
    filter_upwards [Measure.ae_eval_ne (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0 0] with ξ hξ
    have hD (x : ℝ) : HasDerivAt (fun y => p.reconstruct y ξ) 0 x := by
      have hh := p.hasDerivAt_reconstruct x ξ hξ
      rw [hpoint x, sub_self, zero_div] at hh
      exact hh
    exact is_const_of_deriv_eq_zero (fun x => (hD x).differentiableAt) (fun x => (hD x).deriv) a b
  exact Measure.eq_of_ae_eq hae
    (p.continuous_reconstruct.comp (continuous_const.prodMk continuous_id))
    (p.continuous_reconstruct.comp (continuous_const.prodMk continuous_id))

theorem state_constant_of_equilibrium (hm : p.MomentsMatch)
    (heq : ∀ x, p.reconstruct x =ᵐ[velocityMeasure n] p.source x) (a b : ℝ) :
    p.rho a = p.rho b ∧ p.mean a = p.mean b ∧ p.temp a = p.temp b := by
  have hh := p.reconstruct_constant_of_equilibrium heq a b
  exact ⟨by rw [← hm.density_eq a, ← hm.density_eq b, hh],
    by rw [← hm.mean_eq a, ← hm.mean_eq b, hh],
    by rw [← hm.temperature_eq a, ← hm.temperature_eq b, hh]⟩

end CompactMaxwellianPath

theorem AdmissibleProfile.constant_of_localMaxwellian {n : ℕ} {Ma : ℝ}
    {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma)
    (hlocal : ∀ x, f x =ᵐ[velocityMeasure n] maxwellianSource f x) (a b : ℝ) :
    f a =ᵐ[velocityMeasure n] f b := by
  obtain ⟨p, _, hrho, hmean, htemp, he⟩ := hf.exists_canonical_representation hMa
  have hsource (x : ℝ) : maxwellianSource f x = p.source x := by
    funext ξ
    simp only [maxwellianSource, CompactMaxwellianPath.source, hrho, hmean, htemp]
  have heq (x : ℝ) : p.reconstruct x =ᵐ[velocityMeasure n] p.source x := by
    rw [← hsource x]
    exact (he x).symm.trans (hlocal x)
  have hh := p.reconstruct_constant_of_equilibrium heq a b
  have hab : p.reconstruct a =ᵐ[velocityMeasure n] p.reconstruct b := Eventually.of_forall (congrFun hh)
  exact (he a).trans (hab.trans (he b).symm)

theorem AdmissibleProfile.not_constant {n : ℕ} {Ma : ℝ}
    {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma) :
    ¬ (∀ a b, f a =ᵐ[velocityMeasure n] f b) := by
  intro hconst
  have he : profileSpecificVolume f = fun _ => profileSpecificVolume f 0 := by
    funext x
    unfold profileSpecificVolume
    rw [density_congr_ae (hconst x 0)]
  have hm := (hf.specificVolume_limits hMa).1
  have hp := (hf.specificVolume_limits hMa).2
  rw [he] at hm hp
  have h1 : profileSpecificVolume f 0 = 1 := tendsto_nhds_unique tendsto_const_nhds hm
  have h2 : profileSpecificVolume f 0 = downstreamVolume (gasDimension n) (upstreamSpeed n Ma) :=
    tendsto_nhds_unique tendsto_const_nhds hp
  obtain ⟨hu, hs⟩ := upstream_supersonic n hMa
  have hy := downstream_volume_lt_one (gasDimension_ge_one n) hu hs
  linarith

/-- A genuine shock has a nonequilibrium spatial section. This conclusion
uses only the unchanged admissible-profile definition and `Ma > 1`. -/
theorem AdmissibleProfile.exists_nonequilibrium_section {n : ℕ} {Ma : ℝ}
    {f : ℝ → Velocity n → ℝ} (hf : AdmissibleProfile n Ma f) (hMa : 1 < Ma) :
    ∃ x, ¬ (f x =ᵐ[velocityMeasure n] maxwellianSource f x) := by
  by_contra h
  push Not at h
  exact hf.not_constant hMa (hf.constant_of_localMaxwellian hMa h)

end BGK

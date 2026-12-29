module

public import BGK.FluxShockReconstruction

/-! # The unchanged full weak-shock kinetic existence target -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set

/-- Every velocity dimension admits an actual nonconstant admissible BGK
shock for every sufficiently small supersonic Mach number. This discharges
the original existence target, with no added analytic hypotheses. Exhaustive
uniqueness is a separate target and is not asserted here. -/
theorem weakShockExistence : WeakShockExistence := by
  intro n
  obtain ⟨κ, hκ, δ, hδ, hshock⟩ := exists_uniform_BGK_flux_shock n
  let ms := upstreamSpeed n 1
  have hms : 0 < ms := (upstreamSpeed_sonic n).1
  refine ⟨δ / ms, div_pos hδ hms, fun Ma hMa hMaδ => ?_⟩
  have he : upstreamSpeed n Ma = ms * Ma := by simp only [ms, upstreamSpeed, mul_one]
  have hl : ms < upstreamSpeed n Ma := by
    rw [he]
    nlinarith
  have hr : upstreamSpeed n Ma ≤ ms + δ := by
    have hh := mul_lt_mul_of_pos_left hMaδ hms
    have hc : ms * (δ / ms) = δ := by field_simp
    rw [mul_add, mul_one, hc] at hh
    rw [he]
    exact hh.le
  obtain ⟨F⟩ := hshock (upstreamSpeed n Ma) ⟨hl, hr⟩
  exact ⟨F.compactPath.reconstruct, F.admissible hMa⟩

end BGK

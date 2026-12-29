module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # The exact centred heat-flux identity, with all integrability hypotheses -/

@[expose] public noncomputable section

namespace BGK

open MeasureTheory

/-- `v` is the normal velocity and `e` is the squared full speed. The
normalized mass flux is one. This proves equation `scaled-heat` directly
from the five moment identities, without assuming any velocity symmetry.
-/
theorem centered_heat_flux_identity {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f v e : α → ℝ) (r b d θ p Q : ℝ)
    (hf : Integrable f μ)
    (hvf : Integrable (fun ξ => v ξ * f ξ) μ)
    (hvvf : Integrable (fun ξ => v ξ ^ 2 * f ξ) μ)
    (hef : Integrable (fun ξ => e ξ * f ξ) μ)
    (hvef : Integrable (fun ξ => v ξ * e ξ * f ξ) μ)
    (hmass : (∫ ξ, f ξ ∂μ) = r)
    (hmomentum : (∫ ξ, v ξ * f ξ ∂μ) = 1)
    (hsecond : (∫ ξ, v ξ ^ 2 * f ξ ∂μ) = p)
    (henergy : (∫ ξ, e ξ * f ξ ∂μ) = r * (b ^ 2 + d * θ))
    (hflux : (∫ ξ, v ξ * e ξ * f ξ ∂μ) = 2 * Q)
    (hbr : b * r = 1) :
    (∫ ξ, (v ξ - b) * (e ξ - 2 * b * v ξ + b ^ 2) * f ξ ∂μ) =
      2 * Q + b ^ 2 - d * θ - 2 * p * b := by
  have heq : (fun ξ => (v ξ - b) * (e ξ - 2 * b * v ξ + b ^ 2) * f ξ) =
      (fun ξ => ((v ξ * e ξ * f ξ - b * (e ξ * f ξ)) -
        (2 * b) * (v ξ ^ 2 * f ξ)) + (3 * b ^ 2) * (v ξ * f ξ) - b ^ 3 * f ξ) := by
    funext ξ
    ring
  rw [heq]
  have hfirst : Integrable (fun ξ => v ξ * e ξ * f ξ - b * (e ξ * f ξ)) μ := by
    simpa only [Pi.sub_def] using hvef.sub (hef.const_mul b)
  have hsecondInt : Integrable (fun ξ => v ξ * e ξ * f ξ - b * (e ξ * f ξ) -
      (2 * b) * (v ξ ^ 2 * f ξ)) μ := by
    simpa only [Pi.sub_def] using hfirst.sub (hvvf.const_mul (2 * b))
  have hthirdInt : Integrable (fun ξ => v ξ * e ξ * f ξ - b * (e ξ * f ξ) -
      (2 * b) * (v ξ ^ 2 * f ξ) + (3 * b ^ 2) * (v ξ * f ξ)) μ := by
    simpa only [Pi.add_def] using hsecondInt.add (hvf.const_mul (3 * b ^ 2))
  rw [integral_sub hthirdInt (hf.const_mul (b ^ 3))]
  rw [integral_add hsecondInt (hvf.const_mul (3 * b ^ 2))]
  rw [integral_sub hfirst (hvvf.const_mul (2 * b))]
  rw [integral_sub hvef (hef.const_mul b)]
  simp only [integral_const_mul, hmass, hmomentum, hsecond, henergy, hflux]
  have h₁ := congrArg (fun t : ℝ => t * (b ^ 2 + d * θ)) hbr
  have h₂ := congrArg (fun t : ℝ => t * b ^ 2) hbr
  nlinarith

end BGK

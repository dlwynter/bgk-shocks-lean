module

public import BGK.KineticSymbol
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Exact action of the characteristic integral on complex Fourier modes

The symbols in `KineticSymbol` are the actual multipliers of the
linearized characteristic/moment integral, not abstract candidate matrices.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open MeasureTheory Filter Set
open scoped Topology

def complexMode (k x : ℝ) : ℂ := Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))

def complexTransportAverage (v : ℝ) (q : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ s in Ioi (0 : ℝ), (Real.exp (-s) : ℂ) * q (x - v * s)

theorem complexMode_ne_zero (k x : ℝ) : complexMode k x ≠ 0 := Complex.exp_ne_zero _

theorem complexMode_norm (k x : ℝ) : ‖complexMode k x‖ = 1 := by
  simp [complexMode, Complex.norm_exp]

theorem complexMode_flight_identity (k v x s : ℝ) :
    (Real.exp (-s) : ℂ) * complexMode k (x - v * s) =
      complexMode k x * Complex.exp (-(1 + Complex.I * (k * v : ℝ)) * (s : ℂ)) := by
  simp only [complexMode, Complex.ofReal_exp, ← Complex.exp_add,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg]
  congr 1
  ring

theorem complexRelaxation_integrable (t : ℝ) :
    IntegrableOn (fun s : ℝ => Complex.exp (-(1 + Complex.I * (t : ℂ)) * (s : ℂ)))
      (Ioi (0 : ℝ)) :=
  integrableOn_exp_mul_complex_Ioi (by simp) 0

theorem complexRelaxation_integral (t : ℝ) :
    (∫ s in Ioi (0 : ℝ), Complex.exp (-(1 + Complex.I * (t : ℂ)) * (s : ℂ))) =
      characteristicResolvent t := by
  rw [integral_exp_mul_complex_Ioi (by simp)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq,
    one_div, characteristicResolvent]

theorem complexMode_transport_integrable (C : ℂ) (k v x : ℝ) :
    IntegrableOn (fun s => (Real.exp (-s) : ℂ) * (C * complexMode k (x - v * s)))
      (Ioi (0 : ℝ)) := by
  have hh := (complexRelaxation_integrable (k * v)).const_mul (C * complexMode k x)
  change Integrable _ _
  convert hh using 1
  funext s
  rw [mul_left_comm, complexMode_flight_identity]
  ring

theorem complexTransportAverage_mode (C : ℂ) (k v x : ℝ) :
    complexTransportAverage v (fun y => C * complexMode k y) x =
      C * complexMode k x * characteristicResolvent (k * v) := by
  unfold complexTransportAverage
  have he : (fun s => (Real.exp (-s) : ℂ) * (C * complexMode k (x - v * s))) =
      fun s : ℝ => (C * complexMode k x) * Complex.exp (-(1 + Complex.I * (k * v : ℝ)) * (s : ℂ)) := by
    funext s
    rw [mul_left_comm, complexMode_flight_identity]
    ring
  rw [he, integral_const_mul, complexRelaxation_integral]

/-- The linearized preconditioned moment integrand applied to a Maxwellian
tangent times a spatial Fourier mode. Both the transport term and local
subtraction are included. -/
def kineticModeIntegrand {n : ℕ} (η : NaturalState n) (k : ℝ)
    (a : CollisionCoefficients n) (x : ℝ) (i : CollisionIndex n) (ξ : Velocity n) : ℂ :=
  (collisionWeight i ξ : ℂ) *
    ((1 + (ξ 0 : ℂ)) * complexTransportAverage (ξ 0)
      (fun y => (naturalMaxwellian η ξ : ℂ) * collisionPolynomial a ξ * complexMode k y) x -
      (naturalMaxwellian η ξ : ℂ) * collisionPolynomial a ξ * complexMode k x)

def kineticMomentMode {n : ℕ} (η : NaturalState n) (k : ℝ)
    (a : CollisionCoefficients n) (x : ℝ) : CollisionCoefficients n :=
  fun i => ∫ ξ, kineticModeIntegrand η k a x i ξ ∂velocityMeasure n

theorem kineticModeIntegrand_eq {n : ℕ} (η : NaturalState n) (k : ℝ)
    (a : CollisionCoefficients n) (x : ℝ) (i : CollisionIndex n) (ξ : Velocity n) :
    kineticModeIntegrand η k a x i ξ = complexMode k x * kineticSymbolIntegrand η k a i ξ := by
  rw [kineticModeIntegrand, complexTransportAverage_mode]
  unfold kineticSymbolIntegrand kineticSymbolMultiplier
  ring

theorem kineticMode_integrable {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    (k : ℝ) (a : CollisionCoefficients n) (x : ℝ) (i : CollisionIndex n) :
    Integrable (kineticModeIntegrand η k a x i) (velocityMeasure n) := by
  change Integrable (fun ξ => kineticModeIntegrand η k a x i ξ) _
  simpa only [kineticModeIntegrand_eq] using
    (kineticSymbol_integrable hc k a i).const_mul (complexMode k x)

theorem kineticMomentMode_eq {n : ℕ} (η : NaturalState n) (k : ℝ)
    (a : CollisionCoefficients n) (x : ℝ) :
    kineticMomentMode η k a x = complexMode k x • kineticSymbol η k a := by
  funext i
  simp only [kineticMomentMode, kineticModeIntegrand_eq, integral_const_mul,
    Pi.smul_apply, smul_eq_mul, kineticSymbol]

/-- A nonzero-frequency Fourier mode in the kernel of the actual
linearized characteristic/moment operator has zero amplitude. -/
theorem kineticMomentMode_kernel_eq_zero {n : ℕ} {η : NaturalState n} (hc : 0 < η.2.2)
    {k : ℝ} (hk : k ≠ 0) {a : CollisionCoefficients n} {x : ℝ}
    (ha : kineticMomentMode η k a x = 0) : a = 0 := by
  rw [kineticMomentMode_eq] at ha
  exact kineticSymbol_kernel_eq_zero hc hk
    ((smul_eq_zero.mp ha).resolve_left (complexMode_ne_zero k x))

end BGK

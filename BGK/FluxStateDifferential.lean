module

public import BGK.FluxPathMomentMap

/-! # The finite-dimensional physical flux chart and its exact differential -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open scoped ContDiff

abbrev FluxState := ℝ × (ℝ × ℝ)

def fluxPhysicalState (n : ℕ) (b : FluxState) : NaturalState n :=
  (1 / b.1, (normalMean n (b.2.1 * b.1), fluxChartTemperature b.1 b.2.1 b.2.2))

/-- The exact physical chart differential in coordinates `(y,j,p)`. -/
def fluxPhysicalStateDerivative (n : ℕ) (b : FluxState) : FluxState →L[ℝ] NaturalState n :=
  let Y : FluxState →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let J : FluxState →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let P : FluxState →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  ((-(b.1 ^ 2)⁻¹) • Y).prod
    ((ContinuousLinearMap.pi fun i => if i = 0 then b.1 • J + b.2.1 • Y else 0).prod
      ((b.2.2 - 2 * b.2.1 ^ 2 * b.1) • Y - (2 * b.2.1 * b.1 ^ 2) • J + b.1 • P))

@[simp] theorem fluxPhysicalStateDerivative_apply (n : ℕ) (b d : FluxState) :
    fluxPhysicalStateDerivative n b d =
      (-d.1 / b.1 ^ 2,
        (normalMean n (d.2.1 * b.1 + b.2.1 * d.1),
          (b.2.2 - 2 * b.2.1 ^ 2 * b.1) * d.1 -
            2 * b.2.1 * b.1 ^ 2 * d.2.1 + b.1 * d.2.2)) := by
  apply Prod.ext
  · simp [fluxPhysicalStateDerivative, div_eq_mul_inv, mul_comm]
  · apply Prod.ext
    · ext i
      by_cases hi : i = 0 <;> simp [fluxPhysicalStateDerivative, normalMean, hi, mul_comm]
    · simp [fluxPhysicalStateDerivative]

theorem contDiffAt_fluxPhysicalState (n : ℕ) {b : FluxState} (hy : 0 < b.1) :
    ContDiffAt ℝ ∞ (fluxPhysicalState n) b := by
  unfold fluxPhysicalState
  apply ContDiffAt.prodMk
  · fun_prop (disch := positivity)
  · apply ContDiffAt.prodMk
    · apply contDiffAt_pi.mpr
      intro i
      by_cases hi : i = 0
      · simp only [normalMean, hi, ite_true]
        fun_prop
      · simp only [normalMean, hi, ite_false]
        exact contDiffAt_const
    · unfold fluxChartTemperature
      fun_prop

theorem hasFDerivAt_fluxPhysicalState (n : ℕ) {b : FluxState} (hy : 0 < b.1) :
    HasFDerivAt (fluxPhysicalState n) (fluxPhysicalStateDerivative n b) b := by
  let Y : FluxState →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let J : FluxState →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let P : FluxState →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hY : HasFDerivAt (fun z : FluxState => z.1) Y b := Y.hasFDerivAt
  have hJ : HasFDerivAt (fun z : FluxState => z.2.1) J b := J.hasFDerivAt
  have hP : HasFDerivAt (fun z : FluxState => z.2.2) P b := P.hasFDerivAt
  have hρ : HasFDerivAt (fun z : FluxState => 1 / z.1) ((-(b.1 ^ 2)⁻¹) • Y) b := by
    convert (hasDerivAt_inv hy.ne').comp_hasFDerivAt b hY using 1
    · simp only [one_div, Function.comp_def]
  have hu : HasFDerivAt (fun z : FluxState => normalMean n (z.2.1 * z.1))
      (ContinuousLinearMap.pi fun i => if i = 0 then b.1 • J + b.2.1 • Y else 0) b := by
    apply hasFDerivAt_pi.mpr
    intro i
    by_cases hi : i = 0
    · simp only [normalMean, hi, ite_true]
      convert hJ.mul hY using 1
      apply ContinuousLinearMap.ext
      intro d
      simp [J, Y]
      ring
    · simp only [normalMean, hi, ite_false]
      exact hasFDerivAt_const 0 b
  have hT : HasFDerivAt (fun z : FluxState => fluxChartTemperature z.1 z.2.1 z.2.2)
      ((b.2.2 - 2 * b.2.1 ^ 2 * b.1) • Y - (2 * b.2.1 * b.1 ^ 2) • J + b.1 • P) b := by
    convert! (hP.mul hY).sub ((hJ.pow 2).mul (hY.pow 2)) using 1
    apply ContinuousLinearMap.ext
    intro d
    simp [J, Y, P]
    ring
  exact hρ.prodMk (hu.prodMk hT)

@[simp] theorem fderiv_fluxPhysicalState (n : ℕ) {b : FluxState} (hy : 0 < b.1) :
    fderiv ℝ (fluxPhysicalState n) b = fluxPhysicalStateDerivative n b :=
  (hasFDerivAt_fluxPhysicalState n hy).fderiv

/-- Natural coordinates of the actual flux chart. -/
def fluxNaturalState (n : ℕ) (b : FluxState) : NaturalState n :=
  physicalToNatural (fluxPhysicalState n b).1 (fluxPhysicalState n b).2.1
    (fluxPhysicalState n b).2.2

theorem contDiffAt_fluxNaturalState (n : ℕ) {b : FluxState}
    (hy : 0 < b.1) (hT : 0 < fluxChartTemperature b.1 b.2.1 b.2.2) :
    ContDiffAt ℝ ∞ (fluxNaturalState n) b := by
  exact (contDiffAt_physicalToNatural (by change 0 < 1 / b.1; positivity) hT).comp b
    (contDiffAt_fluxPhysicalState n hy)

theorem hasFDerivAt_fluxNaturalState (n : ℕ) {b : FluxState}
    (hy : 0 < b.1) (hT : 0 < fluxChartTemperature b.1 b.2.1 b.2.2) :
    HasFDerivAt (fluxNaturalState n)
      ((fderiv ℝ (fun z : NaturalState n => physicalToNatural z.1 z.2.1 z.2.2)
        (fluxPhysicalState n b)).comp (fluxPhysicalStateDerivative n b)) b := by
  exact ((contDiffAt_physicalToNatural (by change 0 < 1 / b.1; positivity) hT).differentiableAt
    (by simp)).hasFDerivAt.comp b (hasFDerivAt_fluxPhysicalState n hy)

/-- The inverse-temperature natural coordinate has the exact chart differential
needed to identify nonzero sonic center directions. -/
theorem fderiv_fluxNaturalState_temperature (n : ℕ) {b : FluxState}
    (hy : 0 < b.1) (hT : 0 < fluxChartTemperature b.1 b.2.1 b.2.2) (w : FluxState) :
    (fderiv ℝ (fluxNaturalState n) b w).2.2 =
      -(fluxPhysicalStateDerivative n b w).2.2 /
        (2 * fluxChartTemperature b.1 b.2.1 b.2.2 ^ 2) := by
  have hD := ((contDiffAt_fluxNaturalState n hy hT).differentiableAt (by simp)).hasFDerivAt.snd.snd
  have htemp := (hasFDerivAt_fluxPhysicalState n hy).snd.snd
  have hn : 2 * fluxChartTemperature b.1 b.2.1 b.2.2 ≠ 0 := by positivity
  have hInv := (hasDerivAt_inv hn).comp_hasFDerivAt b (htemp.const_smul (2 : ℝ))
  have he := hD.unique (show HasFDerivAt (fun z => (fluxNaturalState n z).2.2) _ b from by
    simpa only [fluxNaturalState, physicalToNatural, fluxPhysicalState, one_div,
      Pi.smul_apply, smul_eq_mul, Function.comp_def] using hInv)
  have hp := congrArg (fun L => L w) he
  change (fderiv ℝ (fluxNaturalState n) b w).2.2 =
    -((2 * fluxChartTemperature b.1 b.2.1 b.2.2) ^ 2)⁻¹ *
      (2 * (fluxPhysicalStateDerivative n b w).2.2) at hp
  rw [hp]
  field_simp

end BGK

module

public import BGK.PathNaturalCoordinates

/-! # Smooth BGK moment equation in physical and flux path coordinates

The finite-dimensional chart is now lifted to the supremum-norm Banach
space, including the logarithmic Maxwellian normalization. The composed
map agrees with the actual physical BGK equation on compact physical paths.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace BGK

open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction

def physicalComponentMomentOperator {n : ℕ} (κ : ℝ) (hκ : 0 < κ)
    (i : MomentIndex n) (J : ℝ) (P : ComponentPaths n) : ScalarPath :=
  naturalMomentOperator κ hκ i J (physicalNaturalPath n P)

theorem contDiffAt_physicalComponentMomentOperator {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (i : MomentIndex n) (J : ℝ) {P : ComponentPaths n}
    (hP : P ∈ PhysicalComponentDomain n) (hA : physicalNaturalPath n P ∈ NaturalPathInterior κ) :
    ContDiffAt ℝ ∞ (physicalComponentMomentOperator κ hκ i J) P :=
  ((contDiffOn_naturalMomentOperator hκ i J).contDiffAt
    ((isOpen_naturalPathInterior κ).mem_nhds hA)).comp P (contDiffAt_physicalNaturalPath hP)

theorem exists_smooth_physicalComponentMomentOperator {n : ℕ} {P : ComponentPaths n}
    (hP : P ∈ PhysicalComponentDomain n) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ, ∀ i J, ContDiffAt ℝ ∞ (physicalComponentMomentOperator κ hκ i J) P := by
  obtain ⟨κ, hκ, hA⟩ := physicalNaturalPath_exists_interior hP
  exact ⟨κ, hκ, fun i J => contDiffAt_physicalComponentMomentOperator hκ i J hP hA⟩

theorem physicalComponentMomentOperator_eq_physical {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (p : CompactMaxwellianPath n) {P : ComponentPaths n} (hP : P ∈ PhysicalComponentDomain n)
    (hA : NaturalPathValid κ (physicalNaturalPath n P))
    (hρ : ∀ x, P.1 x = p.rho x) (hu : ∀ x i, P.2.1 i x = p.mean x i)
    (hT : ∀ x, P.2.2 x = p.temp x) (J₀ : MomentIndex n → ℝ) (i : MomentIndex n) (x : ℝ) :
    physicalComponentMomentOperator κ hκ i (J₀ i) P x = p.momentOperator J₀ x i := by
  apply naturalMomentOperator_eq_physical hκ p hA
  intro y
  rw [physicalNaturalPath_apply hP, hρ y, hT y]
  congr 1
  funext j
  exact hu y j

def fluxPhysicalComponents (n : ℕ) (A : FluxPath) : ComponentPaths n :=
  (Ring.inverse A.1, ((fun i => if i = 0 then A.2.1 * A.1 else 0), fluxTemperaturePath A))

theorem fluxPhysicalComponents_mem {n : ℕ} {A : FluxPath} (hA : A ∈ FluxPathDomain) :
    fluxPhysicalComponents n A ∈ PhysicalComponentDomain n := by
  refine ⟨⟨(‖A.1‖ + 1)⁻¹, by positivity, fun x => ?_⟩, hA.2⟩
  change (‖A.1‖ + 1)⁻¹ ≤ Ring.inverse A.1 x
  rw [pathInverse_apply hA.1]
  apply inv_anti₀ (positiveScalarPath_pos hA.1 x)
  have hh : |A.1 x| ≤ ‖A.1‖ := A.1.norm_coe_le_norm x
  linarith [le_abs_self (A.1 x)]

theorem contDiffAt_fluxPhysicalComponents (n : ℕ) {A : FluxPath} (hA : A ∈ FluxPathDomain) :
    ContDiffAt ℝ ∞ (fluxPhysicalComponents n) A := by
  unfold fluxPhysicalComponents
  apply ((contDiffAt_pathInverse hA.1).comp A contDiffAt_fst).prodMk
  apply ContDiffAt.prodMk _ contDiff_fluxTemperaturePath.contDiffAt
  apply contDiffAt_pi.mpr
  intro i
  by_cases hi : i = 0
  · simp only [hi, ite_true]
    fun_prop
  · simp only [hi, ite_false]
    exact contDiffAt_const

def fluxNaturalPath (n : ℕ) (A : FluxPath) : NaturalPath n :=
  physicalNaturalPath n (fluxPhysicalComponents n A)

theorem contDiffAt_fluxNaturalPath (n : ℕ) {A : FluxPath} (hA : A ∈ FluxPathDomain) :
    ContDiffAt ℝ ∞ (fluxNaturalPath n) A :=
  (contDiffAt_physicalNaturalPath (fluxPhysicalComponents_mem hA)).comp A
    (contDiffAt_fluxPhysicalComponents n hA)

theorem fluxNaturalPath_apply {n : ℕ} {A : FluxPath} (hA : A ∈ FluxPathDomain) (x : ℝ) :
    fluxNaturalPath n A x = physicalToNatural (1 / A.1 x)
      (normalMean n (A.2.1 x * A.1 x)) (fluxChartTemperature (A.1 x) (A.2.1 x) (A.2.2 x)) := by
  rw [fluxNaturalPath, physicalNaturalPath_apply (fluxPhysicalComponents_mem hA)]
  simp only [fluxPhysicalComponents, pathInverse_apply hA.1, one_div, fluxTemperaturePath,
    fluxChartTemperature, mul_apply, sub_apply, pow_apply]
  congr 1
  funext i
  by_cases hi : i = 0 <;> simp [hi, normalMean]

def fluxPathMomentOperator {n : ℕ} (κ : ℝ) (hκ : 0 < κ)
    (i : MomentIndex n) (J : ℝ) (A : FluxPath) : ScalarPath :=
  physicalComponentMomentOperator κ hκ i J (fluxPhysicalComponents n A)

theorem exists_smooth_fluxPathMomentOperator {n : ℕ} {A : FluxPath} (hA : A ∈ FluxPathDomain) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ, ∀ i : MomentIndex n, ∀ J : ℝ,
      ContDiffAt ℝ ∞ (fluxPathMomentOperator κ hκ i J) A := by
  obtain ⟨κ, hκ, hD⟩ := exists_smooth_physicalComponentMomentOperator (fluxPhysicalComponents_mem (n := n) hA)
  exact ⟨κ, hκ, fun i J => (hD i J).comp A (contDiffAt_fluxPhysicalComponents n hA)⟩

end BGK

module

public import BGK.GlobalStateConvergence
public import BGK.BurgersSpace

/-! # The manuscript's conservative reference paths and global C₀ space -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology ZeroAtInfty

/-- Density, longitudinal momentum, and total energy. -/
abbrev ConservativeState := ℝ × (ℝ × ℝ)
abbrev ConservativeDeviation := C₀(ℝ, ConservativeState)

def conservativePhysicalState {n : ℕ} (a : NaturalState n) : ConservativeState :=
  (a.1, (a.1 * a.2.1 0, a.1 * (squaredSpeed a.2.1 + gasDimension n * a.2.2) / 2))

theorem continuous_conservativePhysicalState (n : ℕ) :
    Continuous (conservativePhysicalState (n := n)) := by
  unfold conservativePhysicalState squaredSpeed
  fun_prop

def referenceWeight (x : ℝ) : ℝ := (1 - burgersProfile 1 x) / 2

theorem referenceWeight_formula (x : ℝ) : referenceWeight x = (1 + Real.tanh x) / 2 := by
  simp [referenceWeight, burgersProfile]

theorem continuous_referenceWeight : Continuous referenceWeight := by
  exact (continuous_const.sub (continuous_iff_continuousAt.mpr
    fun x => (hasDerivAt_burgersProfile 1 x).continuousAt)).div_const 2

theorem referenceWeight_bounds (x : ℝ) : 0 ≤ referenceWeight x ∧ referenceWeight x ≤ 1 := by
  have h := abs_lt.mp (abs_burgersProfile_lt_one 1 x)
  dsimp [referenceWeight]
  constructor <;> linarith

theorem referenceWeight_limits : Tendsto referenceWeight atBot (𝓝 0) ∧
    Tendsto referenceWeight atTop (𝓝 1) := by
  unfold referenceWeight
  constructor
  · simpa only [sub_self, zero_div] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (burgersProfile_tendsto_atBot (by norm_num : (0 : ℝ) < 1))).div_const 2
  · convert ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (burgersProfile_tendsto_atTop (by norm_num : (0 : ℝ) < 1))).div_const 2 using 1 <;> norm_num

def conservativeReference (n : ℕ) (Ma x : ℝ) : ConservativeState :=
  (1 - referenceWeight x) • conservativePhysicalState (upstreamPhysicalState n Ma) +
    referenceWeight x • conservativePhysicalState (downstreamPhysicalState n Ma)

theorem continuous_conservativeReference (n : ℕ) (Ma : ℝ) :
    Continuous (conservativeReference n Ma) :=
  ((continuous_const.sub continuous_referenceWeight).smul continuous_const).add
    (continuous_referenceWeight.smul continuous_const)

theorem conservativeReference_limits (n : ℕ) (Ma : ℝ) :
    Tendsto (conservativeReference n Ma) atBot
      (𝓝 (conservativePhysicalState (upstreamPhysicalState n Ma))) ∧
    Tendsto (conservativeReference n Ma) atTop
      (𝓝 (conservativePhysicalState (downstreamPhysicalState n Ma))) := by
  unfold conservativeReference
  constructor
  · simpa only [sub_zero, one_smul, zero_smul, add_zero] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub referenceWeight_limits.1).smul
        (tendsto_const_nhds (x := conservativePhysicalState (upstreamPhysicalState n Ma)))).add
        (referenceWeight_limits.1.smul
          (tendsto_const_nhds (x := conservativePhysicalState (downstreamPhysicalState n Ma))))
  · simpa only [sub_self, zero_smul, one_smul, zero_add] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub referenceWeight_limits.2).smul
        (tendsto_const_nhds (x := conservativePhysicalState (upstreamPhysicalState n Ma)))).add
        (referenceWeight_limits.2.smul
          (tendsto_const_nhds (x := conservativePhysicalState (downstreamPhysicalState n Ma))))

namespace CompactMaxwellianPath
variable {n : ℕ} {Ma : ℝ} {p : CompactMaxwellianPath n}

def IsShockMomentPath.conservativeDeviation (hp : p.IsShockMomentPath Ma) : ConservativeDeviation where
  toFun x := conservativePhysicalState (p.physicalState x) - conservativeReference n Ma x
  continuous_toFun := ((continuous_conservativePhysicalState n).comp p.continuous_physicalState).sub
    (continuous_conservativeReference n Ma)
  zero_at_infty' := by
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    constructor
    · simpa only [sub_self, Function.comp_apply] using
        ((continuous_conservativePhysicalState n).continuousAt.tendsto.comp
          hp.physicalState_limits.1).sub (conservativeReference_limits n Ma).1
    · simpa only [sub_self, Function.comp_apply] using
        ((continuous_conservativePhysicalState n).continuousAt.tendsto.comp
          hp.physicalState_limits.2).sub (conservativeReference_limits n Ma).2

end CompactMaxwellianPath
end BGK

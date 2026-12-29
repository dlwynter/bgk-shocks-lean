module

public import BGK.ConservativeReference
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Uniform convergence of conservative deviations -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology ZeroAtInfty

theorem continuous_normalMean (n : ℕ) : Continuous (normalMean n) := by
  apply continuous_pi
  intro i
  by_cases hi : i = 0 <;> simp only [normalMean, hi, ite_true, ite_false]
  · exact continuous_id
  · exact continuous_const

theorem continuous_upstreamPhysicalState (n : ℕ) : Continuous (upstreamPhysicalState n) := by
  unfold upstreamPhysicalState
  exact continuous_const.prodMk (((continuous_normalMean n).comp
    (by unfold upstreamSpeed; fun_prop)).prodMk continuous_const)

theorem continuousAt_downstreamPhysicalState {n : ℕ} {Ma : ℝ} (hMa : 1 < Ma) :
    ContinuousAt (downstreamPhysicalState n) Ma := by
  have hm := (upstream_supersonic n hMa).1
  have hd := gasDimension_ge_one n
  have hy := (downstream_volume_pos hd hm).ne'
  have hn : (gasDimension n + 1) * upstreamSpeed n Ma ^ 2 ≠ 0 := by positivity
  have hc : ContinuousAt (fun q => downstreamVolume (gasDimension n) (upstreamSpeed n q)) Ma := by
    unfold downstreamVolume upstreamSpeed
    fun_prop (disch := exact hn)
  unfold downstreamPhysicalState
  apply ContinuousAt.prodMk (continuousAt_const.div hc hy)
  apply ContinuousAt.prodMk
  · exact (continuous_normalMean n).continuousAt.comp
      ((by unfold upstreamSpeed; fun_prop : ContinuousAt (upstreamSpeed n) Ma).mul hc)
  · unfold fluxTemperature momentumFlux
    have hmcont : ContinuousAt (upstreamSpeed n) Ma := by unfold upstreamSpeed; fun_prop
    exact ((hmcont.pow 2 |>.add continuousAt_const).mul hc).sub
      ((hmcont.pow 2).mul (hc.pow 2))

theorem conservativeReference_sub_bound (n : ℕ) (Ma m x : ℝ) :
    ‖conservativeReference n Ma x - conservativeReference n m x‖ ≤
      ‖conservativePhysicalState (upstreamPhysicalState n Ma) -
        conservativePhysicalState (upstreamPhysicalState n m)‖ +
      ‖conservativePhysicalState (downstreamPhysicalState n Ma) -
        conservativePhysicalState (downstreamPhysicalState n m)‖ := by
  have hw := referenceWeight_bounds x
  have he : conservativeReference n Ma x - conservativeReference n m x =
      (1 - referenceWeight x) • (conservativePhysicalState (upstreamPhysicalState n Ma) -
        conservativePhysicalState (upstreamPhysicalState n m)) +
      referenceWeight x • (conservativePhysicalState (downstreamPhysicalState n Ma) -
        conservativePhysicalState (downstreamPhysicalState n m)) := by
    unfold conservativeReference
    module
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hw.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hw.2

theorem tendstoUniformly_conservativeReference (n : ℕ) {Ma : ℕ → ℝ} {m : ℝ}
    (hm : 1 < m) (hM : Tendsto Ma atTop (𝓝 m)) :
    TendstoUniformly (fun k => conservativeReference n (Ma k)) (conservativeReference n m) atTop := by
  have hu := ((continuous_conservativePhysicalState n).comp (continuous_upstreamPhysicalState n)).continuousAt.tendsto.comp hM
  have hd := ((continuous_conservativePhysicalState n).continuousAt.comp
    (continuousAt_downstreamPhysicalState hm)).tendsto.comp hM
  have hs := (((tendsto_const_nhds (x := conservativePhysicalState (upstreamPhysicalState n m))).sub hu).norm).add
    (((tendsto_const_nhds (x := conservativePhysicalState (downstreamPhysicalState n m))).sub hd).norm)
  simp only [Function.comp_apply, sub_self, norm_zero, zero_add] at hs
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hs.eventually (gt_mem_nhds hε)] with k hk
  intro x
  rw [dist_eq_norm]
  exact (conservativeReference_sub_bound n m (Ma k) x).trans_lt hk

theorem tendstoUniformly_sub_of_tendstoUniformly {E : Type*} [NormedAddCommGroup E]
    {F G : ℕ → ℝ → E} {f g : ℝ → E}
    (hF : TendstoUniformly F f atTop) (hG : TendstoUniformly G g atTop) :
    TendstoUniformly (fun k x => F k x - G k x) (fun x => f x - g x) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hF (ε / 2) (half_pos hε),
    Metric.tendstoUniformly_iff.mp hG (ε / 2) (half_pos hε)] with k hk hl
  intro x
  exact (dist_sub_sub_le _ _ _ _).trans_lt ((add_lt_add (hk x) (hl x)).trans_eq (by ring))

namespace CompactMaxwellianPath
variable {n : ℕ}

theorem tendstoUniformly_conservativeState (p : CompactMaxwellianPath n)
    (q : ℕ → CompactMaxwellianPath n)
    (hρ : ∀ k, (q k).densityCeiling = p.densityCeiling)
    (hu : ∀ k, (q k).speedSquaredCeiling = p.speedSquaredCeiling)
    (ht : ∀ k, (q k).temperatureCeiling = p.temperatureCeiling)
    (hlim : TendstoUniformly (fun k => (q k).physicalState) p.physicalState atTop) :
    TendstoUniformly (fun k x => conservativePhysicalState ((q k).physicalState x))
      (fun x => conservativePhysicalState (p.physicalState x)) atTop := by
  let B := p.densityCeiling + (1 + p.speedSquaredCeiling) + p.temperatureCeiling
  have hc := (isCompact_closedBall (0 : NaturalState n) B).uniformContinuousOn_of_continuous
    (continuous_conservativePhysicalState n).continuousOn
  apply UniformContinuousOn.comp_tendstoUniformly (s := Metric.closedBall 0 B) ?_ ?_ hc hlim
  · intro k x
    simpa only [Metric.mem_closedBall, dist_zero_right, physicalState, B, hρ k, hu k, ht k] using
      (q k).physical_state_norm_bound x
  · intro x
    simpa only [Metric.mem_closedBall, dist_zero_right, physicalState, B] using p.physical_state_norm_bound x

theorem IsShockMomentPath.conservativeDeviation_tendsto {p : CompactMaxwellianPath n}
    {m : ℝ} (hp : p.IsShockMomentPath m) (q : ℕ → CompactMaxwellianPath n)
    (Ma : ℕ → ℝ) (hq : ∀ k, (q k).IsShockMomentPath (Ma k)) (hm : 1 < m)
    (hM : Tendsto Ma atTop (𝓝 m))
    (hρ : ∀ k, (q k).densityCeiling = p.densityCeiling)
    (hu : ∀ k, (q k).speedSquaredCeiling = p.speedSquaredCeiling)
    (ht : ∀ k, (q k).temperatureCeiling = p.temperatureCeiling)
    (hlim : TendstoUniformly (fun k => (q k).physicalState) p.physicalState atTop) :
    Tendsto (fun k => (hq k).conservativeDeviation) atTop (𝓝 hp.conservativeDeviation) := by
  apply ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mpr
  exact tendstoUniformly_sub_of_tendstoUniformly
    (p.tendstoUniformly_conservativeState q hρ hu ht hlim)
    (tendstoUniformly_conservativeReference n hm hM)

end CompactMaxwellianPath
end BGK

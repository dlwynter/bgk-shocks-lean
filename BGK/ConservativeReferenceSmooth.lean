module

public import BGK.ConservativeChartSmooth

/-! # Smooth parameter dependence of the actual reference paths -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter
open scoped Topology ContDiff ZeroAtInfty BoundedContinuousFunction

def weightedConstantPathL (g : ScalarPath) : ConservativeState →L[ℝ] ConservativePath := by
  let L : ConservativeState →ₗ[ℝ] ConservativePath :=
    { toFun := fun a => BoundedContinuousFunction.ofNormedAddCommGroup (fun x => g x • a)
        (g.continuous.smul continuous_const) (‖g‖ * ‖a‖) (fun x => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm x) (norm_nonneg a))
      map_add' := fun a b => by ext x <;> simp [smul_add]
      map_smul' := fun c a => by ext x <;> simp [smul_smul, mul_comm] }
  apply L.mkContinuous ‖g‖
  intro a
  exact (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => by
    change ‖g x • a‖ ≤ ‖g‖ * ‖a‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm x) (norm_nonneg a)

@[simp] theorem weightedConstantPathL_apply (g : ScalarPath) (a : ConservativeState) (x : ℝ) :
    weightedConstantPathL g a x = g x • a := rfl

def referenceWeightBCF : ScalarPath :=
  BoundedContinuousFunction.ofNormedAddCommGroup referenceWeight continuous_referenceWeight 1
    (fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg (referenceWeight_bounds x).1] using
      (referenceWeight_bounds x).2)

theorem conservativeReferenceBCF_eq (n : ℕ) (Ma : ℝ) :
    conservativeReferenceBCF n Ma =
      weightedConstantPathL (1 - referenceWeightBCF)
        (conservativePhysicalState (upstreamPhysicalState n Ma)) +
      weightedConstantPathL referenceWeightBCF
        (conservativePhysicalState (downstreamPhysicalState n Ma)) := by
  ext x <;> rfl

theorem contDiff_conservativePhysicalState (n : ℕ) :
    ContDiff ℝ ∞ (conservativePhysicalState (n := n)) := by
  unfold conservativePhysicalState squaredSpeed
  fun_prop

theorem contDiff_normalMean (n : ℕ) : ContDiff ℝ ∞ (normalMean n) := by
  apply contDiff_pi.mpr
  intro i
  by_cases hi : i = 0 <;> simp only [normalMean, hi, ite_true, ite_false] <;> fun_prop

theorem contDiff_upstreamPhysicalState (n : ℕ) : ContDiff ℝ ∞ (upstreamPhysicalState n) := by
  unfold upstreamPhysicalState
  exact contDiff_const.prodMk (((contDiff_normalMean n).comp
    (by unfold upstreamSpeed; fun_prop)).prodMk contDiff_const)

theorem contDiffAt_downstreamPhysicalState {n : ℕ} {Ma : ℝ} (hMa : 1 < Ma) :
    ContDiffAt ℝ ∞ (downstreamPhysicalState n) Ma := by
  have hm := (upstream_supersonic n hMa).1
  have hd := gasDimension_ge_one n
  have hy := (downstream_volume_pos hd hm).ne'
  have hn : (gasDimension n + 1) * upstreamSpeed n Ma ^ 2 ≠ 0 := by positivity
  have hc : ContDiffAt ℝ ∞ (fun q => downstreamVolume (gasDimension n) (upstreamSpeed n q)) Ma := by
    unfold downstreamVolume upstreamSpeed
    fun_prop (disch := exact hn)
  unfold downstreamPhysicalState
  apply ContDiffAt.prodMk (contDiffAt_const.div hc hy)
  apply ContDiffAt.prodMk
  · exact (contDiff_normalMean n).contDiffAt.comp Ma
      ((by unfold upstreamSpeed; fun_prop : ContDiffAt ℝ ∞ (upstreamSpeed n) Ma).mul hc)
  · unfold fluxTemperature momentumFlux
    have hmcont : ContDiffAt ℝ ∞ (upstreamSpeed n) Ma := by unfold upstreamSpeed; fun_prop
    exact ((hmcont.pow 2 |>.add contDiffAt_const).mul hc).sub
      ((hmcont.pow 2).mul (hc.pow 2))

theorem contDiffAt_conservativeReferenceBCF (n : ℕ) {Ma : ℝ} (hMa : 1 < Ma) :
    ContDiffAt ℝ ∞ (conservativeReferenceBCF n) Ma := by
  have he := funext (conservativeReferenceBCF_eq n)
  rw [he]
  exact ((weightedConstantPathL (1 - referenceWeightBCF)).contDiff.contDiffAt.comp Ma
    ((contDiff_conservativePhysicalState n).contDiffAt.comp Ma (contDiff_upstreamPhysicalState n).contDiffAt)).add
    ((weightedConstantPathL referenceWeightBCF).contDiff.contDiffAt.comp Ma
      ((contDiff_conservativePhysicalState n).contDiffAt.comp Ma (contDiffAt_downstreamPhysicalState hMa)))

theorem contDiffAt_conservativeStatePathBCF (n : ℕ) {z : ℝ × ConservativeDeviation} (hMa : 1 < z.1) :
    ContDiffAt ℝ ∞ (conservativeStatePathBCF n) z :=
  ((contDiffAt_conservativeReferenceBCF n hMa).comp z contDiffAt_fst).add
    (conservativeC0Embedding.contDiff.contDiffAt.comp z contDiffAt_snd)

theorem contDiffAt_conservativeChartPath {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) : ContDiffAt ℝ ∞ (conservativeChartPath n) z :=
  (contDiffAt_conservativeFluxPath (gasDimension n) (conservativeStatePath_density_floor hz)).comp z
    (splitConservativePathL.contDiff.contDiffAt.comp z (contDiffAt_conservativeStatePathBCF n hz.1))

end BGK

module

public import BGK.ConservativeStateDomain
public import Mathlib.Analysis.Convex.PathConnected

/-! # The physical C₀ continuation domain and its compact state ranges -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Set Filter
open scoped Topology ZeroAtInfty BoundedContinuousFunction

abbrev ConservativePath := ℝ →ᵇ ConservativeState

def conservativeStatePath (n : ℕ) (z : ℝ × ConservativeDeviation) (x : ℝ) : ConservativeState :=
  conservativeReference n z.1 x + z.2 x

def ConservativeContinuationDomain (n : ℕ) : Set (ℝ × ConservativeDeviation) :=
  {z | 1 < z.1 ∧ ∀ x, conservativeStatePath n z x ∈ conservativePhysicalDomain}

theorem continuous_conservativeStatePath (n : ℕ) (z : ℝ × ConservativeDeviation) :
    Continuous (conservativeStatePath n z) :=
  (continuous_conservativeReference n z.1).add (map_continuous z.2)

theorem conservativeStatePath_limits (n : ℕ) (z : ℝ × ConservativeDeviation) :
    Tendsto (conservativeStatePath n z) atBot
      (𝓝 (conservativePhysicalState (upstreamPhysicalState n z.1))) ∧
    Tendsto (conservativeStatePath n z) atTop
      (𝓝 (conservativePhysicalState (downstreamPhysicalState n z.1))) := by
  have hz := zero_at_infty z.2
  rw [cocompact_eq_atBot_atTop, tendsto_sup] at hz
  unfold conservativeStatePath
  constructor
  · simpa only [add_zero] using (conservativeReference_limits n z.1).1.add hz.1
  · simpa only [add_zero] using (conservativeReference_limits n z.1).2.add hz.2

def conservativeDiscriminant (U : ConservativeState) : ℝ := 2 * U.1 * U.2.2 - U.2.1 ^ 2

theorem continuous_conservativeDiscriminant : Continuous conservativeDiscriminant := by
  unfold conservativeDiscriminant
  fun_prop

/-- An arbitrary continuous path with physical endpoints and pointwise
physical states has a compact range strictly inside the physical domain. -/
theorem exists_compact_conservative_range {U : ℝ → ConservativeState} {Um Up : ConservativeState}
    (hc : Continuous U) (hU : ∀ x, U x ∈ conservativePhysicalDomain)
    (hm : Um ∈ conservativePhysicalDomain) (hp : Up ∈ conservativePhysicalDomain)
    (hminus : Tendsto U atBot (𝓝 Um)) (hplus : Tendsto U atTop (𝓝 Up)) :
    ∃ K : Set ConservativeState, IsCompact K ∧ K ⊆ conservativePhysicalDomain ∧ range U ⊆ K := by
  obtain ⟨B, hB⟩ := bounded_above_of_two_limits hc.norm hminus.norm hplus.norm
  obtain ⟨r, hr, hρ⟩ := positive_lower_bound_of_two_limits hc.fst (fun x => (hU x).1)
    hm.1 hp.1 hminus.fst_nhds hplus.fst_nhds
  have hd (a : ConservativeState) (ha : a ∈ conservativePhysicalDomain) :
      0 < conservativeDiscriminant a := sub_pos.mpr ha.2
  obtain ⟨s, hs, hD⟩ := positive_lower_bound_of_two_limits
    (continuous_conservativeDiscriminant.comp hc) (fun x => hd _ (hU x)) (hd _ hm) (hd _ hp)
    (continuous_conservativeDiscriminant.continuousAt.tendsto.comp hminus)
    (continuous_conservativeDiscriminant.continuousAt.tendsto.comp hplus)
  let K := Metric.closedBall (0 : ConservativeState) B ∩ {a | r ≤ a.1} ∩ {a | s ≤ conservativeDiscriminant a}
  refine ⟨K, ?_, ?_, ?_⟩
  · exact ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_fst)).inter_right
      (isClosed_le continuous_const continuous_conservativeDiscriminant)
  · intro a ha
    exact ⟨hr.trans_le ha.1.2, sub_pos.mp (hs.trans_le ha.2)⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hB x, hρ x⟩, hD x⟩

theorem conservativeStatePath_compact_range {n : ℕ} {z : ℝ × ConservativeDeviation}
    (hz : z ∈ ConservativeContinuationDomain n) :
    ∃ K : Set ConservativeState, IsCompact K ∧ K ⊆ conservativePhysicalDomain ∧
      range (conservativeStatePath n z) ⊆ K :=
  exists_compact_conservative_range (continuous_conservativeStatePath n z) hz.2
    (conservative_endstates_mem_domain n hz.1).1 (conservative_endstates_mem_domain n hz.1).2
    (conservativeStatePath_limits n z).1 (conservativeStatePath_limits n z).2

def conservativeReferenceBCF (n : ℕ) (Ma : ℝ) : ConservativePath :=
  let hb := bounded_above_of_two_limits (continuous_conservativeReference n Ma).norm
    (conservativeReference_limits n Ma).1.norm (conservativeReference_limits n Ma).2.norm
  BoundedContinuousFunction.ofNormedAddCommGroup (conservativeReference n Ma)
    (continuous_conservativeReference n Ma) (Classical.choose hb) (Classical.choose_spec hb)

@[simp] theorem conservativeReferenceBCF_apply (n : ℕ) (Ma x : ℝ) :
    conservativeReferenceBCF n Ma x = conservativeReference n Ma x := rfl

theorem continuousAt_conservativeReferenceBCF (n : ℕ) {Ma : ℝ} (hMa : 1 < Ma) :
    ContinuousAt (conservativeReferenceBCF n) Ma := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro m hm
  apply BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
  exact tendstoUniformly_conservativeReference n hMa hm

def conservativeStatePathBCF (n : ℕ) (z : ℝ × ConservativeDeviation) : ConservativePath :=
  conservativeReferenceBCF n z.1 + z.2.toBCF

@[simp] theorem conservativeStatePathBCF_apply (n : ℕ) (z : ℝ × ConservativeDeviation) (x : ℝ) :
    conservativeStatePathBCF n z x = conservativeStatePath n z x := rfl

theorem continuousAt_conservativeStatePathBCF (n : ℕ) {z : ℝ × ConservativeDeviation} (hz : 1 < z.1) :
    ContinuousAt (conservativeStatePathBCF n) z :=
  ((continuousAt_conservativeReferenceBCF n hz).comp continuousAt_fst).add
    (ZeroAtInftyContinuousMap.isometry_toBCF.continuous.continuousAt.comp continuousAt_snd)

/-- Openness follows from proved compact state ranges, not from an assumed
uniform physical margin in the definition of the domain. -/
theorem isOpen_conservativeContinuationDomain (n : ℕ) : IsOpen (ConservativeContinuationDomain n) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨K, hK, hKO, hUK⟩ := conservativeStatePath_compact_range hz
  obtain ⟨ε, hε, he⟩ := hK.exists_cthickening_subset_open isOpen_conservativePhysicalDomain hKO
  have hM : ∀ᶠ w : ℝ × ConservativeDeviation in 𝓝 z, 1 < w.1 :=
    continuousAt_fst.eventually (lt_mem_nhds hz.1)
  have hclose : ∀ᶠ w : ℝ × ConservativeDeviation in 𝓝 z,
      dist (conservativeStatePathBCF n w) (conservativeStatePathBCF n z) < ε :=
    (continuousAt_conservativeStatePathBCF n hz.1).eventually (Metric.ball_mem_nhds _ hε)
  filter_upwards [hM, hclose] with w hw hdist
  refine ⟨hw, fun x => he ?_⟩
  apply Metric.mem_cthickening_of_dist_le _ (conservativeStatePath n z x) ε K (hUK (mem_range_self x))
  exact ((BoundedContinuousFunction.dist_coe_le_dist (f := conservativeStatePathBCF n w)
    (g := conservativeStatePathBCF n z) x).trans hdist.le)

theorem conservativeContinuationDomain_zero (n : ℕ) {Ma : ℝ} (hMa : 1 < Ma) :
    (Ma, (0 : ConservativeDeviation)) ∈ ConservativeContinuationDomain n := by
  refine ⟨hMa, fun x => ?_⟩
  simpa only [conservativeStatePath, FunLike.coe_zero, Pi.zero_apply, add_zero] using
    conservativeReference_mem_domain n hMa x

theorem convex_conservativeContinuation_fiber (n : ℕ) (Ma : ℝ) :
    Convex ℝ {w : ConservativeDeviation | (Ma, w) ∈ ConservativeContinuationDomain n} := by
  intro u hu v hv a b ha hb hab
  refine ⟨hu.1, fun x => ?_⟩
  have hh := convex_conservativePhysicalDomain (hu.2 x) (hv.2 x) ha hb hab
  have he : conservativeStatePath n (Ma, a • u + b • v) x =
      a • conservativeStatePath n (Ma, u) x + b • conservativeStatePath n (Ma, v) x := by
    change conservativeReference n Ma x + (a • u x + b • v x) =
      a • (conservativeReference n Ma x + u x) + b • (conservativeReference n Ma x + v x)
    rw [smul_add, smul_add]
    have h := congrArg (fun c : ℝ => c • conservativeReference n Ma x) hab
    simp only [add_smul, one_smul] at h
    calc
      _ = (a • conservativeReference n Ma x + b • conservativeReference n Ma x) + (a • u x + b • v x) := congrArg (fun y => y + (a • u x + b • v x)) h.symm
      _ = _ := by abel
  rwa [he]

theorem isPathConnected_conservativeContinuationDomain (n : ℕ) :
    IsPathConnected (ConservativeContinuationDomain n) := by
  refine ⟨(2, 0), conservativeContinuationDomain_zero n (by norm_num), ?_⟩
  intro z hz
  have hline := (convex_Ioi (1 : ℝ)).isPathConnected ⟨2, by norm_num⟩
  have hb := (hline.joinedIn 2 (by norm_num) z.1 hz.1).map
    (continuous_id.prodMk (continuous_const (y := (0 : ConservativeDeviation)))).continuousOn
  have hb' : JoinedIn (ConservativeContinuationDomain n) (2, 0) (z.1, 0) := by
    apply hb.mono
    rintro _ ⟨m, hm, rfl⟩
    exact conservativeContinuationDomain_zero n hm
  have hf := (convex_conservativeContinuation_fiber n z.1).isPathConnected
    ⟨0, conservativeContinuationDomain_zero n hz.1⟩
  have hh := (hf.joinedIn 0 (conservativeContinuationDomain_zero n hz.1) z.2 hz).map
    (show Continuous (fun w : ConservativeDeviation => (z.1, w)) by fun_prop).continuousOn
  apply hb'.trans
  apply hh.mono
  rintro _ ⟨w, hw, rfl⟩
  exact hw

theorem isConnected_conservativeContinuationDomain (n : ℕ) :
    IsConnected (ConservativeContinuationDomain n) :=
  (isPathConnected_conservativeContinuationDomain n).isConnected

end BGK

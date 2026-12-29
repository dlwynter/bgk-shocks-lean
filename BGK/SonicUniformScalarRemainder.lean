module

public import BGK.SonicScalarBounds

/-! # Uniform O(a) bounds for the complete actual scalar BGK remainder -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology ContDiff BoundedContinuousFunction

attribute [local irreducible] sonicSlowCenterSolverL sonicCenterSolverL fluxSonicPhysicalInverseL

/-- All scalar remainder bounds are discharged for the actual constructed
BGK slave and weighted inverse on one positive closed sonic interval. -/
theorem exists_uniform_BGK_scalarRemainder (n : ℕ) {M : ℝ} (hM : 0 < M) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ, ∃ δ R K₁ K₂ A : ℝ,
      0 < δ ∧ 0 < R ∧ 0 < K₁ ∧ 0 < K₂ ∧ 0 < A ∧
      ∀ m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ), ∃ hm : 0 < m,
        ∃ D : BGKSlaveMapData n κ hκ m hm M R,
          (∀ w : ScalarPath, ‖w‖ ≤ M → ‖D.normalized w‖ ≤ R) ∧
          (∀ w : ScalarPath, ‖w‖ < M → ContDiffAt ℝ ∞ D.normalized w ∧
            ‖fderiv ℝ D.normalized w‖ ≤ K₁ ∧ ‖fderiv ℝ (fderiv ℝ D.normalized) w‖ ≤ K₂) ∧
          (∀ w : ScalarPath, ‖w‖ ≤ M → Tendsto w atBot (𝓝 1) → Tendsto w atTop (𝓝 (-1)) →
            NoncenterZeroEnds (D.normalized w)) ∧
          (∀ w : ScalarPath, ‖w‖ < M → ∀ v : ScalarPath, PathZeroEnds v →
            NoncenterZeroEnds (fderiv ℝ D.normalized w v)) ∧
          (0 < amplitude (gasDimension n) m → ∀ w w' : ScalarPath, ‖w‖ < M → ‖w'‖ ≤ M →
            (∀ x, HasDerivAt w (w' x) x) → UniformContinuous w' →
            ‖D.scalarRemainder (w, w')‖ ≤ A * amplitude (gasDimension n) m ∧
            ∀ v v' : ScalarPath, (∀ x, HasDerivAt v (v' x) x) → UniformContinuous v' →
              ‖fderiv ℝ D.scalarRemainder (w, w') (v, v')‖ ≤
                A * amplitude (gasDimension n) m * (‖v‖ + ‖v'‖)) := by
  obtain ⟨κ, hκ, δ₀, R, K₁, K₂, C, K, hδ₀, hR, hK₁, hK₂, hC, hK, hs⟩ :=
    exists_uniform_BGK_reduction_bounds n hM
  obtain ⟨δB, B, hδB, hB, hInv⟩ := exists_sonic_uniform_center_inverse n
  let m₀ : SonicParameter := ⟨upstreamSpeed n 1, (upstreamSpeed_sonic n).1⟩
  let E := |sonicEnergyCoefficient n m₀.val| + 1
  have hE : 0 < E := by dsimp [E]; positivity
  have hc : Continuous (fun s : SonicParameter => |sonicEnergyCoefficient n s.val|) := by
    unfold sonicEnergyCoefficient
    fun_prop
  have he : ∀ᶠ s : SonicParameter in 𝓝 m₀, |sonicEnergyCoefficient n s.val| < E :=
    hc.continuousAt.eventually (gt_mem_nhds (by dsimp [E]; linarith))
  obtain ⟨δE, hδE, hEI⟩ := sonic_eventually_closed_interval m₀ _ he
  let A₀ := 2 * E * B * M ^ 2 + B * C + B * K * M
  let A₁ := 2 * E * B * M + B * C + B * K * (M + 1)
  let A := A₀ + A₁ + 1
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
  have hA₁ : 0 ≤ A₁ := by dsimp [A₁]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have h₀A : A₀ ≤ A := by dsimp [A]; linarith
  have h₁A : A₁ ≤ A := by dsimp [A]; linarith
  refine ⟨κ, hκ, min δ₀ (min δB δE), R, K₁, K₂, A,
    lt_min hδ₀ (lt_min hδB hδE), hR, hK₁, hK₂, hA, fun m hm => ?_⟩
  have hm₀ : m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ₀) :=
    ⟨hm.1, hm.2.trans (add_le_add le_rfl (min_le_left _ _))⟩
  have hmB : m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δB) :=
    ⟨hm.1, hm.2.trans (add_le_add le_rfl ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hmE : m ∈ Icc m₀.val (m₀.val + δE) :=
    ⟨hm.1, hm.2.trans (add_le_add le_rfl ((min_le_right _ _).trans (min_le_right _ _)))⟩
  obtain ⟨hm', D, hnorm, hder, hends, hDends, herr, htotal⟩ := hs m hm₀
  obtain ⟨_, hBN, hT⟩ := hInv m hmB
  have hCE : |sonicEnergyCoefficient n m| ≤ E := (hEI m hmE).2.le
  refine ⟨hm', D, hnorm, hder, hends, hDends, fun ha w w' hw hw' hd hu => ?_⟩
  obtain ⟨hEv, hEd⟩ := herr ha w w' hw hw' hd hu
  obtain ⟨hN, hNN⟩ := htotal w hw
  have hTT : ∀ q q' : ScalarPath, (∀ x, HasDerivAt q (q' x) x) →
      ‖sonicCenterEnergyErrorL (n := n) hm' (amplitude (gasDimension n) m) q‖ ≤
        amplitude (gasDimension n) m * B * ‖q'‖ := by
    intro q q' hq
    simpa only [sonicCenterEnergyErrorL, sub_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, abs_of_pos ha] using hT _ ha.ne' q q' hq
  have hbound₀ : 2 * |sonicEnergyCoefficient n m| * B * M ^ 2 + B * C + B * K * M ≤ A := by
    apply le_trans (b := A₀) _ h₀A
    dsimp only [A₀]
    gcongr
  have hbound₁ : 2 * |sonicEnergyCoefficient n m| * B * M + B * C + B * K * (M + 1) ≤ A := by
    apply le_trans (b := A₁) _ h₁A
    dsimp only [A₁]
    gcongr
  constructor
  · exact (D.scalarRemainder_norm_le ha hM.le hB.le hK.le (hBN _) hTT hw.le hw' hd hEv hN).trans
      (mul_le_mul_of_nonneg_right hbound₀ ha.le)
  · intro v v' hdv huv
    exact (D.scalarRemainder_fderiv_norm_le ha hM.le hB.le hK.le (hBN _) hTT hw hw' hd hN hNN v v' hdv (hEd v v' hdv huv)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbound₁ ha.le) (by positivity))

end BGK

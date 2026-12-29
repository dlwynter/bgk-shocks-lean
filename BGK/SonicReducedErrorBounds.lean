module

public import BGK.SonicReducedNonlinearity

/-! # Uniform O(a) Euler error for the actual total reduced BGK nonlinearity -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open Filter Set
open scoped Topology ContDiff BoundedContinuousFunction

attribute [local irreducible] sonicSlaveSolverL fluxSonicPhysicalInverseL

/-- The same actually constructed slave has its endpoint and derivative
properties and the total normalized error required in the Burgers reduction.
The derivative includes every slave variation. -/
theorem exists_uniform_BGK_reducedEulerError (n : ℕ) {M : ℝ} (hM : 0 < M) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ, ∃ δ R K₁ K₂ C : ℝ,
      0 < δ ∧ 0 < R ∧ 0 < K₁ ∧ 0 < K₂ ∧ 0 < C ∧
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
            ‖D.reducedEulerError w‖ ≤ C * amplitude (gasDimension n) m ∧
            ∀ v v' : ScalarPath, (∀ x, HasDerivAt v (v' x) x) → UniformContinuous v' →
              ‖fderiv ℝ D.reducedEulerError w v‖ ≤
                C * amplitude (gasDimension n) m * (‖v‖ + ‖v'‖)) := by
  obtain ⟨κ, hκ, δ₀, R, K₁, K₂, C₀, hδ₀, hR, hK₁, hK₂, hC₀, hs⟩ :=
    exists_uniform_BGK_slave_nonlinear_error n hM
  let m₀ : SonicParameter := ⟨upstreamSpeed n 1, (upstreamSpeed_sonic n).1⟩
  obtain ⟨_, D₀, _⟩ := hs m₀.val ⟨le_rfl, by dsimp only [m₀]; linarith⟩
  obtain ⟨δE, r, C₁, hδE, hr, hC₁, hE⟩ := exists_uniform_scaledSonicCenterError_bounds n hκ D₀.base_mem
  have ha₀ : amplitude (gasDimension n) m₀.val = 0 :=
    amplitude_at_sonic (gasDimension_ge_one n) m₀.property (upstreamSpeed_sonic n).2
  have hat : Tendsto (fun s : SonicParameter => M * amplitude (gasDimension n) s.val) (𝓝 m₀) (𝓝 0) := by
    have hh := ((continuous_sonicAmplitude n).continuousAt (x := m₀)).tendsto.const_mul M
    simpa only [ha₀, mul_zero] using hh
  obtain ⟨δ₁, hδ₁, hI⟩ := sonic_eventually_closed_interval m₀ _ (hat.eventually (gt_mem_nhds hr))
  let B := (C₁ * M ^ 2 + C₀) + (C₁ * M + C₀) + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hBv : C₁ * M ^ 2 + C₀ ≤ B := by
    have hh : 0 ≤ C₁ * M + C₀ := by positivity
    dsimp [B]; linarith
  have hBd : C₁ * M + C₀ ≤ B := by
    have hh : 0 ≤ C₁ * M ^ 2 + C₀ := by positivity
    dsimp [B]; linarith
  refine ⟨κ, hκ, min δ₀ (min δE δ₁), R, K₁, K₂, B,
    lt_min hδ₀ (lt_min hδE hδ₁), hR, hK₁, hK₂, hB, fun m hm => ?_⟩
  have hm₀ : m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δ₀) :=
    ⟨hm.1, hm.2.trans (add_le_add le_rfl (min_le_left _ _))⟩
  have hmE : m ∈ Icc (upstreamSpeed n 1) (upstreamSpeed n 1 + δE) :=
    ⟨hm.1, hm.2.trans (add_le_add le_rfl ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hm₁ : m ∈ Icc m₀.val (m₀.val + δ₁) :=
    ⟨hm.1, hm.2.trans (add_le_add le_rfl ((min_le_right _ _).trans (min_le_right _ _)))⟩
  obtain ⟨hm', D, hnorm, hder, hends, hDends, herror⟩ := hs m hm₀
  obtain ⟨_, hsmall⟩ := hI m hm₁
  obtain ⟨_, hEm⟩ := hE m hmE
  refine ⟨hm', D, hnorm, hder, hends, hDends, fun ha w w' hw hw' hd hu => ?_⟩
  let a := amplitude (gasDimension n) m
  have ha' : 0 < a := ha
  have haw : a * ‖w‖ < r := (mul_le_mul_of_nonneg_left hw.le ha'.le).trans_lt (by simpa only [mul_comm] using hsmall)
  obtain ⟨hwG, hcenter, hcenterD⟩ := hEm a ha' w w' haw hd hu
  obtain ⟨hslave, hslaveD⟩ := D.scaledSlaveError_bounds ha hC₀.le herror hw hwG
  constructor
  · rw [D.reducedEulerError_decomposition ha.ne']
    calc
      _ ≤ ‖scaledSonicCenterError (n := n) κ hκ m a w‖ + ‖D.scaledSlaveError w‖ := norm_add_le _ _
      _ ≤ C₁ * a * ‖w‖ * ‖w'‖ + C₀ * a := add_le_add hcenter hslave
      _ ≤ C₁ * a * M * M + C₀ * a := by gcongr
      _ = (C₁ * M ^ 2 + C₀) * a := by ring
      _ ≤ B * a := mul_le_mul_of_nonneg_right hBv ha'.le
  · intro v v' hdv huv
    rw [D.reducedEulerError_fderiv_decomposition ha.ne' hw hwG]
    calc
      _ ≤ ‖fderiv ℝ (scaledSonicCenterError (n := n) κ hκ m a) w v‖ +
          ‖fderiv ℝ D.scaledSlaveError w v‖ := norm_add_le _ _
      _ ≤ C₁ * a * (‖w‖ * ‖v'‖ + ‖w'‖ * ‖v‖) + C₀ * a * ‖v‖ :=
        add_le_add (hcenterD v v' hdv huv) (hslaveD v)
      _ ≤ C₁ * a * (M * ‖v'‖ + M * ‖v‖) + C₀ * a * ‖v‖ := by gcongr
      _ ≤ (C₁ * M + C₀) * a * (‖v‖ + ‖v'‖) := by nlinarith [mul_nonneg (mul_nonneg hC₀.le ha'.le) (norm_nonneg v')]
      _ ≤ B * a * (‖v‖ + ‖v'‖) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hBd ha'.le) (by positivity)

end BGK

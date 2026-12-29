module

public import BGK.ReconstructionModulus
public import BGK.CollisionPolynomial
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.UniformSpace.CompleteSeparated
public import Mathlib.Topology.Sequences

/-! # Compactness of the actual reconstructed collision moments

The spatial modulus is a consequence of characteristic averaging. No
equicontinuity assumption is imposed on the source paths. A common physical
range supplies both this modulus and the pointwise bounds for Arzelà–Ascoli.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK
open MeasureTheory Filter Set
open scoped Topology

namespace CompactMaxwellianPath
variable {n : ℕ} (p : CompactMaxwellianPath n)

theorem momentSpatialModulus_nonneg (i : MomentIndex n) (h : ℝ) :
    0 ≤ p.momentSpatialModulus i h := by
  apply integral_nonneg
  intro ξ
  positivity [p.envelope_pos ξ, flightSpatialModulus_nonneg (ξ 0) h]

theorem momentSpatialModulus_abs (i : MomentIndex n) (h : ℝ) :
    p.momentSpatialModulus i |h| = p.momentSpatialModulus i h := by
  simp only [momentSpatialModulus, flightSpatialModulus, abs_abs]

theorem reconstruct_moment_bound (i : MomentIndex n) (x : ℝ) :
    |kineticMoment i (p.reconstruct x)| ≤
      ∫ ξ, |momentWeight i ξ| * p.envelope ξ ∂velocityMeasure n := by
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae (p.reconstruct_moment_integrable i x).abs (p.moment_envelope_integrable i)
  exact Eventually.of_forall fun ξ => by
    change |momentWeight i ξ * p.reconstruct x ξ| ≤ |momentWeight i ξ| * p.envelope ξ
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (p.abs_reconstruct_le_envelope x ξ) (abs_nonneg _)

def reconstructedMoments (x : ℝ) : CollisionIndex n → ℝ :=
  fun i => kineticMoment (collisionMomentIndex i) (p.reconstruct x)

def collisionSpatialModulus (h : ℝ) : ℝ :=
  ∑ i : CollisionIndex n, p.momentSpatialModulus (collisionMomentIndex i) h

theorem collisionSpatialModulus_tendsto_zero :
    Tendsto p.collisionSpatialModulus (𝓝 0) (𝓝 0) := by
  unfold collisionSpatialModulus
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun i _ => p.momentSpatialModulus_tendsto_zero (collisionMomentIndex i))

theorem dist_reconstructedMoments_le (x y : ℝ) :
    dist (p.reconstructedMoments x) (p.reconstructedMoments y) ≤
      p.collisionSpatialModulus (dist x y) := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ =>
    p.momentSpatialModulus_nonneg (collisionMomentIndex i) (dist x y)))).2
  intro i
  change |kineticMoment (collisionMomentIndex i) (p.reconstruct x) -
    kineticMoment (collisionMomentIndex i) (p.reconstruct y)| ≤ _
  apply (p.abs_reconstruct_moment_sub_le_modulus _ x y).trans
  rw [Real.dist_eq, ← p.momentSpatialModulus_abs]
  exact Finset.single_le_sum (fun j _ => p.momentSpatialModulus_nonneg (collisionMomentIndex j) _) (Finset.mem_univ i)

theorem uniformEquicontinuous_reconstructedMoments {ι : Type*}
    (q : ι → CompactMaxwellianPath n)
    (hρ : ∀ k, (q k).densityCeiling = p.densityCeiling)
    (hu : ∀ k, (q k).speedSquaredCeiling = p.speedSquaredCeiling)
    (hl : ∀ k, (q k).temperatureFloor = p.temperatureFloor)
    (ht : ∀ k, (q k).temperatureCeiling = p.temperatureCeiling) :
    UniformEquicontinuous (fun k => (q k).reconstructedMoments) := by
  apply Metric.uniformEquicontinuous_of_continuity_modulus p.collisionSpatialModulus
    p.collisionSpatialModulus_tendsto_zero
  intro x y k
  have hm : (q k).collisionSpatialModulus = p.collisionSpatialModulus := by
    funext h
    unfold collisionSpatialModulus
    simp only [(q k).momentSpatialModulus_eq_of_bounds (hρ k) (hu k) (hl k) (ht k)]
  simpa only [hm] using (q k).dist_reconstructedMoments_le x y

theorem continuous_reconstructedMoments : Continuous p.reconstructedMoments := by
  exact (p.uniformEquicontinuous_reconstructedMoments (fun _ : Unit => p)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).equicontinuous.continuous ()

def reconstructedMomentMap : C(ℝ, CollisionIndex n → ℝ) :=
  ⟨p.reconstructedMoments, p.continuous_reconstructedMoments⟩

/-- Common Gaussian range constants imply compactness in the topology of
uniform convergence on compact spatial sets. -/
theorem exists_reconstructedMoments_subsequence (q : ℕ → CompactMaxwellianPath n)
    (hρ : ∀ k, (q k).densityCeiling = p.densityCeiling)
    (hu : ∀ k, (q k).speedSquaredCeiling = p.speedSquaredCeiling)
    (hl : ∀ k, (q k).temperatureFloor = p.temperatureFloor)
    (ht : ∀ k, (q k).temperatureCeiling = p.temperatureCeiling) :
    ∃ g : C(ℝ, CollisionIndex n → ℝ), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (fun k => (q (φ k)).reconstructedMomentMap) atTop (𝓝 g) := by
  let f : ℕ → C(ℝ, CollisionIndex n → ℝ) := fun k => (q k).reconstructedMomentMap
  have heq := (p.uniformEquicontinuous_reconstructedMoments q hρ hu hl ht).equicontinuous
  have heq' : Equicontinuous (fun f : range f => (f.val : ℝ → CollisionIndex n → ℝ)) := by
    convert heq.comp (fun g : range f => g.property.choose) using 1
    funext g x
    exact congrArg (fun z : C(ℝ, CollisionIndex n → ℝ) => z x) g.property.choose_spec.symm
  let B : ℝ := ∑ i : CollisionIndex n,
    ∫ ξ, |momentWeight (collisionMomentIndex i) ξ| * p.envelope ξ ∂velocityMeasure n
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => integral_nonneg fun ξ => by
    positivity [p.envelope_pos ξ]
  have hb (k : ℕ) (x : ℝ) : ‖f k x‖ ≤ B := by
    apply (pi_norm_le_iff_of_nonneg hB).2
    intro i
    have henv : (q k).envelope = p.envelope := by
      funext ξ
      simp only [envelope, envelopeCoefficient, envelopeRate, hρ, hu, hl, ht]
    have hh := (q k).reconstruct_moment_bound (collisionMomentIndex i) x
    rw [henv] at hh
    apply hh.trans
    change _ ≤ ∑ j : CollisionIndex n, ∫ ξ, |momentWeight (collisionMomentIndex j) ξ| * p.envelope ξ ∂velocityMeasure n
    exact Finset.single_le_sum (f := fun j : CollisionIndex n =>
      ∫ ξ, |momentWeight (collisionMomentIndex j) ξ| * p.envelope ξ ∂velocityMeasure n)
      (fun j _ => integral_nonneg fun ξ => by positivity [p.envelope_pos ξ])
      (Finset.mem_univ i)
  have hemb : Topology.IsClosedEmbedding (ContinuousMap.toUniformOnFunIsCompact :
      C(ℝ, CollisionIndex n → ℝ) → _) := by
    refine ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, ?_⟩
    rw [ContinuousMap.range_toUniformOnFunIsCompact]
    exact UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith
  have hc : IsCompact (closure (range f)) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun g : C(ℝ, CollisionIndex n → ℝ) => (g : ℝ → CollisionIndex n → ℝ))
      (𝔖 := {K | IsCompact K}) (fun _ hK => hK)
      hemb
    · intro K _
      exact heq'.equicontinuousOn K
    · intro K hK x hx
      refine ⟨Metric.closedBall 0 B, isCompact_closedBall _ _, ?_⟩
      rintro g ⟨k, rfl⟩
      simpa only [Metric.mem_closedBall, dist_zero_right] using hb k x
  obtain ⟨g, _, φ, hφ, hg⟩ := hc.tendsto_subseq (fun k => subset_closure (mem_range_self k))
  exact ⟨g, φ, hφ, hg⟩

end CompactMaxwellianPath
end BGK

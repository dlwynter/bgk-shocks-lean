module

public import BGK.CompactParametrix

/-! # Gluing two endpoint inverses modulo proved compact errors -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGK

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem isCompactOperator_inverse_commutator (e : E ≃L[ℝ] E) (C : E →L[ℝ] E)
    (h : IsCompactOperator (C * e.toContinuousLinearMap - e.toContinuousLinearMap * C)) :
    IsCompactOperator (C * e.symm.toContinuousLinearMap - e.symm.toContinuousLinearMap * C) := by
  have hc := ((h.comp_clm e.symm.toContinuousLinearMap).clm_comp e.symm.toContinuousLinearMap).neg
  have he : -(e.symm.toContinuousLinearMap *
      (C * e.toContinuousLinearMap - e.toContinuousLinearMap * C) * e.symm.toContinuousLinearMap) =
      C * e.symm.toContinuousLinearMap - e.symm.toContinuousLinearMap * C := by
    apply ContinuousLinearMap.ext
    intro x
    change -(e.symm (C (e (e.symm x)) - e (C (e.symm x)))) = C (e.symm x) - e.symm (C x)
    rw [e.apply_symm_apply, map_sub, e.symm_apply_apply, neg_sub]
  change IsCompactOperator (-(e.symm.toContinuousLinearMap *
    (C * e.toContinuousLinearMap - e.toContinuousLinearMap * C) * e.symm.toContinuousLinearMap)) at hc
  rwa [he] at hc

theorem partition_inverse_compact_remainders (A C : E →L[ℝ] E) (e : E ≃L[ℝ] E)
    (hfreeze : IsCompactOperator ((A - e.toContinuousLinearMap) * C))
    (hA : IsCompactOperator (C * A - A * C))
    (he : IsCompactOperator (C * e.toContinuousLinearMap - e.toContinuousLinearMap * C)) :
    IsCompactOperator (C * e.symm.toContinuousLinearMap * A - C) ∧
      IsCompactOperator (A * (C * e.symm.toContinuousLinearMap) - C) := by
  let D := e.toContinuousLinearMap
  let B := e.symm.toContinuousLinearMap
  have hBD : B * D = 1 := by apply ContinuousLinearMap.ext; intro x; exact e.symm_apply_apply x
  have hDB : D * B = 1 := by apply ContinuousLinearMap.ext; intro x; exact e.apply_symm_apply x
  have hcomm := isCompactOperator_inverse_commutator e C he
  constructor
  · have hc := ((hcomm.comp_clm A).add (hA.clm_comp B)).add (hfreeze.clm_comp B)
    have hid : C * B * A - C = (C * B - B * C) * A + B * (C * A - A * C) + B * ((A - D) * C) := by
      simp only [sub_mul, mul_sub, mul_assoc]
      rw [← mul_assoc B D C, hBD, one_mul]
      abel
    change IsCompactOperator (C * B * A - C)
    rw [hid]
    exact hc
  · have hc := (hfreeze.comp_clm B).sub (he.comp_clm B)
    have hid : A * (C * B) - C = ((A - D) * C) * B - (C * D - D * C) * B := by
      simp only [sub_mul, mul_sub, mul_assoc]
      rw [hDB, mul_one]
      abel
    change IsCompactOperator (A * (C * B) - C)
    rw [hid]
    exact hc

/-- A two-sided parametrix is built from the endpoint inverses and a
partition of identity. All errors are compact; no inverse for `A` is assumed. -/
theorem isFredholm_of_partitioned_inverses (A Cm Cp : E →L[ℝ] E)
    (em ep : E ≃L[ℝ] E) (hpartition : Cm + Cp = 1)
    (hfm : IsCompactOperator ((A - em.toContinuousLinearMap) * Cm))
    (hfp : IsCompactOperator ((A - ep.toContinuousLinearMap) * Cp))
    (hAm : IsCompactOperator (Cm * A - A * Cm))
    (hAp : IsCompactOperator (Cp * A - A * Cp))
    (hem : IsCompactOperator (Cm * em.toContinuousLinearMap - em.toContinuousLinearMap * Cm))
    (hep : IsCompactOperator (Cp * ep.toContinuousLinearMap - ep.toContinuousLinearMap * Cp)) :
    A.IsFredholm := by
  let B := Cm * em.symm.toContinuousLinearMap + Cp * ep.symm.toContinuousLinearMap
  have hm := partition_inverse_compact_remainders A Cm em hfm hAm hem
  have hp := partition_inverse_compact_remainders A Cp ep hfp hAp hep
  have hL : IsCompactOperator (B * A - (1 : E →L[ℝ] E)) := by
    have hid : B * A - 1 = (Cm * em.symm.toContinuousLinearMap * A - Cm) +
        (Cp * ep.symm.toContinuousLinearMap * A - Cp) := by
      dsimp only [B]
      rw [add_mul, ← hpartition]
      abel
    rw [hid]
    exact hm.1.add hp.1
  have hR : IsCompactOperator (A * B - (1 : E →L[ℝ] E)) := by
    have hid : A * B - 1 = (A * (Cm * em.symm.toContinuousLinearMap) - Cm) +
        (A * (Cp * ep.symm.toContinuousLinearMap) - Cp) := by
      dsimp only [B]
      rw [mul_add, ← hpartition]
      abel
    rw [hid]
    exact hm.2.add hp.2
  apply isFredholm_of_compact_parametrix A B
  · have h := hL.neg
    change IsCompactOperator (-(B * A - (1 : E →L[ℝ] E))) at h
    rw [neg_sub] at h
    exact h
  · have h := hR.neg
    change IsCompactOperator (-(A * B - (1 : E →L[ℝ] E))) at h
    rw [neg_sub] at h
    exact h

end BGK

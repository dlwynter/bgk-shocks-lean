module

public import BGK.BGKStrongCrossing

/-! # Full strong-shock existence for the original BGK profile class

Actual compact Fredholm crossing supplies a physical moment zero. The
checked kinetic reconstruction gives the original admissible profile,
including positivity, the BGK characteristic identity, weighted continuity,
and both prescribed weighted endpoint limits.
-/

@[expose] public noncomputable section
namespace BGK

/-- Full-gas BGK shocks exist for every velocity dimension represented by
`Velocity n` and every real Mach number strictly greater than one. This has
exactly the unchanged original `BGK.LargeShockExistence` target type. -/
theorem largeShockExistence : LargeShockExistence := by
  intro n Ma hMa
  obtain ⟨w, hw, hzero⟩ := exists_physical_borderedBGK_zero n Ma hMa
  obtain ⟨hp, _⟩ := (borderedBGKMap_zero_iff hw).mp hzero
  exact ⟨(continuationSourcePath hw).reconstruct, hp.admissible hMa⟩

end BGK

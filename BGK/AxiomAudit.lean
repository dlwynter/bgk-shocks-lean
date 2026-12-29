module

import BGK
import Lean.Util.CollectAxioms

/-! Fail if any declaration in the BGK namespace uses an unapproved axiom.
The ordinary classical foundations of Mathlib are allowed. This audit checks
dependencies transitively, including those of conditional theorems. It does
not discharge a theorem's explicit hypotheses or prove the existence target.
-/

-- Check that the constructed theorem has exactly the original target type.
example : BGK.WeakShockExistence := BGK.weakShockExistence
example : BGK.WeakShockExistenceUniqueness := BGK.weakShockExistenceUniqueness
example : BGK.LargeShockExistence := BGK.largeShockExistence

-- The strong-compactness target has only the dimension and finite interval
-- hypotheses. Neither physical bounds nor uniform tails are assumptions.
example (n : ℕ) (Ma₀ Ma₁ : ℝ) (h₀ : 1 < Ma₀) (h₁ : Ma₀ ≤ Ma₁) :
    IsCompact (BGK.completePhasedBGKZeroSet n Ma₀ Ma₁) :=
  BGK.isCompact_completePhasedBGKZeroSet n h₀ h₁

example (n : ℕ) (Ma₀ Ma₁ : ℝ) (h₀ : 1 < Ma₀) (h₁ : Ma₀ ≤ Ma₁) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ BGK.completePhasedBGKZeroSet n Ma₀ Ma₁, ∀ x,
      Metric.closedBall (BGK.conservativeReference n z.1 x + z.2 x) ε ⊆
        BGK.conservativePhysicalDomain :=
  BGK.completePhasedBGKZeroSet_uniform_separation n h₀ h₁

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut declarationCount : Nat := 0
  for (name, _) in env.constants.toList do
    if (`BGK).isPrefixOf name then
      declarationCount := declarationCount + 1
      -- Imported theorems can have opaque/axiom-shaped interface entries in
      -- Lean's module system. collectAxioms uses their recorded transitive
      -- proof dependencies; a genuine added axiom includes itself in this list.
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError "{name} depends on unapproved axiom {axiomName}"
      logInfo m!"AUDIT {name}: {axioms}"
  if declarationCount == 0 then
    throwError "No BGK declarations were checked"
  for target in [``BGK.LargeShockExistence, ``BGK.WeakShockExistence,
      ``BGK.WeakShockExistenceUniqueness] do
    match env.find? target with
    | some (.defnInfo _) => pure ()
    | _ => throwError "{target} must be recorded as a proposition definition"
  logInfo m!"PASS: {declarationCount} declarations; only standard axioms."
  logInfo "WeakShockExistence, WeakShockExistenceUniqueness and LargeShockExistence are proved by BGK.weakShockExistence, BGK.weakShockExistenceUniqueness and BGK.largeShockExistence, with their exact original target types."

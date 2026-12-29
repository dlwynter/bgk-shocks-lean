# Large-amplitude shock profiles for the BGK equation

**Dominic Wynter** · Lean 4 formalization

For the energy-conserving gas BGK equation, the main theorem gives a planar shock profile for every velocity dimension $d \ge 1$ and every finite Mach number $M>1$. For each dimension, sufficiently weak shocks are unique up to translation. Uniqueness at arbitrary amplitude remains outside the scope of this result.

This is the earlier of two projects on kinetic shocks. The [hard-sphere Boltzmann formalization](https://github.com/dlwynter/boltzmann-shocks-lean) adapts parts of the Fredholm and continuation arguments developed here.

## The statements

Start with the [profile definition](BGK/Model.lean#L86), the [existence statement](BGK/Model.lean#L106) and the [proof](BGK/LargeShockExistence.lean#L19). In the Lean notation, `Velocity n` has $d=n+1$ coordinates. Coordinate zero is normal to the shock.

```lean
def LargeShockExistence : Prop :=
  ∀ (n : ℕ) (Ma : ℝ), 1 < Ma → ∃ f : ℝ → Velocity n → ℝ, AdmissibleProfile n Ma f
```

At each spatial point the distribution is nonnegative almost everywhere in velocity, with positive density and temperature. The characteristic identity holds for almost every velocity with nonzero normal component. The distribution varies continuously in the velocity $L^1$ norm with weight $(1+|v|)^2$ and converges in that norm to the prescribed Maxwellians at the two ends. No transverse symmetry or monotonicity is assumed.

The [weak-shock theorem](BGK/WeakShockUniqueness.lean#L139) quantifies over all admissible competitors. A single spatial translation gives equality almost everywhere in velocity at each spatial point. See the [translation relation and statement](BGK/MomentProblem.lean#L89).

The definitions of the two target propositions predate the proofs. Some comments in those source files describe that earlier stage. The following declarations in the current library supply the proofs.

```lean
import BGK

#check BGK.largeShockExistence
#check BGK.weakShockExistenceUniqueness
#print axioms BGK.largeShockExistence
#print axioms BGK.weakShockExistenceUniqueness
```

## How the proof works

1. **Start with weak shocks.** The [bordered linearization](BGK/WeakBorderedRegularity.lean) is invertible at the weak starting solutions. Its Fredholm index is zero throughout the continuation domain.
2. **Control the zero set.** [Compactness](BGK/PhasedZeroSetCompactness.lean#L93) applies to profiles with a fixed phase on closed, bounded Mach intervals above one.
3. **Continue to the target Mach number.** If there were no solution there, [finite-dimensional reduction and a regular-value argument](BGK/BGKCrossingPreparation.lean#L26) would give a compact one-dimensional level set with exactly one boundary point. The [parity argument](BGK/CompactIntervalParity.lean#L43) rules this out. The [crossing theorem](BGK/BGKStrongCrossing.lean#L22) gives a zero of the bordered moment map.
4. **Recover the distribution.** The [moment equation](BGK/BorderedMomentMap.lean#L102) and [kinetic reconstruction](BGK/LargeShockExistence.lean) yield an admissible profile with the required end states.

## Verification

The [toolchain](lean-toolchain) specifies Lean 4.36.0-rc1. The [Lake manifest](lake-manifest.json) fixes the Mathlib revision and the other dependencies. With [elan](https://lean-lang.org/install/), Bash and Python 3 installed, run the following from the repository root.

```sh
bash verify.sh --cache
```

The optional `--cache` flag retrieves compiled Mathlib dependencies. For the library alone, use `lake build BGK`. For a full check with dependencies already available, run `bash verify.sh`.

The [audit](BGK/AxiomAudit.lean) checks the types of the main results and the transitive axioms of declarations in the `BGK` namespace. It permits `propext`, `Classical.choice` and `Quot.sound`. The [negative tests](scripts/test_audit.py) inject an extra axiom and an admitted theorem into temporary copies. Both tests require the auditor to reject the modified copy.

The [archived development log](validation/full-strong-existence-audit.txt) records a successful build, an audit of 4,802 declarations and rejection of both negative probes. The [manual GitHub workflow](.github/workflows/verify.yml) provides a way to repeat the checks.

## Related work

[Paata Ivanisvili's repository](https://github.com/paatai/nazarov-problems) contains a separate AI-generated [proof](https://github.com/paatai/nazarov-problems/blob/main/problems/N183-existence-of-large-amplitude-boltzmann-shock-pro/problem.pdf), in commits dated 22 December 2026, of existence at every Mach number for BGK models with a general continuous collision frequency. The model here has collision frequency one. We learned of that work on 29 December 2026, after both Lean projects were complete. It uses finite systems and a Conley index argument. The proof here continues from weak shocks using Fredholm theory.

## Development and attribution

Dominic Wynter directed the project. AI tools contributed to the mathematical argument and generated Lean proofs under his guidance. AI tools also drafted the repository documentation. The axiom audit checks formal dependencies. Readers can assess the mathematical formulation directly in [Model.lean](BGK/Model.lean).

This project uses [Mathlib](https://github.com/leanprover-community/mathlib4) and 21 modules from Project Navi’s [formalization of Sard’s theorem](https://github.com/Project-Navi/takens-formalization). The [source notes](third_party/takens-sard/README.txt), [compatibility patch](third_party/takens-sard/lean-4.36-compatibility.patch) and [upstream licence](third_party/takens-sard/LICENSE) accompany those files.

See the [development history](HISTORY.md) for the connection with the Boltzmann project and [CITATION.cff](CITATION.cff) for citation details.

# Development history

## October 2026

The private BGK development culminated on 28 October in a proof of [`BGK.largeShockExistence`](BGK/LargeShockExistence.lean#L19). The original [audit output](validation/full-strong-existence-audit.txt) accompanies the Lean sources. This date refers to the private development.

The sources retain comments written at earlier stages of the project. In particular, [Model.lean](BGK/Model.lean) and [MomentProblem.lean](BGK/MomentProblem.lean) define the target propositions. The proofs are in [LargeShockExistence.lean](BGK/LargeShockExistence.lean) and [WeakShockUniqueness.lean](BGK/WeakShockUniqueness.lean).

## December 2026

The [hard-sphere Boltzmann project](https://github.com/dlwynter/boltzmann-shocks-lean) adapted parts of the BGK continuation argument. Three examples show how the two developments are related.

| Step | BGK source | Hard-sphere Boltzmann source |
| --- | --- | --- |
| Compact parametrix | [CompactParametrix](BGK/CompactParametrix.lean) | [CompactParametrix](https://github.com/dlwynter/boltzmann-shocks-lean/blob/main/Shock/Fredholm/CompactParametrix.lean) |
| Finite-dimensional reduction | [FredholmParameterReduction](BGK/FredholmParameterReduction.lean) | [FredholmParameterReduction](https://github.com/dlwynter/boltzmann-shocks-lean/blob/main/Shock/Fredholm/Continuation/FredholmParameterReduction.lean) |
| Boundary parity | [CompactIntervalParity](BGK/CompactIntervalParity.lean) | [CompactIntervalParity](https://github.com/dlwynter/boltzmann-shocks-lean/blob/main/Shock/Fredholm/Continuation/CompactIntervalParity.lean) |

Each project builds independently with its own Lean toolchain and Lake manifest.

## Source preparation

The initial repository preserves all 366 Lean files, the Lake configuration, the two original checking scripts, the final audit log and the third-party source notes from the completed BGK archive. The accompanying README, this history, citation metadata, verification wrapper and manual GitHub workflow were prepared for distribution. The development diary, earlier logs, automation scripts and working manuscript are omitted.

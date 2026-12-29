Vendored Sard/Moreira dependency closure (21 Lean source files).
Upstream: https://github.com/Project-Navi/takens-formalization
Exact revision: d05c1c0b20d916385059c8fbb9fd643bbaff0abf
Upstream toolchain: leanprover/lean4:v4.34.1
BGK toolchain: leanprover/lean4:v4.36.0-rc1
No Lake dependency version or lockfile change.
All 21 modules compiled against the pinned BGK Mathlib before integration.
Local compatibility changes are recorded in lean-4.36-compatibility.patch.
They make topology, coercions and implicit arguments explicit, without changing theorem statements.
License: Apache-2.0, LICENSE in this directory; individual copyrights in sources.
Imported mathematical dependencies will be checked transitively by the BGK standard-axiom audit.
Module declarations/public imports/exposed public sections added to all 21 files to permit importing from BGK module-system files; mathematical declarations unchanged.
Explicit public Mathlib imports and two private implementation imports of Implicit were required by Lean 4.36 module visibility. ImplicitFunctionData is constructed explicitly where its old definition body is hidden. Full integrated Sard target compiled with lake build TakensFormal.Sard.

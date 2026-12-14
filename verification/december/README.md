# Verification of Theorem 1

The comparison selects `LocallyRamsey.locally_ramsey_bounds` in
[Solution.lean](../../Solution.lean). Its independently written statement
and definitions are in [Challenge.lean](../../Challenge.lean).
The comparison uses the [root configuration](../../comparator.json).
The older logs outside this directory concern earlier results.

## Local results on 14 December 2026

The test started in a fresh project directory with no compiled project
modules. It reused the pinned dependencies and their compiled files.
Lean 4.35.0 ran on macOS with `LEAN_NUM_THREADS=2`. Times are elapsed
seconds on this machine. They exclude fetching and building dependencies.

| Check | Seconds | Result |
| --- | ---: | --- |
| [Clean build of Challenge and Solution](clean.log) | 96.64 | Passed |
| [Comparator with the root configuration](comparator.log) | 48.91 | Lean and NanoDa accepted |
| [Separate comparison with additional checkers](independent.log) | 57.24 | Lean, con-ron, con-leche and NanoDa accepted |
| [Additional build of the corollaries](clean-cor.log) | 8.24 | Passed |

Both comparisons used `--inadvisably-no-sandbox` locally because the
Linux sandbox is unavailable on macOS. This accounts for the warning at
the start of each log. These are local checks. They do not establish a
Palomar registration. The clean build also reports the intentional hole
in Challenge and four deprecation warnings from the earlier minimax proof.

## Reproducing the checks

From the repository root on Linux with the sandbox available, run

```bash
lake exe cache get
lake build +Challenge:olean +Solution:olean
lake comparator --config comparator.json
lake build +Consequences:olean
```

The optional [second configuration](independent.json) adds external
checkers for a local test. It requires `con-ron`, `con-leche` and
`nanoda_bin` on the search path.

```bash
lake comparator --config verification/december/independent.json
```

To reproduce the [axiom audit](axioms.log), run

```bash
lake env lean --stdin <<'LEAN'
import Solution
#check LocallyRamsey.locally_ramsey_bounds
#print LocallyRamsey.IsLocallyRamsey
#print LocallyRamsey.threshold
#print LocallyRamsey.target
#print axioms LocallyRamsey.Short.distribution_lemma
#print axioms LocallyRamsey.Short.Large.finite_lower
#print axioms LocallyRamsey.Short.upper
#print axioms LocallyRamsey.locally_ramsey_bounds
LEAN
lake env lean --stdin <<'LEAN'
import Consequences
#check LocallyRamsey.faster_than_every_power
#check LocallyRamsey.erdos
#check LocallyRamsey.alon_sudakov
#print axioms LocallyRamsey.faster_than_every_power
#print axioms LocallyRamsey.erdos
#print axioms LocallyRamsey.alon_sudakov
LEAN
```

[Source hashes](source-sha256.txt) cover the Lean files imported by these
checks, the two checked statements, the build configuration, the pinned
toolchain and manifest, and the root Comparator configuration.

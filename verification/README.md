# Reproducing the checks

Run the scripts from the Lake project root with the pinned Lean 4.37.1
toolchain. The scripts use Bash and make temporary workspaces, removing
them on exit. Set `TMPDIR` to an absolute path on a volume with several
GiB free if necessary. Run the scripts one at a time. All proof checkers
come with this Lean distribution.

## 1. Compare 23 statements

```sh
verification/compare.sh
```

This comparison requires Linux, an unprivileged user and working
bubblewrap. The script runs `lake comparator --paranoid` with its sandbox
in a fresh copy without any prebuilt project objects. It adds two
temporary Lake targets. These targets are absent from ordinary builds.

Read the [challenge](Challenge.lean.in) and [target list](comparator.json).
The only project imports of the challenge are the following.

* [Index/Statement.lean](../Index/Statement.lean) defines the table problem,
  including the order of quantifiers in tree acceptance. It imports Std.
* [Cost/Token.lean](../Cost/Token.lean) declares the symbols of the formula
  code and derives decidable equality. It uses only Lean's implicit prelude.
  Sharing this datatype avoids module-specific auxiliary names generated
  by the deriving mechanism.

The challenge fixes the tape model, encodings, syntax, semantics, block
orders and arithmetic classes. The eight functions left open implement
table tests, constructions and lists. Warnings about `sorry` are expected
**only** for their bodies and the 23 requested proofs in the challenge.
[Solution](Solution.lean.in) imports only project results and never
imports the challenge. For the two partial synthesis functions it derives
separate failure and success implications from the original match
expressions. It also expands the code of the list of minimal intervals.
These formulations avoid comparing generated matchers or auxiliary
definitions over unknown implementations.

Comparator checks the targets and their dependencies against this formal
specification, allowing the eight implementations to vary. It checks
the solution with Lean's default and paranoid kernels, lean4lean, nanoda,
con-leche and con-ron. The permitted axioms are `propext`, `Quot.sound`
and `Classical.choice`. The challenge was written with access to the
development. This test assumes the trusted specification and imports,
Lake configuration and toolchain. It cannot determine whether a statement
captures the intended mathematics.

## 2. Replay the broader development

```sh
verification/replay.sh
```

A separate clean build covers Index, Machines and Cost. The script runs
both axiom inventories, the smoke tests and both compiler IR diagnostics,
then builds the Index shared library. It checks that every library source
has an object. A temporary module importing Index, Cost and all the
Pilot modules is replayed with `leanchecker --fresh`.

The last step exports the distinct declarations explicitly requested by
`#print axioms` in Check, CostCheck and the top-level Pilot sources,
together with their dependencies. It runs `lake check --paranoid` on
that export. This covers more results than the comparison, without
specifying alternative statements for them. The IR traversals check for
unexpected runtime dependencies. They do not prove compiler correctness.

## 3. Negative control

```sh
lake build Index Machines Cost
verification/control.sh
```

This optional diagnostic requires Python 3 and uses the existing build.
It exports the solution once and checks the original challenge with the
ordinary Comparator. Then it changes the size test in a disposable copy
of the challenge to exclude an injection of size `b+2` instead of `b+1`.
The script succeeds only if the comparison now fails at the generated
body of `Cost.Syntax.Formula.eval`. The error printed just before
`Negative control passed.` is intentional. The exports include the kernel
primitives required by this version of Lake. This diagnostic is separate
from the clean sandboxed comparison.

# Verification report · 26 December 2026

The audit compared the mathematical statements in the [paper](paper/joint.pdf)
with the definitions and theorem statements in the Lean sources. It also
tested the build, replayed proof terms and compared a selected set of main
results against a separate formal specification. The [proof map](MAP.md)
records the correspondence, including differences of construction.

## Statement review

Four separate readings covered the index and shared results with
Appendices A and C, the hardness constructions, the decidable prefix and
projection results, and Appendix B. Two further readings checked the
shared lifting and routing arguments and the presentation of the cost
results. Reviewers relied on kernel checking for the Lean proofs.
These readings were performed by AI agents with access to the project.

The review found no discrepancy affecting a numbered conclusion. It led
to explicit qualifications on the scope of the three-block result, the
arity of the strictness witnesses, the priority counts in routing, the
formula length used to compute a cap and the last path quantifier of the
fixed safety construction. See §§13–14.

The informal identification of the tape model with ordinary
computability uses the following simulations. A Pilot instruction is
a finite Turing operation. Conversely, moving left and marking increments
a unary register. Popping decrements it with saturation, and the blank
test detects zero. Two registers per simulated tape suffice for the
two stacks on either side of the scanned symbol, which is held in finite
control. Use nonzero digits below a fixed base, with the nearest symbol
least significant. Push uses multiplication by the base and addition.
Pop uses division with remainder, reading blank on the empty stack.
Unit transfers through scratch registers and finite-control residues
implement these operations. Copies made with a restoring register
preserve the input. The output register is returned in unary.

## Mechanical checks

The following checks passed on Linux with Lean 4.37.1.
[Instructions and scripts](verification/README.md) reproduce them.

| Check | Coverage |
| --- | --- |
| Clean Lake build | All 565 library modules, including 24 top-level Pilot modules. The Index shared library compiled and linked. |
| Axioms, evaluations and compiler IR | Both statement inventories, 30 small guards and both IR traversals passed. The traversals reached 921 and 2,876 declarations respectively, with only the listed external primitives. |
| Fresh kernel | A single temporary import of the entire library was replayed from an empty environment. |
| Broad export | All six checkers accepted the dependencies of 431 distinct named roots, including the 226 entries in CostCheck. The only reported axioms were `propext`, `Quot.sound` and `Classical.choice`. |
| Sandboxed Comparator | All six checkers accepted the [23 statements](verification/comparator.json) with eight open implementation bodies. The targets cover index, separation, synthesis, minimal intervals, their machine interfaces, the domain solver and the general arithmetical and prefix classifications. |
| Negative control | The ordinary Comparator accepted the unchanged specification and rejected the altered size bound with the same solution export. |

The only intentional proof and implementation placeholders are in the
[challenge template](verification/Challenge.lean.in), outside the development.
The [solution template](verification/Solution.lean.in) imports no challenge.
Both use the same tree problem statement and the formula token datatype.
The comparison is a regression test for the reviewed specification.
Interpreting the specification still requires reading the definitions.

## Limits

The complexity proofs in §7 remain on paper. The audit did not
independently verify all cited external theorems, the Lean toolchain,
machine code, or hardware. It did not run the full algorithms on
large instances. The proof checks concern the formal statements.
They do not certify every intermediate claim in the manuscript or
identify the numerical bounds of different implementations.

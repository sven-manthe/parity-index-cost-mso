# The nondeterministic parity index and cost monadic logic on infinite trees

[Read the paper](paper/joint.pdf) · [Single-file TeX source](paper/joint.tex) · [Proof map](MAP.md) · [Verification report](AUDIT.md)

The paper gives a decision and synthesis procedure for separation by
nondeterministic parity tree automata of a prescribed index. This includes
the computation of all minimal indices. It also establishes the arithmetic
complexity of finite value, domination and equivalence in Cost-MSO on the
full binary tree. For finite value of sentences, the two alternating
orders of four monadic blocks have different decidability status.

## Build the formalization

With Elan on PATH, run the following from this directory. The toolchain
is Lean 4.37.1. There are no external Lean packages.

```sh
lake build Index Machines Cost
lake env lean Check.lean
lake env lean CostCheck.lean
```

The default `lake build` includes Index and Machines. Request Cost
explicitly for the logic and regular-domain results. To read the public
interfaces, start with [tree acceptance](Index/Statement.lean),
[formula semantics](Cost/FixedDecision.lean) and
[computability](Cost/MachineHierarchy.lean). The [proof map](MAP.md)
locates the statements and explains the conventions.

For a separate clean replay, a sandboxed Comparator comparison and a
negative control, follow the [verification instructions](verification/README.md).
The full decision procedures have large worst-case bounds. The small
[examples](Smoke.lean) test individual components.

## Build the paper

Run pdfLaTeX in the paper directory until references stabilize, for example
with a TeX Live installation providing showkeys, Latin Modern, microtype,
the AMS packages, booktabs, fancyhdr, hyperref and TikZ.

```sh
cd paper
pdflatex -halt-on-error joint.tex
pdflatex -halt-on-error joint.tex
pdflatex -halt-on-error joint.tex
```

The bibliography and figures are included in the source.

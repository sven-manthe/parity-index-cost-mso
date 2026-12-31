# From the paper to Lean

Numbering refers to the [paper](paper/joint.pdf). The tables point to
entry points. Several entries use a chain of results or a different
intermediate construction. See §14 for numerical conventions.

## Main problems

* **Separation and index.** [Statement](Index/Statement.lean) fixes the
  ordered full binary tree, a common finite alphabet and max-even parity.
  A run assigns states to all nodes before any branch is selected. The
  inclusive interval is `[lo, lo + width]`. It constrains every output
  state. There is no disjointness promise and no size limit on a competing
  automaton. [Minimal](Index/Minimal.lean) normalizes the lower endpoint
  modulo two.
* **Cost-MSO.** [Syntax](Cost/Syntax.lean) gives ordinary MSO on Boolean
  tracks, with singleton tracks for individuals. [Formula.eval](Cost/FixedDecision.lean)
  allows positive size atoms with a common natural cap. At cap `b` the
  size test excludes an injection of `b+1` indices into the set.
  [Finite](Cost/HardSyntax.lean) takes the cap outside the sentence.
  [Comparison](Cost/PilotComparison.lean) uses, for each right-hand cap,
  one left-hand cap for all assignments. Equivalence is mutual domination.
* **Block orders.** In [InOrder](Cost/BlockOrder.lean), true denotes an
  existential block and false a universal one. Blocks may be empty.
  The [matrix](Cost/Blocks.lean) may contain ordinary predicates with
  their own quantifiers. [Formula words](Cost/PilotSyntax.lean) include
  these predicates. The cap bound in the decidable order depends on
  the whole token count.
* **Machines.** [Pilot](Pilot.lean) defines the deterministic unary
  tape model and [MachineHierarchy](Cost/MachineHierarchy.lean) the
  classes and reductions. [PilotMachines](PilotMachines.lean) promises
  correct output on valid table inputs. In contrast, the formula
  problems are sets of natural numbers excluding malformed codes.
  The [safety-table decoder](Cost/ProjectionDomainCode.lean) is total.

| Paper | Formal entry points |
| --- | --- |
| 1 · Separation | [Tables](Index/Tables.lean) · `separation_iff`, `separate_spec`. [PilotMachines](PilotMachines.lean) gives decision and synthesis machines. |
| 2 · Index | [Tables](Index/Tables.lean) · `index_iff`, `reindex_spec`. [Minimal](Index/Minimal.lean) constructs the normalized minima and witnesses. [PilotMinimal](PilotMinimal.lean) computes the list of intervals. |
| 3 · Completeness | [PilotComplete](Cost/PilotComplete.lean) · `finite_complete`. [PilotPair](Cost/PilotPair.lean) · `domination_complete`, `equivalence_complete`. [PilotClosure](Cost/PilotClosure.lean) · `undecidable`. For fixed matrices on varying safety domains see [SafetySentence](Cost/SafetySentence.lean) · `literal_complete`. |
| 4 · Quantifier order | [PilotDecision](Cost/PilotDecision.lean) · `four_blocks`, `three_blocks`. [PilotComplete](Cost/PilotComplete.lean) · `fragment_complete`, `longer_complete`. |
| 5 · Memory | [Streams](Index/Payment/Streams.lean), [Charge](Index/Payment/Charge.lean), [FixedTwo](Index/Payment/FixedTwo.lean). Addresses are visible, updates see edges, the accumulated charge is hidden. |
| 6 · Common witnesses | [Witnesses](Index/Witnesses.lean), [Generator](Index/Limit/Generator.lean), [Graph](Index/Limit/Graph.lean). One tree per size bound simultaneously excludes all eligible candidates. |

## Proof components

| Paper | Formal entry points |
| --- | --- |
| 7 · Product bound | [Separation](Index/Separation.lean), [Pump](Index/Pump.lean). The three-block reduction and synthesis are in [SepSentence](Cost/SepSentence.lean) and [SepReduction](Cost/SepReduction.lean). |
| 8 · Simultaneous spoiling | [Optimized](Index/Optimized.lean) and [Assembly](Index/Assembly.lean) use Appendix C. See also 17. |
| 9 and Appendix A · Word conversion | [Word](Index/Sharp/Word.lean), [Common](Index/Common.lean), [Thresholds](Index/Thresholds.lean). The reverse bound is the one in §14. |
| 10 · Lifting | [Lift](Index/Lift.lean), [TreeCost](Index/TreeCost.lean), [Convert](Cost/Convert.lean). The formal proofs apply the construction in concrete settings. The general formulation is on paper. |
| 11 · Regular constraint | [Active](Index/Limit/Active.lean), [Decide](Index/Limit/Decide.lean). The monitor uses sets of symbols. |
| 12–14 · Routing | [Interval](Index/Interval.lean), [Contacts](Index/Contacts.lean), [Routing](Cost/Routing.lean). See the palette qualification below. |
| 15–17 · Conversion and counters | [Convert](Cost/Convert.lean), [Counter](Cost/Counter.lean), [Spoil](Cost/Spoil.lean), [Polynomial](Cost/Polynomial.lean). [Alternating](Cost/Alternating.lean) uses finite disjunctive normal form. |
| 18–19 · Complexity | Paper only. The proof of termination and the machine constructions do not certify these complexity bounds. |
| 20–21 · Response tables | [Table](Cost/Table.lean) · `simultaneous`, `plain_iff`, `marked_iff`. [GenericSentence](Cost/GenericSentence.lean) gives the scoped sentence at each cap. |
| 22–24 · Rows and computations | [Width](Cost/Width.lean), [MachineWindow](Cost/MachineWindow.lean), [MachineScan](Cost/MachineScan.lean), [Reduction](Cost/Reduction.lean) and [MachineComplete](Cost/MachineComplete.lean). |
| 25 · Five sets | [MachineFOCompile](Cost/MachineFOCompile.lean) and [MachineTwoNames](Cost/MachineTwoNames.lean) give the first-order context and its two name variants. |
| 26–27 · Final universal block | [Last](Cost/Last.lean), [PrefixSparse](Cost/PrefixSparse.lean), [PrefixDense](Cost/PrefixDense.lean), [PrefixLast](Cost/PrefixLast.lean), [Four](Cost/Four.lean). |
| 28 · Finite values and regular supersets | [PrefixSome](Cost/PrefixSome.lean), [Limited](Cost/Limited.lean), [HullExample](Cost/HullExample.lean). |
| 29–30 · Projection and strictness | [PilotProjection](Cost/PilotProjection.lean), [ProjectionConclusion](Cost/ProjectionConclusion.lean), [PrefixStrict](Cost/PrefixStrict.lean), [AlternatingSeparation](Cost/AlternatingSeparation.lean). |
| §13 · Open formulas | [Reverse](Cost/Reverse.lean), [PrefixClasses](Cost/PrefixClasses.lean), [LimitedDecision](Cost/LimitedDecision.lean), [LimitedCodeComplete](Cost/LimitedCodeComplete.lean). |
| 31 · Domains | [DomainDecision](Cost/DomainDecision.lean) · `classification`. [DomainTables](Cost/DomainTables.lean) · `domainTest_iff`, `domainSolve_yes`, `domainSolve_no`. |
| 32 · Width | [DomainDecision](Cost/DomainDecision.lean) · `width_criterion` and [DomainWidthUpper](Cost/DomainWidthUpper.lean). |
| 33 · Context substitution | [DomainCoding](Cost/DomainCoding.lean) brings together the word and padded tree constructions. |
| 34–36 · Factor games | [Assembly](Index/Assembly.lean), [Block](Index/Block.lean), [FreshPath](Index/FreshPath.lean). |

## Details relevant to the correspondence

* The general multi-rank construction in Lean allows padding the
  priorities from zero, counting even unused places. The paper also
  gives bounds in terms of just the specified even priorities. In
  Appendix C the separate implementation counts the even target colors
  of the actual interval and uses target-independent reply lists.
* The safety sentence exposes a path set alongside the counted set in
  the final existential block. Only the latter is counted. Quantifying
  the path inside the fixed ordinary predicate gives the display in
  Theorem 3 at each cap. The five-set claim uses a single source context
  compiled under both choices of variable name. Scoping alone would
  not force those two variants to agree.
* The projection proof uses the cut invariant on a bounded accepting
  run with high checks throughout. The finite-prefix observation in
  the paper follows from the same internal-boundary argument in
  Appendix A. Class identities on free inputs preserve arity. The
  strict inclusions have witnesses at some finite arity.
* The domain test concerns **every regular sublanguage**, with exact
  recognition on the whole space. Success compiles an intersection.
  Failure constructs an obstruction by terminating enumeration. It
  can differ from the particular language used to prove existence.
  No separate machine implementation is claimed for Appendix B.

import Index
import Lean.Util.CollectAxioms
import Lean.Elab.Command

#print axioms Index.Round.interval
#print axioms Index.Round.sample_second
#print axioms Index.Round.interval_strict
#print axioms Index.Round.stabilize
#print axioms Index.Round.raw_safe
#print axioms Index.Round.routed_safe
#print axioms Index.Factor.bounds_spec
#print axioms Index.Factor.incompatible
#print axioms Index.Factor.Safe.splice
#print axioms Index.Block.Factors.emissions
#print axioms Index.Block.Emissions.factors
#print axioms Index.Block.factor_safe_of_no_overflow
#print axioms Index.Block.belowTop_iff
#print axioms Index.Block.stream_safe
#print axioms Index.Round.StreamSafe.no_overflow
#print axioms Index.Round.main_stable
#print axioms Index.Round.ClosedRules.dichotomy
#print axioms Index.Selection.Arena.Track.stable
#print axioms Index.Selection.Arena.routing
#print axioms Index.Payment.sharp_round_bound
#print axioms Index.Payment.Register.step_correct
#print axioms Index.Payment.round_lower_bound
#print axioms Index.Payment.round_memory_tradeoff
#print axioms Index.Ranks.fixed
#print axioms Index.Ranks.enters
#print axioms Index.Factor.Optimized.polynomial
#print axioms Index.Factor.Optimized.effective
#print axioms Index.Block.first_flag
#print axioms Index.Selection.play_tail
#print axioms Index.Selection.last_initialization
#print axioms Index.HitGame.monotone
#print axioms Index.HitGame.hit_reply
#print axioms Index.HitGame.no_terminal

#print axioms Index.HitGame.ranked_origin
#print axioms Index.Factor.Odd.optimized
#print axioms Index.HitGame.Section.no_win
#print axioms Index.HitGame.Section.Tables.reject_path
#print axioms Index.Selection.Arena.selector_spec
#print axioms Index.Selection.Layout.decode
#print axioms Index.HitGame.Replay.spoils
#print axioms Index.HitGame.Section.Network.spoils
#print axioms Index.Factor.Optimized.even_assembly
#print axioms Index.Factor.Optimized.section_spoiling
#print axioms Index.Factor.Optimized.works
#print axioms Index.Factor.Optimized.simultaneous_rows
#print axioms Index.Factor.Optimized.decoration
#print axioms Index.Factor.Optimized.simultaneous
#print axioms Index.Factor.Greedy.safe_iff_checks
#print axioms Index.Factor.Greedy.check_iff
#print axioms Index.Factor.Greedy.states_length
#print axioms Index.Factor.Word.mem_symbols
#print axioms Index.Factor.Word.legal_iff
#print axioms Index.Factor.Word.cheap_iff
#print axioms Index.Factor.Word.search_iff
#print axioms Index.Factor.Cost.bounded_iff
#print axioms Index.Factor.Cost.lifted_iff
#print axioms Index.Factor.Labeling.iff_win
#print axioms Index.Factor.Labeling.source_accepts
#print axioms Index.Factor.Labeling.fixed_cap

#check Index.Factor.Optimized.works
#check Index.Factor.Optimized.simultaneous_rows
#check Index.Factor.Cost.lifted_iff
-- Separate unused bound from the original manuscript.
#check Index.Factor.ExplicitSpoiling

-- Decision and synthesis.
#print axioms Index.Aut.exists_guided
#print axioms Index.Aut.no_odd_even_cycle
#print axioms Index.Aut.pumping
#print axioms Index.Aut.guide_bound
#print axioms Index.Aut.of_win
#print axioms Index.Aut.win_of_runs
#print axioms Index.Factor.cap_iff
#print axioms Index.Factor.cap_inside
#print axioms Index.Factor.Word.machine_iff
#print axioms Index.Emitter.compile_iff
#print axioms Index.Factor.Word.tester_iff
#print axioms Index.Factor.Word.translated_spec
#print axioms Index.liftTree_high
#print axioms Index.guard_test
#print axioms Index.Factor.bounded_iff
#print axioms Index.subset_iff
#print axioms Index.Complement.reduction
#print axioms Index.BWord.tabulate_low
#print axioms Index.SWord.preimage_hd
#print axioms Index.STree.tabulate_iff
#print axioms Index.Algorithms.separation_iff
#print axioms Index.Algorithms.separate_spec
#print axioms Index.Algorithms.index_iff
#print axioms Index.Algorithms.reindex_spec
#print axioms Index.odd_singleton
#print axioms Index.even_singleton
#print axioms Index.overlap
#check Index.Algorithms.decideSeparation
#check Index.Algorithms.decideIndex
#check Index.Algorithms.separation_iff
#check Index.Algorithms.index_iff
#check Index.Algorithms.separate_spec
#check Index.Algorithms.reindex_spec

#print axioms Index.Sharp.model
#print axioms Index.Sharp.Engine.cascade_correct
#print axioms Index.Sharp.Model.correct
#print axioms Index.Sharp.words
#check Index.Sharp.words.correct

#print axioms Index.Pair.Game.solved
#print axioms Index.Guide.determinizer
#print axioms Index.guidableComplement
#check Index.guidableComplement.guides
#check Index.guidableComplement.correct

#print axioms Index.Pair.FiniteGame.policy
#print axioms Index.Limit.solver
#print axioms Index.Limit.trees
#print axioms Index.Algorithms.decideIndex
#print axioms Index.Algorithms.decideSeparation
#print axioms Index.Algorithms.separate
#print axioms Index.Algorithms.reindex
#check Index.Limit.trees.correct

#check Index.Table.index_iff
#check Index.Table.separation_iff
#check Index.Table.reindex_spec
#check Index.Table.separate_spec
#print axioms Index.Table.index_iff
#print axioms Index.Table.separation_iff
#print axioms Index.Table.reindex_spec
#print axioms Index.Table.separate_spec
#print axioms Index.Table.indexTest
#print axioms Index.Table.separationTest
#print axioms Index.Table.reindex
#print axioms Index.Table.separate

#check Index.Table.reindex_size
#check Index.Table.separate_size
#print axioms Index.Table.reindex_size
#print axioms Index.Table.separate_size
#print axioms Index.Complement.direct_iff
#print axioms Index.Factor.wins_at
#print axioms Index.Limit.tree_bound
#print axioms Index.Sharp.word_bound

#print axioms Index.Complement.reduction_on
#print axioms Index.Sharp.word_exclusion
#print axioms Index.Factor.cap_at
#print axioms Index.Limit.regular_witness
#print axioms Index.common_witness

#print axioms Index.Payment.Binary.memory_on_trees
#print axioms Index.Payment.Binary.simple_memory_on_trees
#print axioms Index.Payment.Binary.winner_iff
#print axioms Index.Payment.Binary.Reached.public

#print axioms Index.Payment.Binary.charge_suffices
#print axioms Index.Payment.Binary.optimal_peak
#print axioms Index.Payment.Binary.no_tradeoff

#print axioms Index.Table.minimalIndices
#print axioms Index.Table.minimalAutomata
#print axioms Index.Table.minimalIndices_iff
#print axioms Index.Table.minimalAutomata_sound
#print axioms Index.Table.minimalAutomata_iff
#print axioms Index.Table.refutations
#print axioms Index.Domain.Schema.marked_paths
#print axioms Index.Domain.Schema.finite_forks
#print axioms Index.Domain.Input.reachable_iff
#print axioms Index.Domain.Input.evenReturn_iff
#print axioms Index.Domain.Input.noDouble_iff
#print axioms Index.Domain.Input.noMixed_iff
#print axioms Index.Domain.Input.marked_paths
#print axioms Index.Domain.Input.finite_forks
#print axioms Index.Domain.Input.below
#print axioms Index.Domain.fork_bound
#print axioms Index.Table.refutations_spec
#print axioms Index.Limit.Graph.rank_iff_components
#print axioms Index.Limit.Generator.bounds
#print axioms Index.Limit.witnesses
#print axioms Index.Payment.Fixed.transfer
#print axioms Index.Payment.Fixed.sharp
#print axioms Index.Payment.Fixed.no_tradeoff
#print axioms Index.Payment.FixedTwo.recolor
#print axioms Index.Payment.FixedTwo.sharp
#print axioms Index.Payment.FixedTwo.no_tradeoff

-- Fail the check on any further dependency of a public operation or proof.
open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``Index.Table.minimalIndices,
                ``Index.Table.minimalAutomata,
                ``Index.Table.minimalIndices_iff,
                ``Index.Table.minimalAutomata_sound,
                ``Index.Table.minimalAutomata_iff,
                ``Index.Table.refutations,
                ``Index.Domain.Schema.marked_paths,
                ``Index.Domain.Schema.finite_forks,
                ``Index.Domain.Input.reachable_iff,
                ``Index.Domain.Input.evenReturn_iff,
                ``Index.Domain.Input.noDouble_iff,
                ``Index.Domain.Input.noMixed_iff,
                ``Index.Domain.Input.marked_paths,
                ``Index.Domain.Input.finite_forks,
                ``Index.Domain.Input.below,
                ``Index.Domain.fork_bound,
                ``Index.Table.refutations_spec,
                ``Index.Limit.Graph.rank_iff_components,
                ``Index.Limit.Generator.bounds,
                ``Index.Limit.witnesses,
                ``Index.Payment.Fixed.transfer,
                ``Index.Payment.Fixed.sharp,
                ``Index.Payment.Fixed.no_tradeoff,
                ``Index.Payment.FixedTwo.recolor,
                ``Index.Payment.FixedTwo.sharp,
                ``Index.Payment.FixedTwo.no_tradeoff,
                ``Index.Payment.Binary.charge_suffices,
                ``Index.Payment.Binary.optimal_peak,
                ``Index.Payment.Binary.no_tradeoff,
                ``Index.Payment.Binary.memory_on_trees,
                ``Index.Payment.Binary.simple_memory_on_trees,
                ``Index.Payment.Binary.winner_iff,
                ``Index.Payment.Binary.Reached.public,
                ``Index.Complement.reduction_on,
                ``Index.Sharp.word_exclusion,
                ``Index.Factor.cap_at,
                ``Index.Limit.regular_witness,
                ``Index.common_witness,
                ``Index.Payment.sharp_round_bound,
                ``Index.Payment.Register.step_correct,
                ``Index.Payment.round_memory_tradeoff,
                ``Index.Selection.Arena.routing,
                ``Index.Table.indexTest, ``Index.Table.index_iff,
                ``Index.Table.separationTest, ``Index.Table.separation_iff,
                ``Index.Table.reindex, ``Index.Table.reindex_spec,
                ``Index.Table.separate, ``Index.Table.separate_spec,
                ``Index.Table.separatorSize, ``Index.Table.separate_size,
                ``Index.Table.reindexSize, ``Index.Table.reindex_size] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

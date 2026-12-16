module

import all MainResults
import all RankedGap
import all RankedGap.Obstruction
import all RankedGap.ModNine
import all RankedGap.ModTen
import all RankedGap.DecimalSwitching
import all RankedGap.ParityPacking
import all RankedGap.OrbitRecords
import all MergerProofs
import all ResiduePressure
import all MergerProofs.Runs
import all MergerProofs.Construction
import all MergerProofs.ProgressionCriterion
import all MergerProofs.Coverage
import all MergerProofs.ExactClocks
import all MergerProofs.ClockSufficiency
import all MergerProofs.ClockEmbedding
import all MergerProofs.ClockCounts
import all MergerProofs.OddFibres
import all MergerProofs.FlatSources
import all MergerProofs.InverseCapacity
import all MergerProofs.TernaryPruning
import all MergerProofs.SignedFrontier
import all MergerProofs.OpeningStabilization
import all MergerProofs.ClockLowerEnvelope
import all MergerProofs.CriticalClockDensity
import all MergerProofs.DyadicOrbitCount
import all MergerProofs.InverseDepthEntropy
import all MergerProofs.InverseHeightScales
import all MergerProofs.InverseWindowImprovement
import all MergerProofs.InverseCostPacking
import all MergerProofs.FiniteDeadline
import all MergerProofs.FlatDepths
import all MergerProofs.PrimeAtClock
import all MergerProofs.PrimeCofactors
import all ResiduePressure.Deadline
import all ResiduePressure.SmallerRoot
import all MergerProofs.InverseTree
import all MergerProofs.InversePaths
import all MergerProofs.LinearCoefficient
import all MergerProofs.Lift
import all MergerProofs.LowerBound
import all MergerProofs.Orbit
import all ResiduePressure.LogGrowth
import all ResiduePressure.ParityThreshold
import all ResiduePressure.Frequency
import all ResiduePressure.Targets
import all ResiduePressure.ParityWords
import all ResiduePressure.RunCounts
import all ResiduePressure.SharpPressure
import all ResiduePressure.PathPotential
import all ResiduePressure.WindowPotential
import all ResiduePressure.EvenWindows
import all ResiduePressure.WindowBounds
import all ResiduePressure.EvenRunWeights
import all ResiduePressure.WindowFrequency
import all ResiduePressure.GrowingDepths
import all ResiduePressure.ValuationWindows
import all ResiduePressure.RecordDepth
import all AffineMeetings.InverseGenerators
import all AffineMeetings.AffineMeetingClocks
import all AffineMeetings.AffineClockClassification
import all AffineMeetings.CheckpointMeetingClocks
import all AffineMeetings.ComponentCheckpoints
import all MergerProofs.InverseWordResidues
import all MergerProofs.InversePrecision
import all MergerProofs.InverseResidueCounts
import all ResiduePressure.TransferPacking
import Lean.Util.CollectAxioms

/-! Check every theorem and axiom defined in a supplement module, including private ones. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  if env.header.moduleNames.any (`CollatzProofs |>.isPrefixOf ·) then
    throwError "The supplement imported the full research project."
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut used : Array Name := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless owner == `MainResults || (`RankedGap |>.isPrefixOf owner) || (`MergerProofs |>.isPrefixOf owner) ||
        (`ResiduePressure |>.isPrefixOf owner) || (`AffineMeetings |>.isPrefixOf owner) do continue
    match info with
    | .thmInfo _ | .axiomInfo _ =>
      let axioms ← Lean.collectAxioms name
      if axioms.contains name then throwError "Custom axiom {name} in {owner}"
      for ax in axioms do
        unless allowed.contains ax do throwError "Unexpected axiom {ax} in {name}"
        unless used.contains ax do used := used.push ax
      count := count + 1
    | _ => pure ()
  if count == 0 then throwError "No supplement theorems found."
  logInfo m!"Audited {count} local declarations. Axiom union: {used}"

#print axioms Collatz.odd_step_growing_prefix
#print axioms Collatz.RankedGap.ModNine.sharp_first_entry
#print axioms Collatz.RankedGap.ModNine.sharp_family
#print axioms Collatz.CheckpointInverseTree.checkpoint_merger_theorem
#print axioms Collatz.CheckpointInverseTree.merger_error_bound
#print axioms Collatz.CheckpointInverseTree.uniform_coefficient_iff
#print axioms Collatz.CheckpointDepthBarrier.checkpoint_log_delay
#print axioms Collatz.CheckpointDepthBarrier.fixed_slack_bounds_valuation
#print axioms Collatz.ResiduePressure.parity_bound_of_avoids
#print axioms Collatz.ResiduePressure.descent_or_entry
#print axioms Collatz.ResiduePressure.reaches_one_of_avoids

#print axioms Collatz.CheckpointInverseTree.sharp_checkpoint_merger_theorem
#print axioms Collatz.CheckpointInverseTree.paired_progression_of_merger
#print axioms Collatz.CheckpointInverseTree.progression_iff_minExcess_le
#print axioms Collatz.CheckpointInverseTree.minExcess_antitone
#print axioms Collatz.CheckpointInverseTree.worstExcess_eq_depth_two
#print axioms Collatz.CheckpointInverseTree.prime_clocks_iff_depth_two
#print axioms Collatz.CheckpointInverseTree.sufficient_visitors_at_clock
#print axioms Collatz.CheckpointInverseTree.minExcess_two_one
#print axioms Collatz.CheckpointInverseTree.merger_1275_1007_progression
#print axioms Collatz.CheckpointInverseTree.convergence_iff_on_1007
#print axioms Collatz.CheckpointInverseTree.target_clock_iff_minExcess_le
#print axioms Collatz.CheckpointInverseTree.target_clocks_iff_depth_two
#print axioms Collatz.InverseCostPacking.near_critical_depth_count
#print axioms Collatz.InverseCostPacking.eventual_depth_two_merger_overhead
#print axioms Collatz.InverseCostPacking.optimal_coefficient_eq_first_crossings
#print axioms Collatz.CheckpointInverseTree.merger_starts_periodic
#print axioms Collatz.CheckpointInverseTree.finite_window_iff_targets
#print axioms Collatz.CheckpointInverseTree.targets_at_every_excess_from_depth_two
#print axioms Collatz.CheckpointInverseTree.MergerProgression.smaller_roots_sufficient
#print axioms Collatz.CheckpointInverseTree.target_uniform_coefficient_iff
#print axioms Collatz.CheckpointInverseTree.least_common_target_excess
#print axioms Collatz.CheckpointInverseTree.merger_1275_power_family
#print axioms Collatz.CheckpointInverseTree.merger_progression_at_clock
#print axioms Collatz.CheckpointInverseTree.positive_progression_at_clock
#print axioms Collatz.CheckpointInverseTree.prime_cofactors_at_clock
#print axioms Collatz.CheckpointInverseTree.prime_uniform_coefficient_iff
#print axioms Collatz.CheckpointInverseTree.depth_two_lower
#print axioms Collatz.CheckpointInverseTree.no_depth_two_merger_below_minimum
#print axioms Collatz.CheckpointInverseTree.prime_mergers_at_every_excess_from_depth_two
#print axioms Collatz.CheckpointInverseTree.prime_clocks_of_depth_two_bound
#print axioms Collatz.CheckpointSubtwo.sharp_extended_checkpoint_deadline
#print axioms Collatz.CheckpointSubtwo.checkpoint_deadline_24309
#print axioms Collatz.CheckpointInverseTree.optimal_coefficient_eq_flat_density
#print axioms Collatz.CheckpointInverseTree.coefficient_lt_two_iff_flat_density
#print axioms Collatz.CheckpointInverseTree.uniform_margin_of_coefficient_lt_two
#print axioms Collatz.CheckpointInverseTree.sub_two_of_block_budget
#print axioms Collatz.ResiduePressure.reduction_deadline_iff
#print axioms Collatz.ResiduePressure.least_counterexample_checkpoint_sharp
#print axioms Collatz.ParityFrequency.drop_iff
#print axioms Collatz.ParityFrequency.deep_frequency_of_sparse_twenty
#print axioms Collatz.ResiduePressure.depth_target_deadline_iff
#print axioms Collatz.ResiduePressure.depth_target_equality_family
#print axioms Collatz.ResiduePressure.depth_target_pressure
#print axioms Collatz.ResiduePressure.depth_target_progression
#print axioms Collatz.ResiduePressure.depth_target_liminf
#print axioms Collatz.ResiduePressure.depth_target_weighted_liminf
#print axioms Collatz.ResiduePressure.least_counterexample_depth_target
#print axioms Collatz.ResiduePressure.least_height_at_depth
#print axioms Collatz.ParityShift.orbit_bound_iff_finite
#print axioms Collatz.ResiduePressure.singleton_pressure_frontier
#print axioms Collatz.ResiduePressure.window_pressure_iff
#print axioms Collatz.ResiduePressure.EvenRunWeights.counts_iff
#print axioms Collatz.ResiduePressure.even_window_weighted_liminf
#print axioms Collatz.ResiduePressure.even_window_sparse_liminf
#print axioms Collatz.RankedGap.Certificate.first_entry_geometric
#print axioms Collatz.RankedGap.no_finite_rank_of_nested_paths
#print axioms Collatz.ContractingBlocks.q10_sharper_first_entry
#print axioms Collatz.ContractingBlocks.q10LowerFamily_strictMono
#print axioms Collatz.ContractingBlocks.q10_lower_first_entry
#print axioms Collatz.ContractingBlocks.q10_no_finite_rank
#print axioms Collatz.DecimalSwitching.decimal_balance
#print axioms Collatz.DecimalSwitching.quarter_log_bound
#print axioms Collatz.DecimalSwitching.quarter_liminf
#print axioms Collatz.DecimalSwitching.escaping_decimal_liminf
#print axioms Collatz.DecimalSwitching.loss_at_decimal_floor
#print axioms Collatz.ParityPacking.block_entropy
#print axioms Collatz.ParityPacking.decimal_block_entropy
#print axioms Collatz.ParityPacking.escaping_records
#print axioms Collatz.ParityPacking.records_at_decimal_floor
#print axioms Collatz.GrowingValuationDepths.pack_multiple
#print axioms Collatz.GrowingValuationDepths.moving_frequency
#print axioms Collatz.GrowingValuationDepths.adaptive_prefix
#print axioms Collatz.GrowingValuationDepths.adaptive_frequency
#print axioms Collatz.GrowingValuationDepths.superpolynomial_of_sparse_exits
#print axioms Collatz.GrowingValuationDepths.logarithmic_depth_record
#print axioms Collatz.GrowingValuationDepths.balanced_record_of_visits
#print axioms Collatz.ValuationWindowPacking.finite_odd_lower
#print axioms Collatz.ValuationWindowPacking.record_or_moving_visits
#print axioms Collatz.ValuationWindowPacking.depth_visits_with_deficit
#print axioms Collatz.ValuationWindowPacking.loglog_depth_visits
#print axioms Collatz.ValuationWindowPacking.growing_depth_at_entropy_floor
#print axioms Collatz.ValuationWindowPacking.balanced_benchmark_improves

#print axioms Collatz.CheckpointInverseTree.OpeningStabilization.minimum_constant_from_six_mul
#print axioms Collatz.CheckpointInverseTree.CriticalClockDensity.minimum_gap_upper_banach_density_zero
#print axioms Collatz.CheckpointInverseTree.CriticalClockDensity.bounded_openings_eventually
#print axioms Collatz.CheckpointInverseTree.checkpoint_itineraries_iff_feasible
#print axioms Collatz.CheckpointInverseTree.convergence_iff_on_checkpoint_itineraries
#print axioms Collatz.InverseDepthEntropy.first_failure_sqrt
#print axioms Collatz.TransferPacking.checkpoint_visit_bound
#print axioms Collatz.AffineMeetings.CheckpointMeetingClocks.collatz_iff_test_starts
#print axioms Collatz.CheckpointInverseTree.InversePrecision.exact_word_precision
#print axioms Collatz.CheckpointInverseTree.InversePrecision.exact_precision
#print axioms Collatz.CheckpointInverseTree.InverseResidueCounts.mem_endpointResidues
#print axioms Collatz.CheckpointInverseTree.InverseResidueCounts.endpoint_count_bounds
#print axioms Collatz.CheckpointInverseTree.InverseResidueCounts.collision_bound
#print axioms Collatz.CheckpointInverseTree.InverseResidueCounts.sparse_budget_limit
#print axioms Collatz.AffineMeetings.ComponentCheckpoints.minimum_visits_test_set
#print axioms Collatz.AffineMeetings.ComponentCheckpoints.test_set_meets_each_component

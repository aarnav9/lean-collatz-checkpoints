#!/bin/sh
# Run from the checkout root with the pinned Lean toolchain and dependencies.
set -eu

lake build
check_dir=$(mktemp -d)
trap 'rm -rf "$check_dir"' 0
trap 'exit 1' HUP INT TERM

lake env leanexport MainResults -- \
  Collatz.CheckpointInverseTree.sharp_checkpoint_merger_theorem \
  Collatz.CheckpointInverseTree.optimal_coefficient_eq_flat_density \
  Collatz.CheckpointInverseTree.coefficient_lt_two_iff_flat_density \
  Collatz.CheckpointInverseTree.uniform_margin_of_coefficient_lt_two \
  Collatz.CheckpointInverseTree.uniform_coefficient_of_depth_multiples \
  Collatz.CheckpointInverseTree.sub_two_of_block_budget \
  Collatz.CheckpointInverseTree.positive_progression_at_clock \
  Collatz.CheckpointInverseTree.prime_cofactors_at_clock \
  Collatz.CheckpointInverseTree.no_depth_two_merger_below_minimum \
  Collatz.CheckpointInverseTree.prime_mergers_at_every_excess_from_depth_two \
  Collatz.CheckpointInverseTree.prime_clocks_of_depth_two_bound \
  Collatz.CheckpointInverseTree.prime_uniform_coefficient_iff \
  Collatz.CheckpointInverseTree.merger_1275_1007 \
  Collatz.CheckpointInverseTree.no_smaller_merger_for_27 \
  Collatz.odd_step_growing_prefix \
  Collatz.RankedGap.ModNine.sharp_first_entry \
  Collatz.RankedGap.ModNine.sharp_family \
  Collatz.RankedGap.Certificate.first_entry_geometric \
  Collatz.RankedGap.no_finite_rank_of_nested_paths \
  Collatz.ContractingBlocks.q10_sharper_first_entry \
  Collatz.ContractingBlocks.q10LowerFamily_strictMono \
  Collatz.ContractingBlocks.q10_lower_first_entry \
  Collatz.ContractingBlocks.q10_no_finite_rank \
  Collatz.DecimalSwitching.decimal_balance \
  Collatz.DecimalSwitching.quarter_log_bound \
  Collatz.DecimalSwitching.quarter_liminf \
  Collatz.DecimalSwitching.escaping_decimal_liminf \
  Collatz.DecimalSwitching.loss_at_decimal_floor \
  Collatz.ParityPacking.block_entropy \
  Collatz.ParityPacking.decimal_block_entropy \
  Collatz.ParityPacking.escaping_records \
  Collatz.ParityPacking.records_at_decimal_floor \
  Collatz.ResiduePressure.depth_target_deadline_iff \
  Collatz.ResiduePressure.depth_target_equality_family \
  Collatz.ResiduePressure.depth_target_progression \
  Collatz.ResiduePressure.depth_target_pressure \
  Collatz.ResiduePressure.depth_target_liminf \
  Collatz.ResiduePressure.depth_target_weighted_liminf \
  Collatz.ParityShift.orbit_bound_iff_finite \
  Collatz.ResiduePressure.singleton_pressure_frontier \
  Collatz.ResiduePressure.uniform_pressure_iff \
  Collatz.ResiduePressure.window_pressure_iff \
  Collatz.ResiduePressure.EvenRunWeights.counts_iff \
  Collatz.ResiduePressure.even_window_weighted_liminf \
  Collatz.ResiduePressure.even_window_sparse_liminf \
  Collatz.ResiduePressure.least_counterexample_depth_target > "$check_dir/papers.ndjson"

lake env leanexport MainResults -- \
  Collatz.CheckpointInverseTree.merger_starts_periodic \
  Collatz.CheckpointInverseTree.finite_window_iff_targets \
  Collatz.CheckpointInverseTree.MergerProgression.common_tails \
  Collatz.CheckpointInverseTree.MergerProgression.uniform_halving_window \
  Collatz.CheckpointInverseTree.MergerProgression.smaller_roots_sufficient \
  Collatz.CheckpointInverseTree.convergence_iff_outside_merger_starts \
  Collatz.CheckpointInverseTree.targets_at_every_excess_from_depth_two \
  Collatz.CheckpointInverseTree.target_uniform_coefficient_iff \
  Collatz.CheckpointInverseTree.least_common_target_excess \
  Collatz.CheckpointInverseTree.paired_progression_of_merger \
  Collatz.CheckpointInverseTree.progression_iff_minExcess_le \
  Collatz.CheckpointInverseTree.minExcess_antitone \
  Collatz.CheckpointInverseTree.worstExcess_eq_depth_two \
  Collatz.CheckpointInverseTree.prime_clocks_iff_depth_two \
  Collatz.CheckpointInverseTree.sufficient_visitors_at_clock \
  Collatz.CheckpointInverseTree.minExcess_two_one \
  Collatz.CheckpointInverseTree.merger_1275_1007_progression \
  Collatz.CheckpointInverseTree.convergence_iff_on_1007 \
  Collatz.CheckpointInverseTree.target_clock_iff_minExcess_le \
  Collatz.CheckpointInverseTree.target_clocks_iff_depth_two \
  Collatz.InverseCostPacking.near_critical_depth_count \
  Collatz.InverseCostPacking.eventual_depth_two_merger_overhead \
  Collatz.InverseCostPacking.optimal_coefficient_eq_first_crossings \
  Collatz.CheckpointInverseTree.OpeningStabilization.exact_clock_iff_at_shorter_opening \
  Collatz.CheckpointInverseTree.OpeningStabilization.minimum_constant_from_six_mul \
  Collatz.CheckpointInverseTree.CriticalClockDensity.minimum_gap_upper_banach_density_zero \
  Collatz.CheckpointInverseTree.CriticalClockDensity.bounded_openings_eventually \
  Collatz.CheckpointInverseTree.checkpoint_itineraries_iff_feasible \
  Collatz.CheckpointInverseTree.convergence_iff_on_checkpoint_itineraries \
  Collatz.InverseDepthEntropy.first_failure_sqrt \
  Collatz.InverseHeightScales.coefficient_eq_exact_first_start_rate \
  Collatz.InverseWindowImprovement.shortcut_saving \
  Collatz.InverseWindowImprovement.larger_window_gain \
  Collatz.InverseWindowImprovement.strict_coefficient_of_transferred_means \
  Collatz.AffineMeetings.CheckpointMeetingClocks.checkpoint_clock_bounds \
  Collatz.AffineMeetings.CheckpointMeetingClocks.collatz_iff_test_starts \
  Collatz.CheckpointInverseTree.InversePrecision.exact_word_precision \
  Collatz.CheckpointInverseTree.InversePrecision.exact_precision \
  Collatz.CheckpointInverseTree.InverseResidueCounts.mem_endpointResidues \
  Collatz.CheckpointInverseTree.InverseResidueCounts.endpoint_count_bounds \
  Collatz.CheckpointInverseTree.InverseResidueCounts.collision_bound \
  Collatz.CheckpointInverseTree.InverseResidueCounts.sparse_budget_limit \
  Collatz.AffineMeetings.ComponentCheckpoints.minimum_visits_test_set \
  Collatz.AffineMeetings.ComponentCheckpoints.test_set_meets_each_component \
  Collatz.CheckpointInverseTree.merger_1275_power_family > "$check_dir/coverage.ndjson"

lake env leanexport MainResults -- \
  Collatz.GrowingValuationDepths.pack_multiple \
  Collatz.GrowingValuationDepths.moving_frequency \
  Collatz.GrowingValuationDepths.adaptive_prefix \
  Collatz.GrowingValuationDepths.adaptive_frequency \
  Collatz.GrowingValuationDepths.superpolynomial_of_sparse_exits \
  Collatz.GrowingValuationDepths.logarithmic_depth_record \
  Collatz.GrowingValuationDepths.balanced_record_of_visits \
  Collatz.ValuationWindowPacking.finite_odd_lower \
  Collatz.ValuationWindowPacking.record_or_moving_visits \
  Collatz.ValuationWindowPacking.depth_visits_with_deficit \
  Collatz.ValuationWindowPacking.loglog_depth_visits \
  Collatz.ValuationWindowPacking.growing_depth_at_entropy_floor \
  Collatz.TransferPacking.checkpoint_visit_bound \
  Collatz.ValuationWindowPacking.balanced_benchmark_improves > "$check_dir/growing.ndjson"

lake env leanexport MergerProofs.FiniteDeadline -- \
  Collatz.CheckpointSubtwo.sharp_extended_checkpoint_deadline \
  Collatz.CheckpointSubtwo.checkpoint_deadline_24309 > "$check_dir/finite.ndjson"

for group in papers coverage growing finite; do
  cat > "$check_dir/$group.json" <<EOF
{
  "export_file_path": "$check_dir/$group.ndjson",
  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true, "string_extension": true,
  "num_threads": 2, "pp_to_stdout": true, "print_success_message": true
}
EOF
  lake env nanoda_bin "$check_dir/$group.json"
done

for group in papers coverage growing; do
  lake env con-ron --verified --jobs=2 "$check_dir/$group.ndjson"
  lake env lean4lean --import "$check_dir/$group.ndjson"
done
# The two finite witnesses use large definitional reductions.
lake env lean4lean --config:recDepth=300000 --config:whnf=2000000 \
  --config:whnfEager=2000000 --config:lazyDelta=2000000 --import "$check_dir/finite.ndjson"

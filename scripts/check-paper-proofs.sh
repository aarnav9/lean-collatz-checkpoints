#!/bin/sh
# Run from the checkout root with the pinned Lean toolchain and dependencies.
set -eu

lake build
check_dir=$(mktemp -d)
trap 'rm -rf "$check_dir"' 0
trap 'exit 1' HUP INT TERM

lake env leanexport MainResults -- \
  Collatz.CheckpointInverseTree.sharp_checkpoint_merger_theorem \
  Collatz.CheckpointInverseTree.positive_progression_at_clock \
  Collatz.CheckpointInverseTree.prime_cofactors_at_clock \
  Collatz.CheckpointInverseTree.no_depth_two_merger_below_minimum \
  Collatz.CheckpointInverseTree.prime_mergers_at_every_excess_from_depth_two \
  Collatz.CheckpointInverseTree.prime_clocks_of_depth_two_bound \
  Collatz.CheckpointInverseTree.prime_uniform_coefficient_iff \
  Collatz.CheckpointInverseTree.merger_1275_1007 \
  Collatz.CheckpointInverseTree.no_smaller_merger_for_27 \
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
  Collatz.ValuationWindowPacking.balanced_benchmark_improves > "$check_dir/growing.ndjson"

lake env leanexport MainResults -- \
  Collatz.CheckpointSubtwo.sharp_extended_checkpoint_deadline > "$check_dir/finite.ndjson"

for group in papers growing finite; do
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

for group in papers growing; do
  lake env con-ron --verified --jobs=2 "$check_dir/$group.ndjson"
  lake env lean4lean --import "$check_dir/$group.ndjson"
done
# The original 20,063-step proof uses one large definitional reduction.
lake env lean4lean --config:recDepth=300000 --config:whnf=2000000 \
  --config:whnfEager=2000000 --config:lazyDelta=2000000 --import "$check_dir/finite.ndjson"

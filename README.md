# Collatz checkpoints

This repository formalizes descent, residue visits, and trajectory mergers for the
shortcut Collatz map in Lean 4. An even `x` maps to `x / 2` and an odd `x` maps to
`(3x + 1) / 2`.

## Main Results

- Choose any nonempty family of pairs `(a,b)` with `a ≥ 1` and `b ≥ 3`.
  A value `y` belongs to the target union if `2^a · 3^b ∣ y + 1` for some pair.
  Let `d` be the smallest `a + b`. From every `x > 1` the orbit drops below
  `x`, reaches `20 (mod 27)`, or enters the union within `d + 1` steps.
  A single arithmetic progression of starts attains the deadline for every
  family with the same `d`.
- If an orbit tends to infinity and visits `20 (mod 27)` with frequency zero,
  then its lower visit frequency in every fixed nonempty target union is at least
  `2 log(2) / log(3) − 1 ≈ 0.26186`. The frequency bound allows any nonnegative exponents.
- Any target set with a ranked-gap certificate of rank at most `R` is reached
  from every positive `x`. The first visit takes at most
  `(1 + α + ⋯ + α^(R−1)) log₂(x+1)` steps with `α = log₂(3)`.
  A rank-zero certificate gives immediate entry.
- Every positive `x` reaches a number ending in `1`, `3`, or `9` within
  `(4 / log₂(16/3)) log₂(x) + 6` steps. This target admits no finite
  ranked-gap certificate. An increasing family first enters at `11` and
  gives the lower coefficient `12 / (12 − log₂(3))`.
- Fix a ternary depth `v ≥ 1`. For each opening depth `r ≥ 2`, minimize the
  smaller start’s merger time minus `r` over pairs of starts. The largest of
  these minima is `γ H(v) + O(1)`, where `γ = log(3) / log(3/2)` and `H(v)`
  is the fewest even steps on a path to `1` with `v` odd steps.

The exact statements and their proofs are linked in [MainResults.lean](lean/MainResults.lean).

## Papers

- *Sharp deadlines and visit frequencies for Collatz valuation targets*. [PDF](papers/parity-pressure/main.pdf) · [LaTeX source](papers/parity-pressure/main.tex) · [Notes on equal depths](papers/parity-pressure.md)
- [Checkpoint mergers in the shortcut Collatz map](papers/checkpoint-mergers.md) gives the two-sided merger bound, arithmetic progressions of starts, and the prime-cofactor theorem.
- *How many stages does a Collatz first visit take?* is a companion manuscript on ranked first entry. The public build checks the general ranked bound, the nested-path obstruction, and both modulo-10 first-entry estimates. The manuscript identifies the proofs of its other results. [PDF](papers/ranked-first-entry/ranked_first_entry.pdf) · [LaTeX source](papers/ranked-first-entry/ranked_first_entry.tex)

## Paper and Lean statements

| Manuscript statement | Checked proof |
| --- | --- |
| Sharp deadlines, Theorem 2.1 | [Least uniform deadline](lean/ResiduePressure/Targets.lean#L95) · [Equality conditions](lean/ResiduePressure/Targets.lean#L34) · [Arithmetic progression](lean/ResiduePressure/Targets.lean#L67) |
| Sharp deadlines, Lemma 2.2 | [Opening four steps](lean/ResiduePressure/Deadline.lean#L65) · [Two-step exit](lean/ResiduePressure/Deadline.lean#L88) |
| Sharp deadlines, Theorem 3.1 | [Finite count](lean/ResiduePressure/Targets.lean#L122) · [Conditional lower frequency](lean/ResiduePressure/Targets.lean#L188) · [Weighted bound on every escaping orbit](lean/ResiduePressure/Targets.lean#L199) |
| Sharp deadlines, Corollary 4.1 | [Height at any visit](lean/ResiduePressure/SmallerRoot.lean#L98) · [Checkpoint by the deadline](lean/ResiduePressure/Targets.lean#L151) |
| How many stages, Definition 2.1 and Theorem 2.2 | [Certificate assumptions](lean/RankedGap.lean#L64) · [First visit to the target](lean/RankedGap.lean#L153) |
| How many stages, Theorem 8.1 | [All-input upper bound](lean/RankedGap/ModTen.lean#L147) · [Increasing inverse family](lean/RankedGap/ModTen.lean#L308) · [First visits and lower bound](lean/RankedGap/ModTen.lean#L337) |
| How many stages, Theorem 8.2 | [Obstruction for any target with nested avoiding paths](lean/RankedGap/Obstruction.lean#L27) |
| How many stages, Corollary 8.3 | [No finite rank for the decimal target](lean/RankedGap/ModTen.lean#L356) |

## Dependencies

The project uses Lean 4.36.0 and mathlib v4.36.0. [Mathlib](https://github.com/leanprover-community/mathlib4) · [Dependency lock](lake-manifest.json)

## Verification

With Elan installed, run the following commands. [Elan installation](https://github.com/leanprover/elan#installation)

```sh
git clone https://github.com/aarnav9/lean-collatz-checkpoints.git
cd lean-collatz-checkpoints
lake exe cache get
lake build
```

The default build checks the theorem statements and audits the local proofs,
including private lemmas. It permits the standard axioms `propext`,
`Classical.choice`, and `Quot.sound`. [Axiom audit](lean/Audit.lean) · [GitHub Actions](https://github.com/aarnav9/lean-collatz-checkpoints/actions/workflows/lean.yml)

<details>
<summary>Independent kernel checks for the ranked first-entry results</summary>

From the repository root after `lake build`, export the ranked bound, the
general obstruction, and the four modulo-10 results with their dependencies.
The pinned Lean distribution includes both checkers.

```sh
q10_dir=$(mktemp -d)
lake env leanexport MainResults -- \
  Collatz.RankedGap.Certificate.first_entry_geometric \
  Collatz.RankedGap.no_finite_rank_of_nested_paths \
  Collatz.ContractingBlocks.q10_sharper_first_entry \
  Collatz.ContractingBlocks.q10LowerFamily_strictMono \
  Collatz.ContractingBlocks.q10_lower_first_entry \
  Collatz.ContractingBlocks.q10_no_finite_rank > "$q10_dir/q10.ndjson"
lake env con-ron --verified --jobs=2 "$q10_dir/q10.ndjson"
cat > "$q10_dir/nanoda.json" <<EOF
{
  "export_file_path": "$q10_dir/q10.ndjson",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true, "string_extension": true, "num_threads": 2,
  "pp_to_stdout": true, "print_success_message": true
}
EOF
lake env nanoda_bin "$q10_dir/nanoda.json"
```

</details>

<details>
<summary>Proof size by result</summary>

Each row counts a module and all its local imports, including comments and
blank lines. The full package has **3,917 lines across 24 Lean files**, including
the formal statements and the audit. The rows share imports.

| Result | Lean module | Local files | Lines |
| --- | --- | ---: | ---: |
| Valuation-target families and their visit frequencies | `ResiduePressure.Targets` | 8 | 1,438 |
| First entry from a ranked-gap certificate | `RankedGap` | 2 | 358 |
| Obstruction from nested inverse paths | `RankedGap.Obstruction` | 3 | 430 |
| Modulo-10 bounds and impossibility of finite rank | `RankedGap.ModTen` | 4 | 819 |
| Equal-depth deadline and matching lower family | `ResiduePressure.Deadline` | 2 | 431 |
| Height restriction on a least counterexample | `ResiduePressure.SmallerRoot` | 3 | 575 |
| Exact finite descent and return tests | `ResiduePressure.ParityThreshold` | 4 | 566 |
| Frequency restriction on an escaping orbit | `ResiduePressure.Frequency` | 7 | 1,206 |
| Merger progression at every eligible clock | `MergerProofs.Construction` | 4 | 898 |
| Prime cofactors in a prescribed class | `MergerProofs.PrimeAtClock` | 5 | 943 |
| Finite merger deadline through depth 14,802 | `MergerProofs.FiniteDeadline` | 5 | 1,010 |
| Two-sided merger bound and limiting coefficient | `MergerProofs.InverseTree` | 8 | 1,724 |
| Uniform slopes under the prime restriction | `MergerProofs.PrimeCofactors` | 10 | 1,806 |

</details>

## Credits

Aarnav Devulapalli, with AI assistance from DeepSeek V4.1 Flash and GPT-6.2 Astra. [Citation](CITATION.cff)

# Collatz checkpoints

Two papers study the shortcut Collatz map in one Lean 4 project. One step
halves an even input and sends an odd input $x$ to $(3x+1)/2$. Both papers
start from the observation that an odd step removes one factor of two from
$x+1$ and adds one factor of three.
[Formal statements](lean/MainResults.lean) · [Build instructions](#verification)

<a name="main-results"></a>
<a name="paper-and-lean-statements"></a>

## Papers

### Main paper

**Sharp deadlines and visit frequencies for Collatz valuation targets** · [Read the PDF](papers/parity-pressure/main.pdf) · [LaTeX](papers/parity-pressure/main.tex) · [Theorems in Lean](papers/parity-pressure/README.md#theorems-in-lean)

Choose any nonempty family of pairs $(a,b)$ with $a\ge 1$ and $b\ge 3$. A value
$y$ meets a target condition when $2^a3^b\mid y+1$ for some pair in the
family. If $d$ is the least $a+b$, every start $x>1$ drops below $x$, visits
$20\pmod{27}$, or meets a target condition within **$d+1$ steps**. One
arithmetic progression of starts attains this deadline for every family
with the same $d$.

Counting visits to the same checkpoints gives a frequency bound. If an orbit
tends to infinity and visits $20\pmod{27}$ with frequency zero, its lower
visit frequency in each fixed target union is at least
$2\log 2/\log 3-1\approx 0.26186$. This frequency bound allows any
nonempty family of nonnegative exponent pairs.

### Companion paper

**How many stages does a Collatz first visit take?** · [Read the PDF](papers/ranked-first-entry/ranked_first_entry.pdf) · [LaTeX](papers/ranked-first-entry/ranked_first_entry.tex) · [Theorems in Lean](papers/ranked-first-entry/README.md#theorems-in-lean)

Here the clock runs until the orbit enters the target. A ranked-gap
certificate with at most $R$ stages bounds the first visit from every positive
$x$ by $(\sum_{j=0}^{R-1}(\log_2 3)^j)\log_2(x+1)$. The decimal endings
$1,3,9$ give a target with a logarithmic first-visit bound that admits no such
certificate at any finite rank. Section 8 proves this using a nested family
of inverse paths.

## Related merger results

For a ternary depth $v\ge 1$, let $H(v)$ be the fewest even steps on a path
to $1$ with exactly $v$ odd steps. At each opening depth $r\ge2$, minimize
the smaller start's merger time minus $r$ over pairs with the prescribed
depths. The largest of these minima over $r$ is
$(\log 3/\log(3/2))H(v)+O(1)$, uniformly in $v$.
[Checkpoint mergers](papers/checkpoint-mergers.md)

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
<summary>Independent kernel checks for both papers</summary>

From the repository root after `lake build`, export the valuation deadline,
its equality family, the visit counts and the least-counterexample corollary,
together with the ranked bound, obstruction, and modulo-10 results. Each proof
export includes its dependencies. The pinned Lean distribution supplies both checkers.

```sh
collatz_check_dir=$(mktemp -d)
lake env leanexport MainResults -- \
  Collatz.ResiduePressure.depth_target_deadline_iff \
  Collatz.ResiduePressure.depth_target_equality_family \
  Collatz.ResiduePressure.depth_target_progression \
  Collatz.ResiduePressure.depth_target_pressure \
  Collatz.ResiduePressure.depth_target_liminf \
  Collatz.ResiduePressure.depth_target_weighted_liminf \
  Collatz.ResiduePressure.least_counterexample_depth_target \
  Collatz.RankedGap.Certificate.first_entry_geometric \
  Collatz.RankedGap.no_finite_rank_of_nested_paths \
  Collatz.ContractingBlocks.q10_sharper_first_entry \
  Collatz.ContractingBlocks.q10LowerFamily_strictMono \
  Collatz.ContractingBlocks.q10_lower_first_entry \
  Collatz.ContractingBlocks.q10_no_finite_rank > "$collatz_check_dir/papers.ndjson"
lake env con-ron --verified --jobs=2 "$collatz_check_dir/papers.ndjson"
cat > "$collatz_check_dir/nanoda.json" <<EOF
{
  "export_file_path": "$collatz_check_dir/papers.ndjson",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true, "string_extension": true, "num_threads": 2,
  "pp_to_stdout": true, "print_success_message": true
}
EOF
lake env nanoda_bin "$collatz_check_dir/nanoda.json"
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

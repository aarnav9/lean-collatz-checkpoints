# Collatz checkpoints

This repository formalizes descent, residue visits, and trajectory mergers for the
shortcut Collatz map in Lean 4. An even `x` maps to `x / 2` and an odd `x` maps to
`(3x + 1) / 2`.

## Main Results

- For every `k ≥ 3` and `x > 1`, the orbit reaches a value `y` with
  `y < x`, `y ≡ 20 (mod 27)`, or `y ≡ −1 (mod 6^k)` within `2k + 1` steps.
  This deadline is sharp for every `k`.
- If an orbit tends to infinity and visits `20 (mod 27)` with frequency zero,
  then for every fixed `k ≥ 3` its lower visit frequency at `−1 (mod 6^k)`
  is at least `2 log(2) / log(3) − 1 ≈ 0.26186`.
- Fix a ternary depth `v ≥ 1`. For each opening depth `r ≥ 2`, minimize the
  smaller start’s merger time minus `r` over pairs of starts. The largest of
  these minima is `γ H(v) + O(1)`, where `γ = log(3) / log(3/2)` and `H(v)`
  is the fewest even steps on a path to `1` with `v` odd steps.

The exact statements and their proofs are linked in [MainResults.lean](lean/MainResults.lean).

## Papers

- [Parity pressure and descent modulo 27](papers/parity-pressure.md) gives the sharp deadline, an equality case at every depth, and the frequency theorem.
- [Checkpoint mergers in the shortcut Collatz map](papers/checkpoint-mergers.md) gives the two-sided merger bound, arithmetic progressions of starts, and the prime-cofactor theorem.
- *How many stages does a Collatz first visit take?* is a companion manuscript on ranked first entry. Its Lean proofs belong to the larger research project. [PDF](papers/ranked-first-entry/ranked_first_entry.pdf) · [LaTeX source](papers/ranked-first-entry/ranked_first_entry.tex)

## Dependencies

The project uses Lean 4.36.0 and mathlib v4.36.0. [Mathlib](https://github.com/leanprover-community/mathlib4) · [Dependency lock](lake-manifest.json)

## Verification

With Elan installed, run the following commands. [Elan installation](https://github.com/leanprover/elan#installation)

```sh
git clone https://github.com/aarnav9/CollatzCheckpoints.git
cd CollatzCheckpoints
lake exe cache get
lake build
```

The default build checks the theorem statements and audits the local proofs,
including private lemmas. It permits the standard axioms `propext`,
`Classical.choice`, and `Quot.sound`. [Axiom audit](lean/Audit.lean) · [GitHub Actions](https://github.com/aarnav9/CollatzCheckpoints/actions/workflows/lean.yml)

<details>
<summary>Proof size by result</summary>

Each row counts a module and all its local imports, including comments and
blank lines. The full package has **2,917 lines across 20 Lean files**, including
the formal statements and the audit. The rows share imports.

| Result | Lean module | Local files | Lines |
| --- | --- | ---: | ---: |
| Sharp deadline and matching lower family | `ResiduePressure.Deadline` | 2 | 409 |
| Height restriction on a least counterexample | `ResiduePressure.SmallerRoot` | 3 | 543 |
| Exact finite descent and return tests | `ResiduePressure.ParityThreshold` | 4 | 566 |
| Frequency restriction on an escaping orbit | `ResiduePressure.Frequency` | 7 | 1,146 |
| Merger progression at every eligible clock | `MergerProofs.Construction` | 4 | 898 |
| Prime cofactors in a prescribed class | `MergerProofs.PrimeAtClock` | 5 | 943 |
| Finite merger deadline through depth 14,802 | `MergerProofs.FiniteDeadline` | 5 | 1,010 |
| Two-sided merger bound and limiting coefficient | `MergerProofs.InverseTree` | 8 | 1,724 |
| Uniform slopes under the prime restriction | `MergerProofs.PrimeCofactors` | 10 | 1,806 |

</details>

## Credits

Aarnav Devulapalli, with AI assistance from DeepSeek V4.1 Flash and GPT-6.2 Astra. [Citation](CITATION.cff)

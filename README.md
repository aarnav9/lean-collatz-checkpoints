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
- Fix a ternary depth `v ≥ 1`. For each opening depth `r ≥ 2`, minimize the
  smaller start’s merger time minus `r` over pairs of starts. The largest of
  these minima is `γ H(v) + O(1)`, where `γ = log(3) / log(3/2)` and `H(v)`
  is the fewest even steps on a path to `1` with `v` odd steps.

The exact statements and their proofs are linked in [MainResults.lean](lean/MainResults.lean).

## Papers

- *Sharp deadlines and visit frequencies for Collatz valuation targets*. [PDF](papers/parity-pressure/main.pdf) · [LaTeX source](papers/parity-pressure/main.tex) · [Notes on equal depths](papers/parity-pressure.md)
- [Checkpoint mergers in the shortcut Collatz map](papers/checkpoint-mergers.md) gives the two-sided merger bound, arithmetic progressions of starts, and the prime-cofactor theorem.
- *How many stages does a Collatz first visit take?* is a companion manuscript on ranked first entry. The general ranked-gap theorem is in this package. The companion identifies its further results proved in the larger research project and in the paper. [PDF](papers/ranked-first-entry/ranked_first_entry.pdf) · [LaTeX source](papers/ranked-first-entry/ranked_first_entry.tex)

## Paper and Lean statements

| Manuscript statement | Checked proof |
| --- | --- |
| Sharp deadlines, Theorem 2.1 | [Least uniform deadline](lean/ResiduePressure/Targets.lean#L95) · [Equality conditions](lean/ResiduePressure/Targets.lean#L34) · [Arithmetic progression](lean/ResiduePressure/Targets.lean#L67) |
| Sharp deadlines, Lemma 2.2 | [Opening four steps](lean/ResiduePressure/Deadline.lean#L65) · [Two-step exit](lean/ResiduePressure/Deadline.lean#L88) |
| Sharp deadlines, Theorem 3.1 | [Finite count](lean/ResiduePressure/Targets.lean#L122) · [Conditional lower frequency](lean/ResiduePressure/Targets.lean#L188) · [Weighted bound on every escaping orbit](lean/ResiduePressure/Targets.lean#L199) |
| Sharp deadlines, Corollary 4.1 | [Height at any visit](lean/ResiduePressure/SmallerRoot.lean#L98) · [Checkpoint by the deadline](lean/ResiduePressure/Targets.lean#L151) |
| How many stages, Definition 2.1 and Theorem 2.2 | [Certificate assumptions](lean/RankedGap.lean#L61) · [First visit to the target](lean/RankedGap.lean#L137) |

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
<summary>Proof size by result</summary>

Each row counts a module and all its local imports, including comments and
blank lines. The full package has **3,397 lines across 22 Lean files**, including
the formal statements and the audit. The rows share imports.

| Result | Lean module | Local files | Lines |
| --- | --- | ---: | ---: |
| Valuation-target families and their visit frequencies | `ResiduePressure.Targets` | 8 | 1,438 |
| First entry from a ranked-gap certificate | `RankedGap` | 2 | 342 |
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

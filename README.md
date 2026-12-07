# Collatz checkpoints

[![Lean verification](https://github.com/aarnav9/CollatzCheckpoints/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/aarnav9/CollatzCheckpoints/actions/workflows/lean.yml)

Lean 4 proofs and papers on the shortcut Collatz map. One step halves an even
input and sends an odd input $x$ to $(3x+1)/2$. The first question is how long
an orbit can go before it drops or visits a specified residue class. The second
is when a smaller starting integer can reach the same value as a larger one.

## Main results

- **A sharp deadline for every start.** Fix $k\ge3$. Every $x>1$ reaches a value
  $y$ with $y<x$, $y\equiv20\pmod{27}$, or $6^k\mid y+1$ within $2k+1$ steps.
  The start $5\cdot2^{2k-1}-1$ takes all $2k+1$ steps at every depth $k$.
  [Deadline and matching family](lean/ResiduePressure/Deadline.lean#L202)
- **Frequency on an escaping orbit.** Suppose the iterates tend to infinity
  and the fraction of inputs congruent to $20\bmod27$ tends to zero. For every
  fixed $k\ge3$, the lower limiting fraction of inputs congruent to $-1\bmod 6^k$
  is at least $2\log 2/\log 3-1\approx0.26186$. The proof keeps the $+1$ at
  each odd input. [Frequency theorem](lean/ResiduePressure/Frequency.lean#L83) ·
  [Exact descent and return tests](lean/ResiduePressure/ParityThreshold.lean#L42)
- **Merger times from paths to one.** Let $H(v)$ be the fewest even steps on a
  path to $1$ with exactly $v$ odd steps. Prescribe the larger start’s opening
  depth $r$ and its number $v$ of factors of three. Minimize the smaller
  start’s merger time minus $r$ over pairs realizing those depths, then take
  the worst case over $r\ge2$. The resulting $M(v)$ differs from
  $(\log 3/\log(3/2))H(v)$ by a bounded amount, uniformly in $v\ge1$.
  At every eligible clock an entire arithmetic progression works, with
  arbitrarily large prime cofactors in each permitted residue class.
  [Two-sided bounds and limiting coefficient](lean/MergerProofs/InverseTree.lean#L205) ·
  [Progression](lean/MergerProofs/Construction.lean#L242) · [Prime cofactors](lean/MergerProofs/PrimeAtClock.lean#L30)

The quantified statements are collected in one Lean file. Each is checked
against its named proof on every build. [Formal statements](lean/MainResults.lean)

## Papers

- **Parity pressure and descent modulo 27** develops the deadline from the first
  four steps, constructs the equality examples, and derives the frequency bound.
  [Read the paper](papers/parity-pressure.md)
- **Checkpoint mergers in the shortcut Collatz map** starts with a pair of
  trajectories and derives the two-sided bound, the prime-cofactor theorem,
  and an explicit merger deadline through ternary depth $14{,}802$.
  [Read the paper](papers/checkpoint-mergers.md)
- **How many stages does a Collatz first visit take?** is a companion manuscript
  on ranked first entry into residue classes. Its Lean development lives in the
  larger research project. [PDF](papers/ranked-first-entry/ranked_first_entry.pdf) ·
  [LaTeX source](papers/ranked-first-entry/ranked_first_entry.tex)

## Verify

Install Elan, then run the following commands. Lake uses the pinned Lean 4.36.0
toolchain and mathlib revision. [Elan installation](https://github.com/leanprover/elan#installation) ·
[Toolchain](lean-toolchain) · [Dependency lock](lake-manifest.json)

~~~sh
git clone https://github.com/aarnav9/CollatzCheckpoints.git
cd CollatzCheckpoints
lake exe cache get
lake build
~~~

The default build checks the formal statements and audits the local theorems,
including private lemmas. The permitted axioms are `propext`,
`Classical.choice`, and `Quot.sound`. To build just the frequency theorem, run
`lake build +ResiduePressure.Frequency`. [Axiom audit](lean/Audit.lean) ·
[GitHub Actions](.github/workflows/lean.yml)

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

# Collatz checkpoints

Research papers and Lean 4 proofs for the shortcut Collatz map. One step
halves an even input and sends an odd input $x$ to $(3x+1)/2$.
[Formal statements](lean/MainResults.lean) · [Verification](#verification)

<a id="main-results"></a>
<a id="paper-and-lean-statements"></a>

## Papers

Each paper has a self-contained LaTeX source with its bibliography, a PDF,
and a guide linking its results to the public Lean proofs.

<a id="main-paper"></a>
<a id="related-merger-results"></a>

### Checkpoint mergers and inverse-tree costs for the 3x+1 map

**Lead paper** · [Read the PDF](papers/checkpoint-mergers/checkpoint_mergers.pdf) · [LaTeX](papers/checkpoint-mergers/checkpoint_mergers.tex) · [Theorems in Lean](papers/checkpoint-mergers/README.md#theorems-in-lean)

How quickly can a smaller start reach the checkpoint that follows a larger
start’s opening run of odd steps, one even step and one odd step? Choose both
starts at each opening depth $r\ge2$ and ternary depth $v\ge1$. Write $m_r(v)$
for the least arrival time of the smaller start minus $r$. The worst of these
minima differs from $(\log 3/\log(3/2))H(v)$ by a bounded amount, where $H(v)$
is the fewest even steps on a path to 1 with exactly $v$ odd steps.

Depth two already controls a common range of clocks. **Every integer excess
$k\ge m_2(v)+17$** works at every opening depth $r$, at the exact clock $r+k$.
The larger start can be $3^v$ times an arbitrarily large prime in any reduced
class whose modulus is coprime to six. [Prime clocks in Lean](lean/MergerProofs/PrimeCofactors.lean#L46)

<a id="sharp-deadlines-and-visit-frequencies-for-collatz-valuation-targets"></a>

### Sharp parity-window bounds for visits to Collatz valuation targets

[Read the PDF](papers/parity-pressure/main.pdf) · [LaTeX](papers/parity-pressure/main.tex) · [Theorems in Lean](papers/parity-pressure/README.md#theorems-in-lean)

How much can consecutive even inputs add to a bound on checkpoint visits?
At the sharp checkpoint coefficients, a nonnegative weight $w_j$ on each
overlapping window of $j$ even inputs is admissible on every finite orbit
segment exactly when $2w_2+w_3\le1$ and $\sum_{j=2}^L w_j\le1$ for every
$L\ge2$. For one valuation target, arbitrarily large starts attain equality
for every prescribed pair of target and exit visit counts.

For any nonempty family of targets $2^a3^b\mid y+1$ with $a\ge1$, $b\ge3$,
let $d$ be the least $a+b$. Every start $x>1$ drops below $x$, visits
$20\bmod27$, or meets a target within **$d+1$ steps**. One arithmetic
progression of starts attains this deadline for every family with the same $d$.

On an orbit tending to infinity with zero visit frequency in $20\bmod27$,
mark the second input and all inputs after the third in each even run. The lower
limit of (target visits minus marks) per step is at least
$2\log 2/\log 3-1\approx0.26186$ for every fixed nonempty family of
nonnegative exponents. [Sharp weights and frequency proofs](papers/parity-pressure/README.md#theorems-in-lean)

The exit count also determines how deep a target the orbit must visit. If
the orbit tends to infinity and its first $n$ inputs visit $20\bmod27$ a
total of $A_n=o(n)$ times, put $d_n=\lfloor n/(16(A_n+1))\rfloor$. Then
$d_n\to\infty$, and eventually **at least $n/8$ inputs are one below a
multiple of $6^{d_n}$**. If $A_n=o(n/\log n)$, the largest of the first
$n$ inputs eventually exceeds every fixed power of $n$. A separate finite
inequality relates the visit count to the observed height for every depth
split $a\ge1,\ b\ge0$, allowing any exit count.
[Growing depths and the finite height inequality](papers/parity-pressure/README.md#growing-depths)

<a id="companion-paper"></a>

### How many stages does a Collatz first visit take?

[Read the PDF](papers/ranked-first-entry/ranked_first_entry.pdf) · [LaTeX](papers/ranked-first-entry/ranked_first_entry.tex) · [Theorems in Lean](papers/ranked-first-entry/README.md#theorems-in-lean)

A ranked-gap certificate with at most $R$ stages bounds the first visit
from $x>0$ by $(\sum_{j=0}^{R-1}(\log_2 3)^j)\log_2(x+1)$.
Every positive start reaches a number ending in 1, 3, or 9 in logarithmic
time, yet this decimal target admits no ranked-gap certificate of any finite
rank.

Among the first $n$ inputs from **every positive start** $x$, at least
$n/4-O_x(1)$ end in 1, 3, or 9. On an orbit tending to infinity, their
lower limiting frequency is at least $\beta=(4\log_3 2-1)/6$. If their
frequency converges to $\beta$, then for each $\varepsilon>0$ the largest
of the first $n$ inputs eventually exceeds $n^{2-\varepsilon}$.
[Section 8 and its Lean proofs](papers/ranked-first-entry/README.md#theorems-in-lean)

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

The default build checks the statements and audits local proofs, including
private lemmas. It permits the standard axioms `propext`, `Classical.choice`,
and `Quot.sound`. [Axiom audit](lean/Audit.lean) · [GitHub Actions](https://github.com/aarnav9/lean-collatz-checkpoints/actions/workflows/lean.yml)

To replay the principal public results for all three papers with independent
kernels, run this command from the repository root.

```sh
sh scripts/check-paper-proofs.sh
```

The script exports the proof terms and their dependencies. Nanoda, Lean4Lean,
and Con-Ron in verified mode check the main comparison, prime clocks,
ranked-gap and valuation results, including the decimal visit counts,
moving-depth estimates and record bounds. The separate 20,063-step calculation
exceeds stock Con-Ron's reduction budget. Nanoda and Lean4Lean check its
original proof, with higher reduction limits for Lean4Lean. [Checker commands and exact theorem list](scripts/check-paper-proofs.sh)

<details>
<summary>Proof size by result</summary>

Each row counts a module and all its local imports, including comments and
blank lines. The project has **7,898 lines across 39 Lean files**, including
the formal statements and the audit. The rows share imports.

| Result | Lean module | Local files | Lines |
| --- | --- | ---: | ---: |
| Two-sided merger bound and limiting coefficient | `MergerProofs.InverseTree` | 8 | 1,741 |
| Seventeen-step prime clocks and uniform slopes | `MergerProofs.PrimeCofactors` | 10 | 1,863 |
| Merger progression at every eligible clock | `MergerProofs.Construction` | 4 | 915 |
| Prime cofactors in a prescribed class | `MergerProofs.PrimeAtClock` | 5 | 960 |
| Finite merger deadline through depth 14,802 | `MergerProofs.FiniteDeadline` | 5 | 1,027 |
| First entry from a ranked-gap certificate | `RankedGap` | 2 | 358 |
| Obstruction from nested inverse paths | `RankedGap.Obstruction` | 3 | 430 |
| Modulo-10 bounds and impossibility of finite rank | `RankedGap.ModTen` | 4 | 819 |
| Decimal visit counts and limiting frequencies | `RankedGap.DecimalSwitching` | 19 | 3,724 |
| Entropy bounds on finite orbit segments | `RankedGap.ParityPacking` | 20 | 4,098 |
| Running maxima on escaping orbits | `RankedGap.OrbitRecords` | 21 | 4,254 |
| Valuation-target families and their visit frequencies | `ResiduePressure.Targets` | 8 | 1,460 |
| Sharp weights on even windows of every length | `ResiduePressure.EvenRunWeights` | 15 | 2,593 |
| Run-corrected frequencies on escaping orbits | `ResiduePressure.WindowFrequency` | 14 | 2,371 |
| Growing depths from the observed exit count | `ResiduePressure.GrowingDepths` | 21 | 4,463 |
| Finite height and visit-count inequality | `ResiduePressure.ValuationWindows` | 21 | 4,584 |
| Uniform depth ranges from a height ceiling | `ResiduePressure.RecordDepth` | 22 | 4,928 |
| Finite potential test for any bounded parity window and odd modulus | `ResiduePressure.WindowPotential` | 5 | 827 |
| Equal-depth deadline and matching lower family | `ResiduePressure.Deadline` | 2 | 431 |
| Height restriction on a least counterexample | `ResiduePressure.SmallerRoot` | 3 | 575 |
| Exact finite descent and return tests | `ResiduePressure.ParityThreshold` | 4 | 566 |
| Frequency restriction on an escaping orbit | `ResiduePressure.Frequency` | 7 | 1,228 |

</details>

## Credits

Aarnav Devulapalli\
AI assistance from DeepSeek V4.1 Flash and GPT-6.2 Astra. [Citation](CITATION.cff)

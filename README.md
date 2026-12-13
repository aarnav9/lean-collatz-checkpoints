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

How quickly can a smaller start reach the checkpoint after a larger start takes $r$ odd steps, one halving and one odd step? Fix $r\ge2$ and the ternary valuation $v\ge1$ of the larger start. Let $m_r(v)$ be the least arrival time of the smaller visitor minus $r$, minimizing over both starts.

**The feasible excesses are exactly the integers $k\ge m_r(v)$, and the worst opening depth is two.** Every $k\ge m_2(v)$ works after exactly $r+k$ visitor steps for every opening depth. At each feasible clock the larger start can have an arbitrarily large prime cofactor in any prescribed reduced class of modulus coprime to six. A separate choice of pairs lets the common checkpoint halve to any prescribed positive integer coprime to three. The first uniform excess at $v=1$ is eight. [Exact clocks and inverse costs](papers/checkpoint-mergers/README.md#exact-clocks-and-inverse-costs) · [Finite clock test and convergent families](papers/checkpoint-mergers/README.md#coverage-by-checkpoint-mergers)

Let $H(v)$ be the fewest even steps on a path ending at 1 with exactly $v$ odd steps, and let $\gamma=\log 3/\log(3/2)$. Then $m_2(v)=\gamma H(v)+O(1)$, and $m_2(v)-v\log_2 3$ tends to $+\infty$. The optimal uniform slope falls below two exactly when the lower density of depths with $H(v)=H(v-1)$ exceeds $1-2/\gamma$. Whether this holds at unbounded depth is open. [Inverse-cost lower bound](lean/MergerProofs/InverseCostPacking.lean#L173) · [Density criterion](lean/MergerProofs/FlatDepths.lean#L68)

The supplementary proofs give an explicit stabilizing opening, a zero upper Banach density bound for near-critical depths with all openings allowed, and a common spacing for prescribed sequences of feasible mergers. [Statements and proof links](papers/checkpoint-mergers/README.md#optimizing-the-opening-depth) · [Affine meeting pairs and their replay](lean/AffineMeetings/GaoReplay/README.md)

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
For the single residue $2\bmod9$, the first visit takes at most $\lfloor\log_2 x\rfloor+3$ steps. Every $x=3\cdot2^a$ attains equality. [Sharp deadline and equality family](lean/RankedGap/ModNine.lean#L98)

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

The script exports the proof terms and their dependencies. Nanoda, Lean4Lean and Con-Ron in verified mode check the main merger, inverse-cost, ranked first-entry and valuation results. Nanoda and Lean4Lean also check the merger orbit certificates. [Checker commands and theorem list](scripts/check-paper-proofs.sh) · [Computations and replays](computations/README.md)

<details>
<summary>Proof size by result</summary>

Each row counts a module and all its local imports, including comments and
blank lines. The default build covers **15,619 lines across 65 Lean files**, including
the formal statements and the audit. The rows share imports.

| Result | Lean module | Local files | Lines |
| --- | --- | ---: | ---: |
| Stabilization and sparsity over every opening | `MergerProofs.CriticalClockDensity` | 29 | 5,620 |
| Scheduled mergers and inverse counts | `MergerProofs.ClockCounts` | 24 | 5,005 |
| Entropy bound on inverse depths | `MergerProofs.InverseDepthEntropy` | 31 | 6,888 |
| Finite information bound with checkpoint visits | `ResiduePressure.TransferPacking` | 22 | 4,563 |
| Two-sided merger bound and limiting coefficient | `MergerProofs.InverseTree` | 8 | 1,790 |
| Flat-depth density and a uniform bound from repeated halving budgets | `MergerProofs.FlatDepths` | 9 | 1,909 |
| Exact threshold at every opening depth | `MergerProofs.ExactClocks` | 11 | 2,184 |
| Threshold for prescribed halving targets | `MergerProofs.ClockSufficiency` | 22 | 4,304 |
| Counts and lower bounds for inverse costs | `MergerProofs.InverseCostPacking` | 10 | 2,350 |
| Prime-clock slope equivalence | `MergerProofs.PrimeCofactors` | 10 | 1,912 |
| Merger progression at every eligible clock | `MergerProofs.Construction` | 4 | 946 |
| Period and cutoff for fixed-clock merger starts | `MergerProofs.ProgressionCriterion` | 13 | 2,547 |
| Common tails, convergent families and the finite clock test | `MergerProofs.Coverage` | 20 | 3,918 |
| Prime cofactors in a prescribed class | `MergerProofs.PrimeAtClock` | 5 | 991 |
| First entry from a ranked-gap certificate | `RankedGap` | 2 | 366 |
| Obstruction from nested inverse paths | `RankedGap.Obstruction` | 3 | 438 |
| Sharp first entry to 2 modulo 9 | `RankedGap.ModNine` | 2 | 326 |
| Modulo-10 bounds and impossibility of finite rank | `RankedGap.ModTen` | 4 | 827 |
| Decimal visit counts and limiting frequencies | `RankedGap.DecimalSwitching` | 19 | 3,740 |
| Entropy bounds on finite orbit segments | `RankedGap.ParityPacking` | 20 | 4,114 |
| Running maxima on escaping orbits | `RankedGap.OrbitRecords` | 21 | 4,270 |
| Valuation-target families and their visit frequencies | `ResiduePressure.Targets` | 8 | 1,476 |
| Sharp weights on even windows of every length | `ResiduePressure.EvenRunWeights` | 15 | 2,609 |
| Run-corrected frequencies on escaping orbits | `ResiduePressure.WindowFrequency` | 14 | 2,387 |
| Growing depths from the observed exit count | `ResiduePressure.GrowingDepths` | 21 | 4,479 |
| Finite height and visit-count inequality | `ResiduePressure.ValuationWindows` | 21 | 4,600 |
| Uniform depth ranges from a height ceiling | `ResiduePressure.RecordDepth` | 22 | 4,944 |
| Finite potential test for any bounded parity window and odd modulus | `ResiduePressure.WindowPotential` | 5 | 843 |
| Equal-depth deadline and matching lower family | `ResiduePressure.Deadline` | 2 | 439 |
| Height restriction on a least counterexample | `ResiduePressure.SmallerRoot` | 3 | 583 |
| Exact finite descent and return tests | `ResiduePressure.ParityThreshold` | 4 | 582 |
| Frequency restriction on an escaping orbit | `ResiduePressure.Frequency` | 7 | 1,244 |

</details>

## Credits

Aarnav Devulapalli\
AI assistance from DeepSeek V4.1 Flash and GPT-6.2 Astra. [Citation](CITATION.cff)

# Sharp parity-window bounds for visits to Collatz valuation targets

[Read the paper (PDF)](main.pdf) · [LaTeX source](main.tex) · [Worked examples for equal depths](worked-examples.md)

Theorem 3.2 classifies all nonnegative weights on overlapping even windows,
including weights of infinite support. Its two window conditions are
$2w_2+w_3\le1$ and $\sum_{j=2}^L w_j\le1$ for every $L\ge2$.
For a single valuation target it also gives equality for any prescribed
numbers of target visits and visits to the exit class $20\pmod{27}$.
Theorem 3.1 counts visits along one trajectory and gives the corresponding
frequency bounds. Theorem 2.1 proves the exact worst-case time to a strict
descent, an exit, or a visit to the union of conditions $2^a3^b\mid y+1$.
Corollary 4.1 restricts the orbit of a hypothetical least counterexample.

## Growing depths

For an orbit tending to infinity, let $A_n$ count visits to $20\bmod27$ in
the first $n$ inputs. If $A_n=o(n)$, Theorem 3.3 puts at least $n/8$ of
those inputs one below a multiple of the **same** power $6^{d_n}$, where
$d_n=\lfloor n/(16(A_n+1))\rfloor\to\infty$. Their distinctness gives
$M_n+1\ge (n/8)6^{d_n}$ for the running maximum $M_n$. The proof also
gives a superpolynomial record when $A_n=o(n/\log n)$.

Theorem 5.1 works directly on a finite segment of distinct inputs. It
bounds the number of visits to $2^a3^b\mid y+1$ using the start, the
observed height and the length of the segment. Corollary 5.2 gives an
explicit test for the depth at that observation. The final numerical
example yields a record exponent of $1.0546115\ldots$ **if** a prescribed
visit count holds at logarithmic depth. Establishing that count remains
open. In interpreting the entropy reference $1.0526808\ldots$, the paper
also discusses a preprint whose uniform power saving would exclude
distinct prefixes attaining that reference asymptotically.
[Interval-compression preprint, Theorem A and §8.1](https://rstation.ai/problems/collatz/papers/28/v3)

## Theorems in Lean

| Paper | Public Lean proof |
| --- | --- |
| Target definition | [Equivalence with divisibility](../../lean/ResiduePressure/Targets.lean#L15) |
| Theorem 2.1, sharp deadline | [Least uniform deadline](../../lean/ResiduePressure/Targets.lean#L95) · [Starts attaining equality](../../lean/ResiduePressure/Targets.lean#L34) · [Arithmetic progression](../../lean/ResiduePressure/Targets.lean#L67) |
| Lemma 2.2, opening four steps | [Descent or checkpoint](../../lean/ResiduePressure/Deadline.lean#L65) · [Two-step exit modulo an odd modulus](../../lean/ResiduePressure/Deadline.lean#L88) |
| Theorem 3.1, finite count | [Marked even runs and checkpoint costs](../../lean/ResiduePressure/EvenWindows.lean#L125) · [The finite table and its edge check](../../lean/ResiduePressure/EvenWindows.lean#L72) |
| Theorem 3.1, limiting frequencies | [Weighted floor on each escaping orbit](../../lean/ResiduePressure/WindowFrequency.lean#L60) · [Sparse exits, all nonnegative depth pairs](../../lean/ResiduePressure/WindowFrequency.lean#L85) |
| Theorem 3.2, all even-window weights | [Exact feasible region in occurrence-count form](../../lean/ResiduePressure/EvenRunWeights.lean#L175) · [The five-step obstruction](../../lean/ResiduePressure/WindowBounds.lean#L72) · [All-even obstruction](../../lean/ResiduePressure/WindowBounds.lean#L97) |
| Theorem 3.2, prescribed counts | [Equality for a single depth pair](../../lean/ResiduePressure/SharpPressure.lean#L49) · [Whole families with zero target visits](../../lean/ResiduePressure/SharpPressure.lean#L34) |
| Section 3.2, finite test for other patterns | [Exact criterion on integer orbits](../../lean/ResiduePressure/WindowPotential.lean#L113) · [Tabulated potential recurrence](../../lean/ResiduePressure/PathPotential.lean#L57) · [Parity words in a residue progression](../../lean/ResiduePressure/ParityWords.lean#L47) |
| Theorem 3.3, sparse exits and growing depths | [Finite count and record](../../lean/ResiduePressure/GrowingDepths.lean#L172) · [Diverging depth and eventual one-eighth count](../../lean/ResiduePressure/GrowingDepths.lean#L201) · [General moving frequency](../../lean/ResiduePressure/GrowingDepths.lean#L84) · [Superpolynomial record](../../lean/ResiduePressure/GrowingDepths.lean#L119) |
| After Theorem 3.3, sharp height bound for every even $n\ge4$ | [Distinct multiples](../../lean/ResiduePressure/GrowingDepths.lean#L33) · [Unbalanced depth bound](../../lean/ResiduePressure/GrowingDepths.lean#L72) · [Equality family](../../lean/ResiduePressure/GrowingDepths.lean#L229) |
| Corollary 4.1, least counterexample | [Height at any visit](../../lean/ResiduePressure/SmallerRoot.lean#L98) · [Checkpoint by the deadline](../../lean/ResiduePressure/Targets.lean#L151) |
| Theorem 5.1, finite height and visit counts | [Finite odd-step correction](../../lean/ResiduePressure/ValuationWindows.lean#L177) · [Finite inequality](../../lean/ResiduePressure/ValuationWindows.lean#L412) · [Test at any observation time](../../lean/ResiduePressure/ValuationWindows.lean#L450) |
| Corollary 5.2, uniform depth test | [Allowed record excess](../../lean/ResiduePressure/RecordDepth.lean#L51) · [Explicit log-log range](../../lean/ResiduePressure/RecordDepth.lean#L206) · [Depth selected from time and height](../../lean/ResiduePressure/RecordDepth.lean#L241) |
| Section 5.1, conditional record exponent | [Transfer along an arbitrary integer direction](../../lean/ResiduePressure/GrowingDepths.lean#L286) · [Diagonal case](../../lean/ResiduePressure/GrowingDepths.lean#L354) · [Strict comparison with the entropy reference](../../lean/ResiduePressure/RecordDepth.lean#L300) |

Lean states Theorem 2.1 as an equivalence for an integer deadline $h$.
If $d$ is the least depth sum, every start $x>1$ has a stopping event by $h$
exactly when $h\ge d+1$. The equality theorem also checks every time before
the first event. In Theorem 3.2, Lean indexes the weight of a window of length $j$ by
$j-2$. Partial sums cover infinitely many nonzero weights as well as finite
lists. The proof identifies its one-pass calculation with the sum of all
overlapping occurrences. [Occurrence-count identity](../../lean/ResiduePressure/EvenRunWeights.lean#L31)

To reconstruct the table in Theorem 3.1, start all 108 entries at zero.
For a state $(r,j)$ and parity $o$, set the edge score equal to $2o-1$
plus the mark, minus two when $r=20$, minus one when $r=26$ and $o=1$.
In each round take the maximum of zero and the two scores plus their
successors’ previous values. Six rounds give the printed table. The
next round leaves it fixed. Lean checks the edge inequality at each of
the 108 states for both parities.

The project build checks the results above and audits their axioms. [Verification instructions](../../README.md#verification)

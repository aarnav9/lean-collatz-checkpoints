# Sharp deadlines and visit frequencies for Collatz valuation targets

[Read the valuation-target note (PDF)](main.pdf) · [LaTeX source](main.tex) · [Worked examples for equal depths](../parity-pressure.md)

Theorem 2.1 gives the exact worst-case time to a strict descent or a checkpoint.
The two checkpoints are $20\pmod{27}$ and the union of the chosen conditions
$2^a3^b\mid y+1$. The least $a+b$ determines the deadline. Theorem 3.1 counts
visits to these checkpoints and the order of the even inputs along one trajectory.
Theorem 3.2 classifies the weights on even windows of every length and
gives exact equality for prescribed visit counts at a single target.
Corollary 4.1 restricts the orbit of a hypothetical least counterexample.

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
| Corollary 4.1, least counterexample | [Height at any visit](../../lean/ResiduePressure/SmallerRoot.lean#L98) · [Checkpoint by the deadline](../../lean/ResiduePressure/Targets.lean#L151) |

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

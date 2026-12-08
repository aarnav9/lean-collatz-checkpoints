# Sharp deadlines and visit frequencies for Collatz valuation targets

[Read the valuation-target note (PDF)](main.pdf) · [LaTeX source](main.tex) · [Worked examples for equal depths](../parity-pressure.md)

Theorem 2.1 gives the exact worst-case time to a strict descent or a checkpoint.
The two checkpoints are $20\pmod{27}$ and the union of the chosen conditions
$2^a3^b\mid y+1$. The least $a+b$ determines the deadline. Theorem 3.1 counts
visits to these checkpoints along a single trajectory. Corollary 4.1 uses
the deadline to restrict the orbit of a hypothetical least counterexample.

## Theorems in Lean

| Paper | Public Lean proof |
| --- | --- |
| Target definition | [Equivalence with divisibility](../../lean/ResiduePressure/Targets.lean#L15) |
| Theorem 2.1, sharp deadline | [Least uniform deadline](../../lean/ResiduePressure/Targets.lean#L95) · [Starts attaining equality](../../lean/ResiduePressure/Targets.lean#L34) · [Arithmetic progression](../../lean/ResiduePressure/Targets.lean#L67) |
| Lemma 2.2, opening four steps | [Descent or checkpoint](../../lean/ResiduePressure/Deadline.lean#L65) · [Two-step exit modulo an odd modulus](../../lean/ResiduePressure/Deadline.lean#L88) |
| Theorem 3.1, finite count | [One-step residue inequality](../../lean/ResiduePressure.lean#L51) · [Bound for a union of depth conditions](../../lean/ResiduePressure/Targets.lean#L122) |
| Theorem 3.1, limiting frequencies | [Lower frequency for a sparse exit class](../../lean/ResiduePressure/Targets.lean#L188) · [Weighted bound on every escaping orbit](../../lean/ResiduePressure/Targets.lean#L199) |
| Corollary 4.1, least counterexample | [Height at any visit](../../lean/ResiduePressure/SmallerRoot.lean#L98) · [Checkpoint by the deadline](../../lean/ResiduePressure/Targets.lean#L151) |

Lean states Theorem 2.1 as an equivalence for an integer deadline $h$.
If $d$ is the least depth sum, every start $x>1$ has a stopping event by $h$
exactly when $h\ge d+1$. The equality theorem also checks every time before
the first event. In Theorem 3.1 the paper groups odd inputs into runs.
Lean sums the same one-step residue inequality with a second potential for
the remaining depth requirements. [Proof of the finite count](../../lean/ResiduePressure.lean#L138)

To reproduce the table in Theorem 3.1, start all 27 potential values at
zero. In each round, give each residue $s$ the largest of its current value
and $P(r)+w$ over edges from $r$ to $s$, using the previous round throughout.
An odd edge has weight $+1$ and an even edge $-1$. Subtract two on leaving
residue 20, and one on the odd edge from 26. The fifth round gives the
printed table and the sixth leaves it fixed.

The project build checks the results above and audits their axioms. [Verification instructions](../../README.md#verification)

# How many stages does a Collatz first visit take?

[Read the ranked first-entry paper (PDF)](ranked_first_entry.pdf) · [LaTeX source](ranked_first_entry.tex)

The clock stops at the first visit to the chosen target, including a visit at
time zero. Section 2 defines a ranked-gap certificate and proves a logarithmic
deadline for any target admitting one. Section 8, pages 13–14, proves that
every positive $x$ visits a number ending in $1,3,9$ within
$(4/\log_2(16/3))\log_2 x+6$ steps. This target admits no finite
ranked-gap certificate. An increasing family of starts first visits the
target at the integer $11$ and gives a lower coefficient of $12/(12-\log_2 3)$.

The valuation-target note uses the same countdown along a run of odd inputs and also
allows the clock to stop when the orbit drops below its start.
[Valuation-target note and proofs](../parity-pressure/README.md)

## Theorems in Lean

| Paper | Public Lean proof |
| --- | --- |
| Definition 2.1 and Theorem 2.2 | [Certificate assumptions](../../lean/RankedGap.lean#L64) · [Ranked first-visit bound](../../lean/RankedGap.lean#L153) |
| Theorem 8.1, upper bound for every start | [Four-step contraction](../../lean/RankedGap/ModTen.lean#L64) · [First-visit deadline](../../lean/RankedGap/ModTen.lean#L147) |
| Theorem 8.1, lower bound along an infinite family | [Inverse construction](../../lean/RankedGap/ModTen.lean#L219) · [Strict increase](../../lean/RankedGap/ModTen.lean#L308) · [First visits at 11](../../lean/RankedGap/ModTen.lean#L337) |
| Theorem 8.2, general obstruction | [Nested avoiding paths for an arbitrary target](../../lean/RankedGap/Obstruction.lean#L27) |
| Corollary 8.3, decimal target | [No finite ranked-gap certificate](../../lean/RankedGap/ModTen.lean#L356) |

For the four-step contraction, the paper separates odd inputs using their
residues modulo five. Lean checks the four successive input parities using
the same constraint. The manuscript's formal verification paragraph identifies
which further results have proofs in the larger research project and which are
proved in the text. [Verification scope](ranked_first_entry.tex#L1169) · [Shared build instructions](../../README.md#verification)

# How many stages does a Collatz first visit take?

[Read the ranked first-entry paper (PDF)](ranked_first_entry.pdf) · [LaTeX source](ranked_first_entry.tex)

The clock stops at the first visit to the chosen target, including a visit at
time zero. Section 2 defines a ranked-gap certificate and proves a logarithmic
deadline for any target admitting one. Section 5 proves that every positive $x$
reaches $2\bmod9$ within $\lfloor\log_2 x\rfloor+3$ steps. Each $3\cdot2^a$
first enters at exactly $a+4$. [Modulo-nine proof and equality family](../../lean/RankedGap/ModNine.lean#L98)

Section 8 proves that
every positive $x$ visits a number ending in $1,3,9$ within
$(4/\log_2(16/3))\log_2 x+6$ steps. This target admits no finite
ranked-gap certificate. An increasing family of starts first visits the
target at the integer $11$ and gives a lower coefficient of $12/(12-\log_2 3)$.

Pages 13–15 follow the orbit beyond its first visit. For every positive
start the lower limiting fraction of inputs ending in 1, 3, or 9 is at
least $1/4$. On an escaping orbit it is at least
$\beta=(4\log_3 2-1)/6$. Every escaping orbit has running-maximum
exponent at least $1.052680\ldots$. If its decimal visit frequency
converges to $\beta$, that exponent is at least $2$. Here the exponent
means $\liminf_{n\to\infty}\log M_n/\log n$, where $M_n$ is the largest
of the first $n$ inputs. [Theorem 8.4 through Theorem 8.6](ranked_first_entry.pdf#page=13)

The parity-window paper uses the same countdown along a run of odd inputs and also
allows the clock to stop when the orbit drops below its start.
[Parity-window paper and proofs](../parity-pressure/README.md)

## Theorems in Lean

| Paper | Public Lean proof |
| --- | --- |
| Definition 2.1 and Theorem 2.2 | [Certificate assumptions](../../lean/RankedGap.lean#L64) · [Ranked first-visit bound](../../lean/RankedGap.lean#L153) |
| Theorem 5.1, sharp first visit to $2\bmod9$ | [All positive starts](../../lean/RankedGap/ModNine.lean#L98) · [Equality family](../../lean/RankedGap/ModNine.lean#L107) |
| Theorem 8.1, upper bound for every start | [Four-step contraction](../../lean/RankedGap/ModTen.lean#L64) · [First-visit deadline](../../lean/RankedGap/ModTen.lean#L147) |
| Theorem 8.1, lower bound along an infinite family | [Inverse construction](../../lean/RankedGap/ModTen.lean#L219) · [Strict increase](../../lean/RankedGap/ModTen.lean#L308) · [First visits at 11](../../lean/RankedGap/ModTen.lean#L337) |
| Theorem 8.2, general obstruction | [Nested avoiding paths for an arbitrary target](../../lean/RankedGap/Obstruction.lean#L27) |
| Corollary 8.3, decimal target | [No finite ranked-gap certificate](../../lean/RankedGap/ModTen.lean#L356) |
| Theorem 8.4, every positive start | [Exact digit balance](../../lean/RankedGap/DecimalSwitching.lean#L80) · [All finite prefixes](../../lean/RankedGap/DecimalSwitching.lean#L239) · [Quarter-frequency bound](../../lean/RankedGap/DecimalSwitching.lean#L267) |
| Theorem 8.4, escaping orbits | [Frequency floor](../../lean/RankedGap/DecimalSwitching.lean#L306) · [Vanishing loss at the floor](../../lean/RankedGap/DecimalSwitching.lean#L321) |
| Lemma 8.5, finite segment | [Distinct sampled starts](../../lean/RankedGap/ParityPacking.lean#L112) · [Binary word count](../../lean/RankedGap/ParityPacking.lean#L145) · [Five-state word count](../../lean/RankedGap/ParityPacking.lean#L298) |
| Theorem 8.6, running maximum | [Every escaping orbit](../../lean/RankedGap/OrbitRecords.lean#L124) · [At limiting frequency $\beta$](../../lean/RankedGap/OrbitRecords.lean#L93) |

Lemma 8.5 requires distinctness only at the $k$ sampled times.
For example, the orbit from 11 has distinct values 11, 10, and 1 at
times 0, 5, and 10, all below $2^5$. The lemma applies even though this
orbit later repeats. The $1.37575\ldots$ example at an upper frequency of
26% and the biased-choice refinement $2.0003608\ldots$ at $\beta$ are
proved in the manuscript. The Lean record theorem at $\beta$ covers
every rational exponent strictly below 2. [Formal statements](../../lean/MainResults.lean#L158)

The public decimal module also gives a frequency theorem for any odd
modulus with a finite parity-window certificate, and a consequence for
valuation targets when visits to $20\bmod27$ have frequency zero and the
decimal frequency tends to $\beta$. [General window theorem](../../lean/RankedGap/DecimalSwitching.lean#L567) · [Valuation-target consequence](../../lean/RankedGap/DecimalSwitching.lean#L425)

For the four-step contraction, the paper separates odd inputs using their
residues modulo five. Lean checks the four successive input parities using
the same constraint. The manuscript's formal verification paragraph identifies
which further results have proofs in the larger research project and which are
proved in the text. [Verification scope](ranked_first_entry.tex#L1330) · [Shared build instructions](../../README.md#verification)

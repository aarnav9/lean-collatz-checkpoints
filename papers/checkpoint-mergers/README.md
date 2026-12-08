# Checkpoint mergers and inverse-tree costs for the 3x+1 map

[Read the paper (PDF)](checkpoint_mergers.pdf) · [LaTeX source](checkpoint_mergers.tex)

For a larger start with opening word $K^rJK$, its checkpoint is the value after
$r+2$ steps. We minimize the smaller start’s arrival time minus $r$ over all
eligible pairs at binary depth $r$ and ternary depth $v$. Theorem 1.1 compares
the worst of those minima with the least number of even steps on a path to 1
having exactly $v$ odd steps. Theorem 1.2 uses only the minimum at depth two
to give a common range of prime-cofactor clocks at every opening depth.

## Theorems in Lean

| Paper | Public Lean proof |
| --- | --- |
| Opening examples at 1275 and 27 | [A smaller visitor at 2153](../../lean/MergerProofs.lean#L48) · [No smaller visitor at 47](../../lean/MergerProofs.lean#L66) |
| Theorem 1.1, comparison and optimal slope | [Attained maximum](../../lean/MergerProofs/InverseTree.lean#L60) · [Lower bound at depth two](../../lean/MergerProofs/InverseTree.lean#L71) · [Explicit additive error bound](../../lean/MergerProofs/InverseTree.lean#L110) · [Two-sided estimate and limiting coefficient](../../lean/MergerProofs/InverseTree.lean#L205) |
| Theorem 1.2, every excess from the depth-two minimum plus 17 | [Lower exclusion](../../lean/MergerProofs/PrimeCofactors.lean#L38) · [Prime cofactors at every such clock](../../lean/MergerProofs/PrimeCofactors.lean#L46) |
| Proposition 3.1, reduced progression | [Positive ternary exponent and all sufficiently large cofactors in the class](../../lean/MergerProofs/Construction.lean#L250) |
| Lemma 4.1 and Proposition 4.2, recovery of a path to 1 | [Positive suffix](../../lean/MergerProofs/LowerBound.lean#L307) · [Reverse estimate](../../lean/MergerProofs/InversePaths.lean#L75) |
| Section 5, slopes with prime cofactors | [Equality of the sets of slopes](../../lean/MergerProofs/PrimeCofactors.lean#L18) · [Transfer with intercept increased by 17](../../lean/MergerProofs/PrimeCofactors.lean#L66) |
| Corollary 6.1, numerical bound through depth 14,802 | [Witness and suffix checks](../../lean/MergerProofs/FiniteDeadline.lean#L61) · [Finite deadline](../../lean/MergerProofs/FiniteDeadline.lean#L108) |

The PDF includes executable integer arithmetic for the numerical certificate.
The repository build checks the same calculation in Lean. [Build and independent kernel checks](../../README.md#verification)

# Bounded meetings of affine Collatz pairs and a decidable sufficient set

[Read the paper (PDF)](affine_meetings.pdf) · [LaTeX source](affine_meetings.tex)

For $At+b$ and $Ct+d$ with positive integer slopes and nonnegative offsets, fix a tolerated missed fraction $\varepsilon>0$. One deadline catches meetings on more than $1-\varepsilon$ of the parameters in every sufficiently long interval, for every such $\varepsilon$, exactly when $A/C=2^u3^v$ with $u,v\in\mathbb Z$. Each orbit can take its own number of steps to the meeting. The proof uses Said Duran’s formalized absorption theorem for adjacent pairs. [Pinned upstream source](https://github.com/theswordofthemorning/gao-palomar/tree/ff098740e4afc40ea1509d623134d17564ed9b31/GaoCoalescence)

For $x_t=3t+2$ and $y_t=27t+20$, put $L(t)=\lfloor\log_3\max(1,\lfloor t/21\rfloor)\rfloor$. Keep $y_t$ precisely when $T^{L(t)}x_t\ne T^{L(t)}y_t$. The resulting set is infinite, computable and has upper Banach density zero. All positive integers reach one if and only if every retained start reaches one. The proof gives an exception in each interval $[21\cdot3^n,21\cdot3^n+2^n)$ of parameters. [Proof, worked example and rate comparisons](../../lean/AffineMeetings/GaoReplay/README.md)

## Theorems in Lean

| Paper | Proof |
| --- | --- |
| Theorem 1.1, classification of positive affine slopes | [Finite slope comparison](../../lean/AffineMeetings/AffineClockClassification.lean#L140) · [Two-clock classification with absorption](../../lean/AffineMeetings/GaoReplay/CheckpointDensity.lean#L201) |
| Theorem 2.1, a decidable sufficient set | [Exact deadline test](../../lean/AffineMeetings/CheckpointMeetingClocks.lean#L143) · [Exception in each shell](../../lean/AffineMeetings/CheckpointMeetingClocks.lean#L171) · [Convergence equivalence](../../lean/AffineMeetings/CheckpointMeetingClocks.lean#L207) · [Upper Banach density zero](../../lean/AffineMeetings/GaoReplay/CheckpointDensity.lean#L269) |
| Lemma 2.2, finite-period rigidity | [Bound on unequal clocks](../../lean/AffineMeetings/AffineMeetingClocks.lean#L148) · [Full-period count](../../lean/AffineMeetings/AffineMeetingClocks.lean#L383) |
| Theorem 3.1, retained starts in every orbit component | [Intersection for every positive start](../../lean/AffineMeetings/ComponentCheckpoints.lean#L144) · [Forward visit from the component minimum](../../lean/AffineMeetings/ComponentCheckpoints.lean#L97) |

Run the following command from the repository root after the default build. It verifies the upstream archive digest, rebuilds its 23 modules and checks the resulting density theorems. The square-root rate discussed at the end of the paper uses external analytic estimates. [Replay details](../../lean/AffineMeetings/GaoReplay/README.md#replaying-the-proofs) · [Rate and attribution](../../lean/AffineMeetings/GaoReplay/README.md#quantitative-consequences-from-the-literature)

~~~sh
lake env python3 lean/AffineMeetings/GaoReplay/verify.py
~~~

## Orbit components and the retained set

Every positive orbit intersects the orbit of some retained start, allowing different times on the two orbits. In each component with least member $m>1$, the forward orbit of $m$ visits the retained set itself. The component of $1$ contains the retained start $20$, which reaches $1$ in six steps. [Theorem 3.1 and proof](affine_meetings.pdf#page=3)

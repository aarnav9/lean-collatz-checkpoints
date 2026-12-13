# Which checkpoint pairs still require a Collatz proof?

[Affine-meetings paper (PDF)](../../../papers/affine-meetings/affine_meetings.pdf) · [Manuscript and theorem guide](../../../papers/affine-meetings/README.md)

Write $T(x)=x/2$ for even $x$ and $T(x)=(3x+1)/2$ for odd $x$. One tick is one application of $T$. For each $t\ge0$, put $x_t=3t+2$ and $y_t=27t+20$. The repo's inverse-tree theorem says that all positive integers reach 1 if and only if convergence of $x_t$ implies convergence of $y_t$ for every $t$. [Inverse-tree criterion](../InverseGenerators.lean)

## A decidable set of upper Banach density zero

Let $L(t)=\lfloor\log_3(\max(1,\lfloor t/21\rfloor))\rfloor$. Form the set

$$
H=\{t\ge0:T^{L(t)}x_t\ne T^{L(t)}y_t\}.
$$

The following are Lean theorems.

1. For every $t$, membership in $H$ is equivalent to failure of **every** meeting $T^i x_t=T^j y_t$ with $0\le i,j\le L(t)$. Thus one comparison at a computable time decides the test.
2. For each $\varepsilon>0$ there is a $W$ such that every integer interval $I$ of length at least $W$ satisfies $\#(H\cap I)<\varepsilon |I|$. For every $n\ge0$, $H$ nevertheless contains a parameter in $[21\cdot3^n,\,21\cdot3^n+2^n)$.
3. Define $S=\{27t+20:t\in H\}$. All positive integers reach 1 **if and only if every member of $S$ reaches 1**. Membership in $S$ is decidable, and $S$ itself has upper Banach density zero among all starting integers.
4. Equivalently, for every $t\in H$ it suffices to find an $n\ge0$ such that $T^n x_t=T^n y_t$ or $T^{n+1}x_t=T^n y_t$. On the smaller set $E=\{t:\forall n,\ T^n x_t\ne T^n y_t\}$, Collatz is equivalent to the second alternative for every member of $E$.

For the forward implication, convergent orbits eventually alternate between 1 and 2. For the reverse implication, either meeting transfers convergence from $x_t$ to $y_t$, which is exactly the inverse-tree criterion. The pointwise statement still open is the prescribed lag for every $t\in E$. Both the parameter and the first possible meeting time are unbounded in the formulation. The smallest test of a universal same-time claim is already decisive since $0\in E$, and $T^6(2)=T^5(20)=2$. Any proposed one-step lag at time $n$ must satisfy $t<21\cdot3^{n+1}$. A counterexample to the remaining lemma would require a proof that both comparisons fail at every time for a single $t$. [Checkpoint theorems](../CheckpointMeetingClocks.lean) · [Density theorems](CheckpointDensity.lean)

## The clock calculation

For a worked class, take $t=36+64q$. The starts are $110+192q$ and $992+1728q$. After six steps both equal $47+81q$ for every $q\ge0$. The first trajectory has three odd steps and the second has one. [The six-step class](../CheckpointMeetingClocks.lean)

After three steps, $24t+16$ and $24t+17$ become $x_t,y_t$. Their prefixes have zero and two odd steps respectively. At a fixed time $n$, iterating on $t=r+2^n q$ produces two affine functions of $q$. Write $B_n$ for the number of residues $r\bmod 2^n$ on which these functions fail to agree identically. Beyond $t\ge21\cdot3^n$, any two-clock meeting by $n$ forces equality on the whole class at time $n$. Indeed, after clearing the powers of two, the two remainders are strictly smaller than $t$. The leading coefficients must agree, and their binary valuations force the two clocks to agree. [Affine rigidity](../AffineMeetingClocks.lean)

On every block of $2^n$ consecutive parameters starting at $u\ge21\cdot3^n$, exactly $B_n$ parameters miss all meetings by $n$. Let $A_m$ count the missed classes for the consecutive pair $z,z+1$ at time $m$, with equality of their two odd counts required for a class meeting. For every $n,k\ge0$,

$$
  {n\choose k}+{n\choose k+1}\ \le\ B_n\ \le\ A_{n+3}.
$$

For the lower bound, each trajectory separately has the binomial odd-count distribution on a complete period. Agreement of slopes requires the smaller start to have exactly two more odd steps. Comparing the two cumulative counts leaves the displayed two binomial levels uncovered. For the upper bound, $t\mapsto24t+16\bmod 2^{n+3}$ injects the missed checkpoint classes into the missed consecutive classes. Said Duran's transport and absorption theorems give $A_m/2^m\to0$. Full binary periods cover every long interval up to two end pieces. For the growing deadline, all parameters beyond $21\cdot3^n$ have $L(t)\ge n$, so the same covering argument proves the uniform assertion for $H$. [Finite counts](../CheckpointMeetingClocks.lean) · [Pinned upstream Lean source](https://github.com/theswordofthemorning/gao-palomar/tree/ff098740e4afc40ea1509d623134d17564ed9b31/GaoCoalescence)

## Quantitative consequences from the literature

For a fixed $n$, the natural density $d_n$ of actual two-clock misses exists and equals $B_n/2^n$ by the exact block count. The central binomial lower bound and Proposition 12.13 of Petojević and Tamura applied to $A_{n+3}/2^{n+3}$ give $d_n=\Theta(n^{-1/2})$. The binomial comparison and the factor-eight upper comparison have Lean proofs here. The square-root upper estimate is an external analytic input. [Petojević and Tamura, §12.3](https://arxiv.org/html/2611.39424v1#S12.SS3)

This also gives $\#(H\cap[X,2X))/X=\Theta((\log X)^{-1/2})$ for every sufficiently large integer $X$. To see the coverage, put $n=L(X)$. Throughout this interval the deadline is $n$ or $n+1$, and it changes at most once. On each of the two subintervals the count equals its length times $d_n$ or $d_{n+1}$, up to one incomplete binary period. The combined error is $O(2^{n+1})=o(X/\sqrt{\log X})$. This argument applies even when $X$ is just below a deadline change. [Lean lemma for full periods at the growing deadline](../CheckpointMeetingClocks.lean)

Leen's harmonic-capacity theorem gives a more precise specialization on paper. Its canonical pair has the form $Y=3^s X+D$, with a uniformly distributed binary base. Here $y_t=9x_t+2$, and $t\mapsto3t+2$ permutes residues modulo every $2^n$. Thus the initial state is $(2,2)$. The chain absorbs exactly when the two affine functions agree on the whole residue class, since the relative slope then equals 1 and the offset equals 0. If $M$ counts future departures from level zero with odd offset, then

$$
 \lim_{n\to\infty}\sqrt n\,d_n=\frac{2}{\sqrt\pi}\bigl(2+\mathbb E_{(2,2)}M\bigr).
$$

The same constant is the limit of $\sqrt{\log_3 X}\,\#(H\cap[X,2X))/X$, since both possible deadlines on that interval are asymptotic to $\log_3 X$. The coefficient uses the external theorem and has no numerical evaluation here. [David Leen, *Exact rates in Collatz synchronization*](https://doi.org/10.5281/zenodo.23268751)

## All affine pairs

Fix any $A,C>0$ and $b,d\ge0$. For every $\varepsilon>0$, consider whether there are $N,W$ such that in **each** interval of length at least $W$, a proportion greater than $1-\varepsilon$ of parameters $t$ have $T^i(At+b)=T^j(Ct+d)$ for some $i,j\le N$. Lean proves this property holds **if and only if** $A/C=2^u3^v$ for integers $u,v$. Both $N$ and $W$ may depend on the coefficients, offsets and $\varepsilon$. [Classification](CheckpointDensity.lean)

To prove sufficiency, strip each slope's binary factor using a fixed parity prefix. A change of slope by $3^s$ can be produced by pairing all-even and all-odd prefixes of length $s$. Chaining finitely many consecutive comparisons handles the remaining translation. Necessity follows from the binary valuations of the two cleared coefficients and the equality of the residual odd slopes after multiplication by powers of 3. This covers both slopes in every paired progression in the repo's merger theorem, for arbitrary choices of the intercepts. Improving the prescribed inverse merger deadline $m_r(v)$ or proving $C_*<2$ requires additional control of the meeting times. [Finite comparison](../AffineClockClassification.lean) · [Exact merger progressions](../../MergerProofs/ExactClocks.lean)

Monks et al. had already constructed arbitrarily sparse sufficient sets. Burson gave sufficiency reductions based on collisions of related odd starts. The statements here specify the pair $3t+2,27t+20$, decide membership with one comparison at the stated deadline, and classify uniform bounded-time meetings for general affine pairs. The density proof uses Said Duran’s absorption theorem. [Monks et al., Theorem 2.1](https://arxiv.org/abs/1204.3904) · [Burson, *Integer Representations and Trajectories of the 3x+1 Problem*](https://arxiv.org/abs/1906.10566) · [Pinned absorption proof](https://github.com/theswordofthemorning/gao-palomar/tree/ff098740e4afc40ea1509d623134d17564ed9b31/GaoCoalescence)

## Replaying the proofs

From the repository root run

```sh
lake env python3 lean/AffineMeetings/GaoReplay/verify.py
```

The script checks the pinned source archive's SHA-256 digest, recompiles the 23 imported upstream modules in a temporary directory, and checks the bridge under the repo's Lean 4.36.0 toolchain. It uses the mathlib identity `Nat.padicValNat_def` and the corresponding divisibility lemma to adapt two upstream files. The final audit checks the main declarations' transitive axioms against `propext`, `Classical.choice`, and `Quot.sound`. [Replay script](verify.py) · [Mathlib valuation identity](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/PadicValNat.html#Nat.padicValNat_def)

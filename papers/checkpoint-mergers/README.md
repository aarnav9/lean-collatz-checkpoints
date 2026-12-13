# Checkpoint mergers and inverse-tree costs for the 3x+1 map

[Read the paper (PDF)](checkpoint_mergers.pdf) · [LaTeX source](checkpoint_mergers.tex)

For a larger start with opening word $K^rJK$, the checkpoint is the value after $r+2$ shortcut steps. Fix the binary opening depth $r\ge2$ and the ternary valuation $v\ge1$ of the larger start. Minimize the smaller visitor's arrival time minus $r$ over both starts to obtain $m_r(v)$.

## Exact clocks and inverse costs

A clock $r+k$ is feasible exactly when $k\ge m_r(v)$. Increasing the opening depth can only reduce the minimum, so $M(v)=m_2(v)$. From any one witness, Proposition 5.1 constructs paired progressions at every longer opening and every greater or equal excess. The smaller visitors fill a class $z_0+2^{r+k}t$. The larger starts have a reduced cofactor progression, which supplies arbitrarily large primes in each prescribed reduced class of modulus coprime to six. [Paired progressions](../../lean/MergerProofs/ExactClocks.lean#L153) · [Exact uniform prime clock](../../lean/MergerProofs/ExactClocks.lean#L260)

The first uniform excess at $v=1$ is eight. The pair $1007<1275$ attains it at $r=2$. A nine-step check over 512 residue classes excludes excess seven, and the lifting result excludes every earlier excess. [Explicit progression](../../lean/MergerProofs.lean#L60) · [Sharp minimum](../../lean/MergerProofs.lean#L116)

Let $H(v)$ count the fewest halvings on a path ending at 1 with exactly $v$ odd departures. For any integer $Q\ge1$, at most $4Q$ depths satisfy $2^{v+H(v)}\le Q3^v$. A path consists of a first trip to 1 and $t$ further laps of $1,2,1$. Its starting value is at most $Q(3/4)^t$, and the start and lap count determine the depth. Summing over $t$ gives the count. In particular $m_2(v)-v\log_2 3\to+\infty$. The infimum of admissible linear slopes could still equal $\log_2 3$. [Depth count](../../lean/MergerProofs/InverseCostPacking.lean#L104) · [Eventual excess above the linear bound](../../lean/MergerProofs/InverseCostPacking.lean#L173)

Related work studies inverse costs across ternary roots and smaller visitors to sites on a long rise with a budget of extra odd departures. Here the arrival clock counts all shortcut steps and both starts may vary at each fixed pair of depths. [Worst-root inverse costs](https://rstation.ai/problems/collatz/papers/229) · [Smaller visitors to a long rise](https://rstation.ai/problems/collatz/papers/230)

## Theorems in Lean

| Paper | Public Lean proof |
| --- | --- |
| Opening examples at 1275 and 27 | [A smaller visitor at 2153](../../lean/MergerProofs.lean#L52) · [No smaller visitor at 47](../../lean/MergerProofs.lean#L140) |
| Theorem 1.1, comparison and optimal slope | [Attained maximum](../../lean/MergerProofs/InverseTree.lean#L60) · [Lower bound at depth two](../../lean/MergerProofs/InverseTree.lean#L71) · [Explicit additive error bound](../../lean/MergerProofs/InverseTree.lean#L110) · [Two-sided estimate and limiting coefficient](../../lean/MergerProofs/InverseTree.lean#L205) |
| Theorem 1.2, exact clocks, prime cofactors and halving targets | [Threshold at fixed opening](../../lean/MergerProofs/ExactClocks.lean#L238) · [Depth-two maximum](../../lean/MergerProofs/ExactClocks.lean#L252) · [Prime classes](../../lean/MergerProofs/ExactClocks.lean#L260) · [Prescribed targets](../../lean/MergerProofs/ClockSufficiency.lean#L92) |
| Theorem 1.3, count of depths and divergent excess above the linear bound | [Packing estimate](../../lean/MergerProofs/InverseCostPacking.lean#L104) · [Merger lower bound](../../lean/MergerProofs/InverseCostPacking.lean#L173) |
| Proposition 3.1, reduced progression | [Positive ternary exponent and all sufficiently large cofactors in the class](../../lean/MergerProofs/Construction.lean#L265) |
| Lemma 4.1 and Proposition 4.2, recovery of a path to 1 | [Positive suffix](../../lean/MergerProofs/LowerBound.lean#L307) · [Reverse estimate](../../lean/MergerProofs/InversePaths.lean#L75) |
| Proposition 5.1, simultaneous extension of the opening and visitor clock | [Paired progressions](../../lean/MergerProofs/ExactClocks.lean#L153) |
| Corollary 5.2, the first uniform excess at ternary depth one | [Progression through 2153](../../lean/MergerProofs.lean#L60) · [Exclusion at nine steps](../../lean/MergerProofs.lean#L84) · [Exact minimum](../../lean/MergerProofs.lean#L116) |
| Corollary 6.1, density of depths where the minimum halving cost stays flat | [Exact count](../../lean/MergerProofs/FlatDepths.lean#L26) · [Density identity](../../lean/MergerProofs/FlatDepths.lean#L45) · [Strict threshold](../../lean/MergerProofs/FlatDepths.lean#L68) · [Uniform margin at all depths](../../lean/MergerProofs/FlatDepths.lean#L75) |
| Proposition 6.2, a halving budget at every multiple of one depth | [General criterion](../../lean/MergerProofs/FlatDepths.lean#L86) · [Conditional coefficient below two](../../lean/MergerProofs/FlatDepths.lean#L104) |
| Corollary A.1, finite deadline through depth 24,309 | [Starting integer](../../lean/MergerProofs/FiniteDeadline.lean#L113) · [Halving bound](../../lean/MergerProofs/FiniteDeadline.lean#L121) · [Merger deadline](../../lean/MergerProofs/FiniteDeadline.lean#L134) |

### Replaying Appendix A

The public Lean build checks the finite deadline. To replay the suffix counts independently, run the following Python from the root of this repository. [Build and independent kernel checks](../../README.md#verification)

```python
from pathlib import Path

source = Path("lean/MergerProofs/FiniteDeadline.lean").read_text(encoding="utf-8")
x = int(source.split("def witness21512 ", 1)[1].split(":=", 1)[1].split()[0])
p = 21512
for length in range(36552, 0, -1):
    assert x > 1
    if x % 2:
        assert p > 0 and 15 * length <= 26 * p + 156
        x, p = (3 * x + 1) // 2, p - 1
    else:
        x //= 2
assert (x, p) == (1, 0)
```

## Coverage by checkpoint mergers

Write $C=T^{r+2}x=T^jz$ for the common checkpoint of a larger start $x$ and a smaller positive start $z$. The larger start has exact depths $\nu_2(x+1)=r$ and $\nu_3(x)=v$, and follows the word $K^rJK$. Any subsequent visit from $C$ applies to both starts. In particular, if $C=2^e u$, then $x$ reaches $u$ after $r+2+e$ steps and $z$ reaches it after $j+e$ steps. These are visit times. Earlier visits are allowed. [Common-tail theorem](../../lean/MergerProofs/Coverage.lean#L138)

### An infinite family reaching 1

For every $k\ge0$, the two starts below have the same checkpoint.

$$
T^4(1275+1296k)=T^{10}(1007+1024k)=2153+2187k.
$$

Every larger start in this progression can be excluded as a least counterexample. Its first four iterates all exceed the start. The third, for example, is $1435+1458k$. The smaller visitor supplies a reduction before any forward descent from the larger start. [Both parity words and their lifts](../../lean/MergerProofs/Coverage.lean#L338)

To obtain unconditional convergence, take any $t\ge0$ and set

$$
e=763+1458t,\qquad k=\frac{2^e-2153}{2187}.
$$

Here $2187=3^7$, $2^{763}\equiv2153\pmod{2187}$, and the order of two modulo $2187$ is $1458$. Thus $k$ is a nonnegative integer and the common checkpoint is $2^e$. Both starts reach 1 by the displayed routes, however large $t$ becomes. The same order calculation gives every power of two in this checkpoint progression. [Explicit convergence certificates](../../lean/MergerProofs/Coverage.lean#L359)

### Which tails a fixed clock can reach

In the paper's cofactor progression, write its modulus as $3^a2^{r+2}$ and its first larger start as $x_0$. Put $s=v+a$. The reset has $r+1$ odd inputs, so the parity-word identity gives the **exact image** of this progression at the checkpoint.

$$
x_k=x_0+2^{r+2}3^s k,\qquad
T^{r+2}x_k=C_0+3^{r+s+1}k,\qquad C_0=T^{r+2}x_0,\quad k\ge0.
$$

The last reset step is odd, hence $C_0\equiv2\pmod3$. For every positive $u$ with $3\nmid u$, there is a unique exponent class $e_0\bmod 2\cdot3^{r+s}$ such that $2^e u$ is a checkpoint exactly when $e\equiv e_0$ in this class and $2^e u\ge C_0$. This follows because two generates the units modulo $3^{r+s+1}$. A multiple of three cannot be reached from a reset checkpoint by pure halvings. [Exact exponent criterion](../../lean/MergerProofs/Coverage.lean#L89) · [Progression at the prescribed clock](../../lean/MergerProofs/Coverage.lean#L110)

Fix any lower cutoff $N$ for both starts. A single interval of $2\cdot3^{r+s}$ consecutive halving counts suffices for every unit target $u$. One can choose the interval before seeing $u$. At each $k\ge m_r(v)$ there are pairs with $N<z<x$ and checkpoint $2^eu$ at the visitor's exact clock $r+k$. The subsequent $e$ halvings count toward the visit to $u$. Taking $u=1$ gives genuinely convergent pairs at every feasible clock. The prime-cofactor assertion uses a separate choice of pairs. [Uniform interval](../../lean/MergerProofs/Coverage.lean#L149) · [Exact threshold at a fixed opening](../../lean/MergerProofs/ClockSufficiency.lean#L92)

Let $K(v)$ be the least single excess that works at every opening depth, for every target prime to three and above every cutoff on both starts. Specializing to opening depth two gives the lower bound, and lifting a depth-two minimizing pair gives the upper bound. Thus $K(v)=M(v)=m_2(v)$ for every $v\ge1$. [Exact common threshold](../../lean/MergerProofs/ClockSufficiency.lean#L103)

### An exact finite test at any fixed clock

Let $L=r+2$ and write $(j-r-1)_+=\max(0,j-r-1)$. A period $P$ for the larger starts and a cutoff $B$ where it applies are

$$
\begin{aligned}
P&=2^L3^{\max(v+1,(j-r-1)_+)},\\
B&=1+\max\{2^L(3^j-2^j),\;2^j(3^L-2^L)\}.
\end{aligned}
$$

If $x,y\ge B$ and $x\equiv y\pmod P$, then $x$ has a smaller visitor at clock $j$ if and only if $y$ does, with the same prescribed depths. To see the size constraint, write the affine equations for the two incoming words $w,p$ with odd counts $a,b$ and offsets $c_w,c_p$. At a common endpoint they give

$$
(2^j3^a)x+2^j c_w=(2^L3^b)z+2^L c_p.
$$

Above $B$, the order $z<x$ forces $2^j3^a\le 2^L3^b$. Changing the larger start within its class modulo $P$ preserves integrality of the smaller solution. The bounds on both offsets guarantee that this solution is positive and still strictly smaller. [Affine slope bound](../../lean/MergerProofs/ProgressionCriterion.lean#L32) · [Two-sided periodicity](../../lean/MergerProofs/ProgressionCriterion.lean#L255)

For $r\ge1$, **one ordinary merger anywhere in $[B,B+P)$ is equivalent to arbitrarily large pairs for every allowed halving target**. In particular it suffices to certify an infinite family reaching 1 at that clock. Each test in the block ranges over just $0<z<x$ and uses finite iteration. If the block is empty of mergers, every merger at these depths and this clock has $x<B$. [Finite-window equivalence](../../lean/MergerProofs/Coverage.lean#L280)

### What the least-counterexample argument covers

A smaller positive visitor rules out the larger start as a least counterexample. Strong induction therefore allows all larger starts admitting any chosen collection of merger clocks to be removed from the set one must check. Proving convergence of one endpoint also certifies every start sharing its forward tail. [Least-counterexample exclusion and induction](../../lean/MergerProofs/Coverage.lean#L205)

Conversely, every positive integer $m$ reaches a target prime to three. Halve to its odd part, then apply one odd step. At a single clock with a merger progression, the target theorem produces arbitrarily large pairs which reach that same target. Their size comparison is $z<x$ for the constructed pair. An induction at the original $m$ would require a visitor below $m$ or an independent path to 1. Thus convergence of **all** smaller visitors above any cutoff at just that clock is equivalent to the full Collatz conjecture. Choosing $u=1$ certifies a specific infinite subfamily of those visitors. [Coverage of all positive orbits](../../lean/MergerProofs/Coverage.lean#L228) · [Sufficiency of the smaller visitors](../../lean/MergerProofs/Coverage.lean#L243)

Kenneth M. Monks proved that every nonconstant arithmetic progression meets every positive orbit component. The four-author follow-up gives bounds on inverse paths into progressions. The results here prescribe the two incoming visit times and the halving counts after their common checkpoint. [Monks, Theorem 1.1](https://monks.scranton.edu/content/pubs/SufficiencyRev4.pdf) · [Monks, Monks, Monks and Monks, Theorem 4.1](https://arxiv.org/pdf/1204.3904)

### Binary length during the opening run

If an odd shortcut increases binary length from $m$ to $m+1$, the output starts with the bits $10$. Indeed $2^m\le T(x)<2^m+2^{m-1}$. For $105\to158$ both binary expansions have three zeros. Two consecutive odd shortcuts can also increase length twice, as $59\to89\to134$ shows. The exact count of consecutive odd inputs is $\nu_2(x+1)$. [Binary prefix bound](../../lean/MergerProofs/Runs.lean#L191) · [Odd-run length and endpoint formula](../../lean/MergerProofs/Runs.lean#L174)

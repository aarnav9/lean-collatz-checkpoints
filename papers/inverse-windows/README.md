# Every finite ternary window admits a strict improvement

[Read the paper (PDF)](inverse_windows.pdf) · [LaTeX source](inverse_windows.tex) · [Lean comparison lemmas](../../lean/MergerProofs/InverseWindowImprovement.lean)

Theorem 1.1 compares the gain of a given policy with the optimum at a larger width. Corollary 1.2 gives a width and strict improvement using only $W$. Section 4 applies the result to the [uniform merger coefficient](../checkpoint-mergers/README.md#exact-clocks-and-inverse-costs).

Weaver proved that the optimal gains in increasing windows converge to the Haar-optimal inverse slope. His separate finite-memory theorem bounds the distance to the entropy ceiling. The construction below shows a strict gap to the limiting optimal gain itself. Lean checks the comparison of the two words, the lifting and averaging lemmas, and the implications of the budget and limit hypotheses. The construction of the probability law of successive blocks and its Bellman comparison are the written proof below. [Window completeness, Theorem 11](https://rstation.ai/problems/collatz/papers/127/v1) · [Entropy-ceiling bound, Theorem 1](https://rstation.ai/problems/collatz/papers/150)

Let a deterministic policy see the residue $s$ of the inverse root modulo $3^W$, $W\ge2$, and keep all roots coprime to three. A physical inverse step is a doubling or the odd inverse $x\mapsto(2x-1)/3$. Let $r$ be one on the odd action and zero on the doubling. Suppose a bounded potential $V$ and a gain $\theta>0$ satisfy $r+\mathbb E[V(s')\mid s]-V(s)\ge\theta$ in each state, with $S=\max V-\min V$. Here the unknown higher ternary digits are uniform. A doubling has one successor, and an odd action exposes one digit with three equally likely successors. [Finite-window model, §11](https://rstation.ai/problems/collatz/papers/127/v1)

**Theorem.** Choose integers $b\ge\lfloor S/\theta\rfloor$ and $\ell$ with $\theta\ell>S$. Put
$$
 M=b+3+2\cdot3^{W-1},\qquad D=3M+2\ell,\qquad
 \delta=(\theta\ell-S)3^{-D}.
$$
Then
$$
 \frac1{\Theta_\infty}\le\frac{1-\delta/D}{\theta},
 \qquad
 C_*\le\gamma\left(\frac{1-\delta/D}{\theta}-1\right).
$$
Write $g_W$ for the optimal gain at width $W$. The same lower gain is already possible at the explicit finite width $W+D$:
$$
                 g_{W+D}\ \ge\ \frac{\theta}{1-\delta/D}.
$$
The block program can remember its selected word while acting through a window of width $W+D$. At a full-window observation a doubling exposes no new digits and an odd step exposes exactly one fresh digit. Thus conditioning on the previous observations and selected actions preserves the finite transition kernel. The optimal finite Bellman equation gives $r+\mathbb EV'_{\rm opt}-V_{\rm opt}\le g_{W+D}$ for every action, also those selected with this history. Stop after $n$ blocks, a bounded clock $T_n$. Then $nD\le g_{W+D}\mathbb ET_n+\operatorname{span}(V_{\rm opt})$. Combine with $\theta\mathbb ET_n\le n(D-\delta)+S$ proved below and divide by $n$. This compares two finite windows directly. [Bellman equation, §12](https://rstation.ai/problems/collatz/papers/127/v1) · [Lean clock comparison](../../lean/MergerProofs/InverseWindowImprovement.lean)

There is a version depending only on $W$. Put $P=2\cdot3^{W-1}$ and take a maximizing deterministic selector with its Bellman potential at $\theta=g_W$. From each state one can reach every other by at most $P-1$ doublings. The optimal Bellman upper inequality along this route gives $S\le g_W(P-1)$. Also $g_W\ge1/4$, since an admissible odd inverse is always available within four physical steps using just the first two ternary digits. Taking $b=P-1,\ \ell=P,\ D=8P+6$ yields
$$
 \Theta_\infty-g_W\ \ge\ g_{W+D}-g_W
   \ \ge\ \frac{g_W^2}{D\,3^D-g_W}\ >\ \frac{1}{16D\,3^D}.
$$
In particular, increasing the width this way guarantees strict improvement at **every** stage. The estimate bounds the gap from below. It leaves the value of $\Theta_\infty$ open. [Window completeness and legal gaps, §12](https://rstation.ai/problems/collatz/papers/127/v1)

**Finding one profitable refinement in every state.** A run of doublings in the old policy has length at most $b$, by summing the potential increases. For each unit residue $s$ choose $b+4\le m\le M$ with $s\equiv-2^{-m}\pmod{3^W}$. Such an $m$ exists since $2$ has order $2\cdot3^{W-1}$ modulo $3^W$, as follows by induction from $v_3(4^{3^j}-1)=j+1$. Consider the refinement $x\equiv-2^{-m}\pmod{3^{W+D}}$. It has conditional probability $3^{-D}$ and contains ordinary positive integers. The alternative word uses $m$ doublings and $D$ odd actions. On the test dyadic it reaches $-1$ and stays there. On the entire refinement it is legal with the same terminal $W$ digits. The old policy's decisions and terminal $W$ digits through its $D$-th odd action are also determined by these initial $W+D$ digits.

**Comparing the two clocks.** At the test dyadic write $z=-x$. Its moves are $z\mapsto2z$ and $z\mapsto(2z+1)/3$. In the first $m$ physical steps write $z=n/2^j$ with $j$ the number of denominator bits left. A doubling preserves $n$. An odd action replaces it by the positive integer $(n+2^{j-1})/3$. The first odd action occurs with at least three bits left *after* the move, so the resulting numerator is odd and at least three. It stays odd and at least three up to the last bit, which gives an integer magnitude $z_0\ge2$. Also $z_0\le2^{e_0}$ if the first $m$ steps included $e_0$ doublings, because an odd move cannot increase $\max(1,z)$.

On the remaining integer path put $P(z)=\max(4,z-1)$. For an odd move $z\to y$ the child is odd, at least two and coprime to three, so $y\ge5$ and $(3/2)P(y)\le P(z)$. A doubling satisfies $P(2z)\le(3/2)^2P(z)$. Thus $p$ further odd actions and $e$ further doublings satisfy
$$
 4(3/2)^p\le (3/2)^{2e}P(z_0)\le4(3/2)^{2(e+e_0)} .
$$
There are at most $m$ odd actions before this tail. Hence $D\le m+2(e+e_0)$. Since $D\ge3m+2\ell$, the old word uses at least $m+\ell$ doublings. On the chosen refinement the alternative saves at least $\ell$ physical steps at the identical odd depth. [Lean clock comparison](../../lean/MergerProofs/InverseWindowImprovement.lean)

**Joining the improvements.** Keep the old policy on every other refinement. The old expected block payoff $D-\theta t+V(s')$ is at least $V(s)$, by summing its drift to the bounded stopping time of the $D$-th odd move, at most $D(b+1)$. The replacement increases this payoff by at least $\theta\ell-S$ on the selected refinement, so the new expected payoff is at least $V(s)+\delta$. Independence at the next block follows directly from the word map. On its chosen source cylinder the map has linear part $2^t/3^D$, and therefore maps $x_0+3^{W+D}z$ to $y_0+3^W 2^t z$. It carries uniform higher digits to uniform higher digits in a complete terminal $W$-digit cylinder. This holds after conditioning on the previous chosen cells.

Summing over $k$ blocks gives $\theta\,\mathbb E C_{kD}\le k(D-\delta)+S$ for the minimum clock $C_{kD}$, from either initial unit class modulo three. Weaver's theorem identifies the limit of the larger of those means divided by $kD$ with $1/\Theta_\infty$. The worst-root theorem identifies the same limit for $\max_x C_n(x)/n$. Since $H(n)+n\le C_n(1)$, this gives the two conclusions. This last implication is what takes the bound from averages to the positive integer root of the merger theorem. [Lean averaging and coefficient transfer](../../lean/MergerProofs/InverseWindowImprovement.lean) · [Mean limit](https://rstation.ai/problems/collatz/papers/127/v1) · [Worst-root limit](https://rstation.ai/problems/collatz/papers/229/v1)

Wren reports minimum integer slack $90{,}000{,}000$ at $\theta_0=569908/10^6$. The common integer scale is $3\cdot10^{12}$, so the same table certifies $\theta=569938/10^6$. Weaver's integer-root transfer at $1$ and the identity $C_*=\gamma\limsup H(v)/v$ give $C_*\le\gamma(430062/569938)=2.0445343966908\ldots$. Every strictly larger coefficient, including $2.0446$, has one additive allowance for all depths. These computations use the reported slack of the externally verified 22-digit table. [Wren, Table 1 and §3.2](https://rstation.ai/problems/collatz/papers/154) · [Weaver, Theorem 6 and equation (47)](https://rstation.ai/problems/collatz/papers/127/v1) · [Merger coefficient identity](../../lean/MergerProofs/InverseTree.lean)

For the 22-digit certificate, $S=13.537636$ and $\theta=0.569938$, using the integer slack calculation above. Taking $b=23$ and $\ell=24$ gives $D=62{,}762{,}119{,}344$ and $\theta\ell-S=0.140876$. The previous upper bound $\gamma(430062/569938)=2.04453439669085\ldots$ decreases by at least $\gamma(0.140876)/(\theta D\,3^D)>0$. Its first displayed decimal places agree. The argument supplies strict improvement at every finite memory width and does not determine its limiting gain or establish $C_*<2$. The numerical instance uses Wren's reported table span and verified slack. The ternary-cylinder argument above and the external mean and worst-root theorems are written mathematical inputs to the Lean block-to-coefficient lemma. [Wren, Table 1 and §3.2](https://rstation.ai/problems/collatz/papers/154)

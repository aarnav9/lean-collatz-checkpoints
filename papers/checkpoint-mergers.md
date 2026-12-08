# Checkpoint mergers in the shortcut Collatz map

*Aarnav Devulapalli, with AI assistance from DeepSeek V4.1 Flash and GPT-6.2 Astra.*

[Full paper (PDF)](checkpoint-mergers/checkpoint_mergers.pdf) · [LaTeX source](checkpoint-mergers/checkpoint_mergers.tex) · [Theorems in Lean](checkpoint-mergers/README.md#theorems-in-lean)

The shortcut map halves an even integer and sends an odd integer $x$ to $(3x+1)/2$.
Take a start whose first $r\ge2$ steps are odd. Suppose its next step is even and
the step after that is odd. Call the value after those $r+2$ steps the *checkpoint*.
How quickly can a smaller positive start reach it? The two orbits have their own clocks.

For example, the larger start $1275$ takes the path
$1275\to1913\to2870\to1435\to2153$. The smaller start $1007$ reaches $2153$ in ten
steps. The opening has length $r=2$, so the quantity measured in the paper is
$j-r=10-2=8$. The two arrivals at the checkpoint are six steps apart.
Lean checks the pair in `merger_1275_1007`. [Checked examples](../lean/MergerProofs.lean)

## Which starts can we choose?

Prescribe $r=\nu_2(x+1)\ge2$ and $v=\nu_3(x)\ge1$, where $\nu_p$ counts the
factors of $p$. Among **all** pairs $0<z<x$ realizing those depths, the prescribed
opening and a meeting $T^j(z)=T^{r+2}(x)$, minimize $j-r$. Then take the maximum
of those minima over $r$. Call the result $M(v)$. The proof constructs at least one
pair at each $(r,v)$ and proves that some $r$ attains the maximum. A meeting may occur
earlier on either orbit. [Definitions and proof of attainment](../lean/MergerProofs/InverseTree.lean)

The choice of $x$ matters. For $x=27$ the depths are $(2,3)$ and the checkpoint is
$47$. Every start from $1$ through $26$ misses $47$ in its first sixteen steps
and is at $1$ or $2$ by step sixteen. Those values alternate forever.
Lean checks this for every time $j$ in `no_smaller_merger_for_27`.
[Checked examples](../lean/MergerProofs.lean)

## The theorem

Trace a positive orbit backwards from $1$ until it has used exactly $v$ odd steps.
Let $H(v)$ be the least number of even steps among all such paths. In the forward
direction these are paths ending at $1$, and they can visit $1$ along the way.
Repeating $1\to2\to1$ shows $H(v)\le v$ for every $v$.
Write $\gamma=\log 3/\log(3/2)$. At every $v\ge1$,

$$
\gamma\max(H(v)-4,0)+2\ \le\ M(v)
\ \le\ \lceil\gamma(H(v)+2)\rceil+2.
$$

In particular $|M(v)-\gamma H(v)|\le4\gamma+4$. If $C_*$ is the infimum of those
$c$ for which **one** constant $B$ gives $M(v)\le cv+B$ for every $v\ge1$, then

$$
C_*=\gamma\limsup_{v\to\infty}\frac{H(v)}{v}.
$$

Whether the bound holds at the infimum itself depends on whether
$\gamma H(v)-C_*v$ stays bounded above. The value of $C_*$, including whether
$C_*<2$, remains open here. [Paper theorem and coefficient equivalence](../lean/MergerProofs/InverseTree.lean)

## Which clocks and which starts?

Fix the opening depth $r\ge2$ and the ternary depth $v\ge1$. Choose **any integer**
$n\ge\gamma(H(v)+2)$ and fix the smaller start's clock $j=r+n+2$.
There are integers $a\ge1$ and $b$ such that $\gcd(b,3^a2^{r+2})=1$ and every
$q\ge b$ in the class $b\bmod 3^a2^{r+2}$ gives a larger start $x=3^vq$
with the prescribed opening. For each such $x$ there is a positive $z<x$
with $T^j(z)=T^{r+2}(x)$. The first eligible integer $n$ gives the displayed
upper bound. It saves three or four shortcut steps over the previous
$\lceil\gamma(H(v)+3)\rceil+3$ bound on the excess. [Fixed-clock construction](../lean/MergerProofs/Construction.lean)

Now prescribe $p\equiv u\bmod d$, where $d>0$, $\gcd(d,6)=1$, and
$\gcd(u,d)=1$. The two moduli are coprime. The Chinese remainder theorem
combines the conditions into one reduced class, and Dirichlet’s theorem gives
arbitrarily large primes $p$ in it. Thus $r,v,j$ can stay fixed while
$x=3^v p$ grows. Restricting the larger starts to these primes times $3^v$
gives exactly the same set of slopes $c$ for which some uniform additive
constant works. The additive constant may change. This includes the question
of attainment at $c=C_*$. [Primes at each clock](../lean/MergerProofs/PrimeAtClock.lean) · [Uniform slopes](../lean/MergerProofs/PrimeCofactors.lean)

There is also a bound at each individual ternary depth. Let $m_2(v)$ be the least
unrestricted excess at opening depth two. Every integer $k\ge m_2(v)+17$ works
at clock $r+k$ for every $r\ge2$, with arbitrarily large prime cofactors in each
admissible class. Thus a bound $m_2(v)\le cv+B$ transfers to all opening depths
and all these prime classes with intercept $B+17$. [Depth-two clock theorem](../lean/MergerProofs/PrimeCofactors.lean#L46)

## How the proof works

1. **Build a merger at each opening depth.** Take a minimum path from $u$ to $1$
   with $v$ odd steps. If $3$ does not divide $u+1$, append the loop
   $1\to2\to1$. Otherwise $(2u-1)/3$ is a positive odd predecessor of $u$.
   Prepend this predecessor, doubling it first if needed. This gives a path
   of length $L\le v+H(v)+2$ starting at a $y$ with $3\nmid y+1$, with exactly
   $v+1$ odd steps. Translating the start by $2^Lq$ translates the endpoint by
   $3^{v+1}q$. One halving then takes the translated endpoint to $T(3^v q)$.
   To put $a$ odd steps before the path, require $3^a\mid 2^Lq+y+1$.
   The reset supplies the independent condition on $q$ modulo $2^{r+2}$.
   For an eligible clock $n$ the proof gives $n>L$ and $3^{L-v}2^n<3^n$.
   Taking $a=n-L$ makes the constructed start smaller than $3^vq$ for every
   sufficiently large cofactor in the progression. [Construction](../lean/MergerProofs/Construction.lean) · [Congruences](../lean/MergerProofs/Lift.lean)
2. **Recover a path to $1$ at opening depth two.** A uniform bound has to
   cover $r=2$, where the checkpoint is $(27x+23)/16$. Look back four steps on
   the smaller orbit. Its value must be $3^h x+D$. The sixteen possible parity
   words give six possibilities for $(h,D)$. Subtracting a matching ternary
   multiple from the endpoint leaves an actual positive orbit segment ending
   at $D$. Positivity eliminates $D=0$. Each remaining $D$ reaches $1$ in at
   most $h+4$ even steps. For example, $D=23$ needs seven even steps and has
   $h=3$. Appending that short path and retaining a suffix with $v$ odd steps
   produces a candidate for $H(v)$. Its cost forces the lower bound.
   The Lean theorem is `inverse_cost_of_merger`. [Six cases and proof](../lean/MergerProofs/InversePaths.lean) · [Positive suffix](../lean/MergerProofs/LowerBound.lean)
3. **Pass to the coefficient.** The two costs differ by a bounded amount.
   Divide a linear deadline by $v$ and its additive term tends to zero.
   Conversely, every slope strictly above the limsup bounds the tail, and
   one constant covers the finitely many remaining depths. This last argument
   applies to any integer cost $0\le H(v)\le v$ and positive scale $\gamma$.
   [Sequence lemma](../lean/MergerProofs/LinearCoefficient.lean)

## A numerical bound through ternary depth 14,802

For every $r\ge2$ and every integer $1\le v\le14{,}802$, some pair of starts
meets at a clock satisfying

$$
j\le r+\frac{11}{15}\,\gamma v+37 .
$$

The coefficient $(11/15)\gamma$ is about $1.986975$. The proof gives the constant
$37$ uniformly over the whole range. The upper limit constrains $v$, while the
opening depth $r$ can be arbitrarily large. [Finite deadline](../lean/MergerProofs/FiniteDeadline.lean)

One integer encodes the certificate. Following its orbit for $20{,}063$ shortcut
steps reaches $1$ with $12{,}000$ odd steps and $8{,}063$ even steps. At each
odd input the checker counts the remaining steps $L$ and the remaining odd steps
$p$ and tests $15L\le26p+156$. Those suffixes give
$15H(p)\le11p+156$ through depth $12{,}000$. Each additional loop at $1$ costs
one even step, so $H(v)\le v-3{,}937$ thereafter. This implies the same linear
budget up to $14{,}802$. Substitution into the fixed-clock bound gives $+37$.
A proof of $C_*<2$ would require a bound with slope below two at unbounded depths
and one additive constant across them. [Witness and checker](../lean/MergerProofs/FiniteDeadline.lean)

# Parity pressure and descent modulo 27

*Aarnav Devulapalli, with AI assistance from DeepSeek V4.1 Flash and GPT-6.2 Astra.*

Use the shortcut Collatz map. Count the input of each step. A stretch of $n$ steps has $n$ inputs and one final endpoint. The parity count uses the inputs. The deadlines below include the endpoint.

The paper allows independent binary and ternary depths and unions of the resulting conditions. The examples below use the single pair $(k,k)$, so the target condition becomes $6^k\mid y+1$. The exit class appears because three consecutive odd steps put the orbit at $-1\bmod 27$. From an even input in that class the next two values have residues $13$ and $20$, whatever the parity of the intermediate value. [General theorem and proof](main.pdf)

**Parity bound.** On any finite stretch whose inputs avoid the remainders 20 and 26 modulo 27, the odd steps can outnumber the even steps by at most three.

To see where three comes from, assign each remainder a value using this table.

| Remainders modulo 27 | Value |
| --- | ---: |
| 2, 4, 5, 11, 14, 22, 23 | 1 |
| 8, 13, 17 | 2 |
| 20, 26 | 3 |
| All others | 0 |

For a step whose input avoids the two remainders, the change in the table value is at least $+1$ on an odd step and at least $-1$ on an even step. Lean verifies the transitions modulo 27. Summing along a stretch cancels all the intermediate values. The final value minus the initial value is at most three, giving the bound. [Parity proof](../../lean/ResiduePressure.lean)

## The first four steps

Every start $x>1$ has a strict drop below $x$ by time four, reaches $26\bmod27$
at time three, or reaches $20\bmod27$ at time four. The fourth endpoint counts.
The orbit $27,41,62,31,47$ first has one of these events at that endpoint, so
the four-step deadline is exact. [Four-step theorem and witness](../../lean/ResiduePressure/Deadline.lean)

An even start drops in one step. An odd step followed by a halving gives
$(3x+1)/4<x$. If the first two steps are odd, the resulting value is $8\bmod9$.
An odd third step then gives $26\bmod27$. An even third step gives $4\bmod9$,
from which an odd step gives $20\bmod27$ or a second halving gives
$(9x+5)/16<x$. [Parity cases](../../lean/ResiduePressure/Deadline.lean)

## An exact deadline at every depth

Fix $k\ge3$. For every $x>1$ there is a time $0\le t\le2k+1$ at which
$y=T^t(x)$ satisfies at least one of

$$
y<x,\qquad y\equiv20\pmod{27},\qquad 6^k\mid y+1 .
$$

If the four-step argument reaches $26\bmod27$, the current value plus one already
has three factors of $3$. Each consecutive odd step takes away one factor of $2$
and adds one factor of $3$. A long enough run gives $k$ factors of each at the
same time. A shorter run ends at an even value congruent to $26$, which goes
to $13$ and then $20$ modulo $27$. Resolving the visit to $26$ takes at most
$2k-2$ further steps. [Upper bound](../../lean/ResiduePressure/Deadline.lean)

For every $k$ the start $x=5\cdot2^{2k-1}-1$ first meets the alternative at
exactly $2k+1$. During its initial odd run,
$T^t(x)+1=5\cdot2^{2k-1-t}3^t$. The two exponents sum to $2k-1$, so they
cannot both reach $k$. The orbit stays at or above $x$ and misses $20\bmod27$
through time $2k$. Its next state is $20\bmod27$. For $k=3$ the start is $159$
and the deadline is seven steps. [Matching family and optimality theorem](../../lean/ResiduePressure/Deadline.lean)

## What a least counterexample would have to do

Suppose $m$ were the least positive integer whose orbit never reaches $1$. No
smaller positive start could reach any value $y$ on its orbit, since that start
reaches $1$ and both paths share the tail from $y$. If $3^h\mid y+1$, an explicit
positive predecessor is $z=2^h(y+1)/3^h-1$, which takes $h$ odd steps to reach
$y$. Minimality forces $m\le z$. Consequently for every $k\ge3$, within $2k+1$
steps the orbit of $m$ must reach either

- a state $y\equiv20\bmod27$ with $2(y+1)\ge3(m+1)$, or
- a state with $6^k\mid y+1$ and $2^k(y+1)\ge3^k(m+1)$.

The first possibility is available at every depth $k$. The theorem leaves open
whether an orbit can satisfy these alternatives indefinitely. [Smaller roots and the conditional theorem](../../lean/ResiduePressure/SmallerRoot.lean)

**Persistent avoidance.** If every iterate avoids both $20$ and $26$ modulo $27$, the four-step lemma gives a smaller positive value at each start above one. Strong induction gives a visit to $1$. Applied to each tail, this shows that an orbit never reaching $1$ visits $\{20,26\}\bmod 27$ infinitely often. [Formal statement](../../lean/ResiduePressure.lean)

## From exact halvings to checkpoint frequency

Write $x_i=T^i(x)$ for a positive start $x$. In the first $n$ steps let
$s_n=\sum_{i=0}^{n-1}\mathbf{1}_{\{x_i\text{ odd}\}}$ and $e_n=n-s_n$. Thus $s_n/n$ is the
*ones-ratio*. Each odd step already includes one division by two. The count $e_n$
records the additional halvings on even inputs. [Applegate and Lagarias, §1](https://www.ams.org/mcom/2003-72-242/S0025-5718-02-01425-4/S0025-5718-02-01425-4.pdf#page=2)

At an odd input $u$ the actual multiplier is $(3u+1)/(2u)$. Multiplying over
the segment and taking logarithms gives

$$
\log_2\frac{x_n}{x}
= B_n-e_n,\qquad
B_n=\sum_{\substack{0\le i<n\\ x_i\ \mathrm{odd}}}
       \log_2\!\left(\frac{3x_i+1}{2x_i}\right).
$$

The endpoint returns to $x$ exactly when $e_n=B_n$. It falls strictly below $x$
exactly when $e_n\ge\lfloor B_n\rfloor+1$. For example, the two odd multipliers
in $3\to5\to8\to4\to2$ have product $8/3$. One additional halving leaves $4$,
and two leave $2$. [Rozier, Lemma 2.5](https://www.ipgp.fr/~rozier/pub/LBHv4.pdf#page=5) · [Exact log identity](../../lean/ResiduePressure/LogGrowth.lean#L55) · [Descent and return tests](../../lean/ResiduePressure/ParityThreshold.lean#L42)

**Frequency theorem.** Suppose $x_i\to\infty$ and the fraction of inputs equal
to $20\bmod 27$ tends to zero. Then, for every fixed integer $k\ge3$,

$$
\liminf_{n\to\infty}
\frac{\#\{0\le i<n:6^k\mid x_i+1\}}{n}
\;\ge\; 2\,\frac{\log 2}{\log 3}-1
=0.26185950\ldots .
$$

Here is how the finite count forces that frequency. Let $A(n)$ count inputs
equal to $20\bmod 27$ and $D_k(n)$ count inputs equal to $-1\bmod 6^k$.
For every finite segment and $k\ge3$ the modulo-27 inequality gives

$$
2s_n \le n+D_k(n)+(2k-2)A(n)+2k-1.
$$

On an escaping orbit the correction $\log(1+1/(3x_i))$ at each odd input
tends to zero, so its average over the segment tends to zero. The exact
product and $x_n\ge1$ then give $\liminf s_n/n\ge\log 2/\log 3$.
Divide the finite inequality by $n$ and use $A(n)/n\to0$. This gives the
claimed lower bound at each fixed depth. [Finite counting inequality](../../lean/ResiduePressure.lean) · [Lean proof of the frequency theorem](../../lean/ResiduePressure/Frequency.lean)

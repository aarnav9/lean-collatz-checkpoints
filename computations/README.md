# Finite computations

## Record growth and visits to 20 modulo 27

Theorem 6.1 of the parity-window paper uses an 18-state matrix on the units modulo 27. For an orbit tending to infinity, zero visit frequency at 20 forces a lower record exponent of at least $2.83470918\ldots$. An upper record exponent of at most two forces a lower visit frequency above $0.0121$. [Manuscript and proof](../papers/parity-pressure/main.pdf#page=7) · [Lean finite inequality](../lean/ResiduePressure/TransferPacking.lean#L271)

Run the following command from the repository root. It checks the rational matrix rows, enumerates the simple cycles for the determinant, isolates the positive root and bounds logarithms using rational intervals. It also checks three finite row certificates for decimal visits and computes the stationary mass at 20 under independent parity with odd probability $\log_3 2$. [Exact arithmetic script](orbit_transfer_certificates.py)

~~~sh
python3 computations/orbit_transfer_certificates.py
~~~

## Merger deadlines

For a larger start of opening depth $r$ and ternary depth $v$, let $j$ be the smaller visitor's arrival time. Each orbit below certifies a pair with $j\le r+(11/15)\gamma v+37$ for every $r\ge2$ and every $1\le v\le V$, where $\gamma=\log 3/\log(3/2)$. [Shorter certificate](../lean/MergerProofs/FiniteDeadline.lean#L108) · [Longer certificate](../lean/MergerProofs/FiniteDeadline.lean#L134)

| Shortcut steps to first reach 1 | Odd steps | Even steps | Certified depth $V$ |
| ---: | ---: | ---: | ---: |
| 20,063 | 12,000 | 8,063 | 14,802 |
| 36,552 | 21,512 | 15,040 | 24,309 |

Write $H(v)$ for the fewest even steps on a positive path ending at 1 with $v$ odd steps. At each odd input, let $L$ be the number of remaining steps and $p$ the number of remaining odd steps, including the current step. Both witnesses satisfy $15L\le26p+156$ at every such input. The suffix has $L-p$ even steps, giving $15H(p)\le11p+156$. A complete witness with $o$ odd and $e$ even steps saves $s=o-e$ halvings. Appending laps of $1,2,1$ gives $H(v)\le v-s$ for every $v\ge o$. Thus the same inequality $15H(v)\le11v+156$ extends through $V=\lfloor(15s+156)/4\rfloor$. The general merger bound and $31\gamma<84$ give the stated deadline. [Halving bound](../lean/MergerProofs/FiniteDeadline.lean#L121) · [Conversion to a merger deadline](../lean/MergerProofs/FiniteDeadline.lean#L97)

To replay both witnesses with Python, run this from the repository root.

~~~python
from pathlib import Path

source = Path("lean/MergerProofs/FiniteDeadline.lean").read_text(encoding="utf-8")
for odd, steps, depth in [(12000, 20063, 14802), (21512, 36552, 24309)]:
    definition = source.split(f"def witness{odd} ", 1)[1]
    x = int(definition.split(":=", 1)[1].split()[0])
    p = odd
    for length in range(steps, 0, -1):
        assert x > 1
        if x % 2:
            assert p > 0 and 15 * length <= 26 * p + 156
            x, p = (3 * x + 1) // 2, p - 1
        else:
            x //= 2
    assert (x, p) == (1, 0)
    saving = odd - (steps - odd)
    assert (15 * saving + 156) // 4 == depth
~~~

A benchmark for the search is 248 halvings per 336 odd steps. If a fixed $D$ gave $H(336k)\le248k+D$ for every $k\ge1$, the uniform merger slope would be at most $(31/42)\gamma<2$. Whether one fixed $D$ works for every $k$ remains open. [Conditional block bound](../lean/MergerProofs/FlatDepths.lean#L104)

## First visits modulo 11

Let $S$ consist of the positive integers congruent to $0$, $2$, or $5$ modulo 11. A stage beginning at $x$ allows $b(x)=\lfloor\log_2(x+1)\rfloor$ steps. Check the starting value and the final endpoint. Among $1\le x\le2^{24}$, exactly 96 starts miss $S$ throughout the first stage. All 96 visit $S$ by the end of the second stage. For example, the first ten steps from 1753 end at 139 and step eleven reaches 209 in $S$. The rank for unrestricted positive starts remains either two or three. [Rank criterion and open question](../papers/ranked-first-entry/ranked_first_entry.pdf)

~~~python
target = {0, 2, 5}

def visit_or_endpoint(x):
    allowance = (x + 1).bit_length() - 1
    for _ in range(allowance):
        if x % 11 in target:
            break
        x = (3 * x + 1) // 2 if x % 2 else x // 2
    return x

miss_one = miss_two = 0
for start in range(1, 2**24 + 1):
    end = visit_or_endpoint(start)
    if end % 11 not in target:
        miss_one += 1
        if visit_or_endpoint(end) % 11 not in target:
            miss_two += 1
assert (miss_one, miss_two) == (96, 0)
~~~

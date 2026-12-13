"""Verify transfer bounds for two modular observations with exact arithmetic.

Run from the repository root with python3 computations/orbit_transfer_certificates.py
"""
from fractions import Fraction as F


def log_unit(x, terms=24):
    """Enclose ln(x) for 1 <= x <= 2 by the atanh series and a geometric tail."""
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    partial = sum(2 * z ** (2*j + 1) / (2*j + 1) for j in range(terms))
    tail = 2 * z ** (2*terms + 1) / ((2*terms + 1) * (1 - z*z))
    return partial, partial + tail


def log_two(x):
    """Exact enclosure of log base two, including both endpoints."""
    x = F(x)
    assert x >= 1
    k = 0
    while x >= 2:
        x /= 2
        k += 1
    lo, hi = log_unit(x)
    lo2, hi2 = log_unit(F(2))
    return k + lo/hi2, k + hi/lo2


def check_rate(name, q, a, b, lam, claimed):
    # h = log2(lam) - log2(a)/log2(3) + q*log2(b).
    h_upper = log_two(lam)[1] - log_two(a)[0]/log_two(3)[1] + q*log_two(b)[1]
    h_lower = log_two(lam)[0] - log_two(a)[1]/log_two(3)[0] + q*log_two(b)[0]
    assert 0 < h_lower <= h_upper < 1 / claimed
    print(f"{name}, q={q}, lambda={lam}, record exponent > {claimed}")


def decimal(q, a, b, z, claimed):
    rows = []
    for r in range(5):
        even = z[(3*r) % 5]
        odd = a * z[(3-r) % 5] / (b if r in (1, 3, 4) else 1)
        rows.append((even + odd) / z[r])
    check_rate("last digits 1,3,9", q, a, b, max(rows), claimed)


def unit_edges(r):
    return (14*r) % 27, (14*(3*r+1)) % 27


def checkpoint():
    units = [r for r in range(27) if r % 3]
    z = dict(zip(units, [716662,511849,261348,436861,563828,154629,716958,503147,
                         1475,436278,564974,152377,699555,1000,256921,402651,497723,22430],
                 strict=True))
    a, b = F(19,10), F(512)
    rows = []
    for r in units:
        e, o = unit_edges(r)
        rows.append((z[e] + a*z[o]) / ((b if r == 20 else 1)*z[r]))
    lam = max(rows)
    assert lam == F(116,59)
    # The strict bound holds along any subsequence with this upper frequency.
    check_rate("20 mod 27", F(121,10000), a, b, lam, F(2))


def zero_frequency():
    from collections import Counter

    states = {r for r in range(27) if r % 3 and r != 20}
    cycles = []

    def walk(start, seen, odds):
        for odd, dest in enumerate(unit_edges(seen[-1])):
            if dest == start:
                cycles.append((frozenset(seen), odds + odd))
            elif dest in states and dest > start and dest not in seen:
                walk(start, seen + [dest], odds + odd)

    for start in sorted(states):
        walk(start, [start], 0)
    # Enumerating simple cycles also verifies that all other states are transient.
    core = {1,2,4,7,8,11,14,17,19,22,23,25}
    assert {v for cycle, _ in cycles for v in cycle} == core | {26}
    assert [(s, k) for s, k in cycles if 26 in s] == [(frozenset({26}), 1)]
    for start in core:
        reached = {start}
        for _ in range(len(core)):
            reached |= {v for r in reached for v in unit_edges(r) if v in core}
        assert reached == core
    core_cycles = [(s, k) for s, k in cycles if s <= core]
    # det(zI-M): a collection of j disjoint cycles contributes (-1)^j.
    poly = Counter()

    def expand(i, used, odds, sign):
        if i == len(core_cycles):
            poly[len(core)-len(used), odds] += sign
            return
        expand(i+1, used, odds, sign)
        cycle, count = core_cycles[i]
        if cycle.isdisjoint(used):
            expand(i+1, used | cycle, odds+count, -sign)

    expand(0, set(), 0, 1)
    lengths = (2,3,4,5,8,11)
    expected = {(12,0): 1, **{(12-j,1): -1 for j in lengths}}
    assert {key:z for key,z in poly.items() if z} == expected

    # The crossover s solves sum(s^(-(j-1))) = 1. Its reciprocal entropy
    # exceeds the stated rational cutoff throughout this isolating interval.
    lo, hi = F(1939700562,10**9), F(1939700563,10**9)
    assert sum(lo**(1-j) for j in lengths) > 1 > sum(hi**(1-j) for j in lengths)
    h_hi = (1-1/log_two(F(3))[1])*log_two(hi)[1]
    assert h_hi > 0 and 1/h_hi > F(2834709,10**6)
    print("20 mod 27, zero frequency, certified record exponent lower bound > 2.834709")


def ternary_law():
    """Enclose the stationary distribution by conditioning on the most recent odd step."""
    p_lo, p_hi = F(63092975,10**8), F(63092976,10**8)
    l3, u3 = log_two(F(3))
    assert p_lo < 1/u3 <= 1/l3 < p_hi
    lo = hi = [F(1)]
    for depth in range(1,4):
        q = 3**depth
        period = 2*(q//3)
        new_lo, new_hi = [F(0)]*q, [F(0)]*q
        for j in range(period):
            factor_lo = p_lo*(1-p_hi)**j / (1-(1-p_hi)**period)
            factor_hi = p_hi*(1-p_lo)**j / (1-(1-p_lo)**period)
            inv = pow(2, -(j+1), q)
            for r in range(q//3):
                dest = (3*r+1)*inv % q
                new_lo[dest] += lo[r]*factor_lo
                new_hi[dest] += hi[r]*factor_hi
        lo, hi = new_lo, new_hi
        assert sum(lo) <= 1 <= sum(hi)
    assert F(148367,10**6) < lo[20] <= hi[20] < F(148368,10**6)
    print("stationary law for independent parity with p=log_3(2), mass at 20 mod 27 in (0.148367,0.148368)")


if __name__ == "__main__":
    decimal(F(13,50), F(300), F(5000), [185097,1000,49276,3152,8147], F(1629,1000))
    decimal(F(3,10), F(28,5), F(9), [4113,1000,2369,1312,1095], F(11611,10000))
    decimal(F(1,3), F(21,8), F(11,5), [1679,1000,1348,1080,901], F(10776,10000))
    checkpoint()
    zero_frequency()
    ternary_law()

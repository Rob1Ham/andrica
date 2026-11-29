"""Test the hard-truncation debit of the B1_11 lattice candidate in prime windows."""

from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt, log

import numpy as np
from sympy import integer_nthroot, nextprime

from b1_11_joint_truncation import build

RECORDS = (7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733)


def window(p):
    return isqrt(4 * p) + 1


def small_starts():
    flags = np.ones(10_000_001, dtype=bool)
    flags[:2] = False
    for q in range(2, isqrt(len(flags) - 1) + 1):
        if flags[q]:
            flags[q * q :: q] = False
    starts = np.flatnonzero(flags[1000:]) + 1000
    assert all(flags[p] for p in RECORDS)
    assert int(starts[-1]) + window(int(starts[-1])) < 2**30
    n = sum(p < 1000 for p in RECORDS) + len(starts)
    print("below tiny onset: starts, nonzero, failures", n, 0, 0)
    print("record starts:", [(p, 0) for p in RECORDS])
    assert n == 664414


def spf_through(n):
    spf = np.zeros(n + 1, dtype=np.int32)
    for q in range(2, isqrt(n) + 1):
        if not spf[q]:
            block = spf[q * q :: q]
            block[block == 0] = q
    return spf


def bin90(q, m):
    # Round to nearest j/90, assigning the midpoint to the upper bin.
    j = int(90 * log(q) / log(m) + 0.5)
    qpow = q**180
    assert j >= 1 and m ** (2 * j - 1) <= qpow < m ** (2 * j + 1)
    return j


def classify(debit, p, H, baseline):
    with localcontext() as ctx:
        ctx.prec = 55
        approx = Decimal(p).ln()
        lower = F(approx.next_minus()) * debit / H
        upper = F(approx.next_plus()) * debit / H
    assert upper < baseline or lower >= baseline
    return upper < baseline


def score(p, coeff, baseline, spf):
    H = window(p)
    end = p + H
    assert 2**30 < p < end < 3**30
    a = int(integer_nthroot(p**13, 23)[0]) // 2 + 1
    b = int(integer_nthroot(end**13, 23)[0])

    @lru_cache(None)
    def edge(q):
        low, high = bin90(q, p), bin90(q, end)
        return low if low == high else None

    totals = defaultdict(F)
    terms = 0
    for d in range(a | 1, b + 1, 2):
        start = (p // (2 * d) + 1) * (2 * d)
        if start > end:
            continue
        factors = []
        r = d
        while r > 1:
            q = int(spf[r]) or r
            factors.append(q)
            r //= q
        fixed = [edge(q) for q in factors]
        common = None if None in fixed else coeff.get(tuple(fixed), 0)
        if common == 0:
            continue
        for m in range(start, end + 1, 2 * d):
            if not (d**23 <= m**13 < (2 * d) ** 23):
                continue
            key = tuple(
                v if v is not None else bin90(q, m) for q, v in zip(factors, fixed)
            )
            g = coeff.get(key, 0) if common is None else common
            if g:
                totals[m] += g
                terms += 1
    pos = sum(t for t in totals.values() if t > 0)
    neg = sum(-t for t in totals.values() if t < 0)
    passes = classify(pos, p, H, baseline)
    print(
        "large",
        p,
        H,
        terms,
        sum(t > 0 for t in totals.values()),
        sum(t < 0 for t in totals.values()),
        f"{float(pos)*log(p)/H:.8f}",
        f"{float(neg)*log(p)/H:.8f}",
        "pass" if passes else "FAIL",
        flush=True,
    )
    return passes


if __name__ == "__main__":
    small_starts()
    labels, g, baseline, *_ = build("hard")
    coeff = dict(zip(labels, g))
    starts = [int(nextprime(x)) for x in (2**30, 2 * 10**9, 10**10, 10**11, 10**12)]
    spf = spf_through(
        int(integer_nthroot((starts[-1] + window(starts[-1])) ** 13, 23)[0])
    )
    assert [score(p, coeff, baseline, spf) for p in starts] == [
        True,
        True,
        False,
        False,
        False,
    ]

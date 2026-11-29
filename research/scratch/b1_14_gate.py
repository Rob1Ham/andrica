"""Check the two B1_14 signed coefficient changes at frozen prime starts."""

from bisect import bisect_right
from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import lru_cache
from math import exp, isqrt, log
from sympy import nextprime

from b1_12_window_checks import primes_to, RECORDS
from b1_14_boundary_weights import A0, A_LEFT, B_LEFT, B_RIGHT, NARROW, local_gains

LIMIT = 10**7


@lru_cache(None)
def log_interval(n):
    with localcontext() as ctx:
        ctx.prec = 40
        v = Decimal(n).ln()
        return F(v.next_minus()), F(v.next_plus())


def below(q, p, bound):
    lo, hi = log_interval(q)
    a, b = log_interval(p)
    assert hi < bound * a or lo > bound * b
    return hi < bound * a


def indices(prime, starts, lower, upper):
    def cut(slope):
        lo, hi = 0, len(starts)
        while lo < hi:
            mid = (lo + hi) // 2
            if below(prime, starts[mid], slope):
                hi = mid
            else:
                lo = mid + 1
        return lo

    return cut(upper), cut(lower)


def discrepancy(p, d):
    H = isqrt(4 * p) + 1
    expected = F(H, d)
    hits = (p + H) // d - p // d
    res = hits - expected
    if p > 2**30 and (2 * d) ** 23 <= p**13:
        assert p < 3**30 and d % 2
        res -= (p + H) // (2 * d) - p // (2 * d) - expected / 2
    return res


def pass_gate(p, value, gain):
    lo, hi = log_interval(p)
    H = isqrt(4 * p) + 1
    assert hi * abs(value) < gain * H or lo * abs(value) > gain * H
    return hi * abs(value) < gain * H


def small_gates(primes):
    starts = sorted(set(primes[bisect_right(primes, 999) :]).union(RECORDS))
    assert len(starts) == 664414 and 5**345 > LIMIT**34
    # The small prime in either positive packet is 2 or 3 here. At most
    # one of these two primes can be in the narrow interval at one start.
    qrange = [2, 3]
    rrange = primes[: bisect_right(primes, 2000)]
    assert 2000**1000 > LIMIT**447
    gains = local_gains()
    for case, (left, mult) in enumerate(((A_LEFT, F(1, 4)), (NARROW, F(1)))):
        total = defaultdict(F)
        labels = defaultdict(int)
        for q in qrange:
            left_q, right_q = indices(q, starts, left, A0)
            for r in rrange:
                left_r, right_r = indices(r, starts, B_LEFT, B_RIGHT)
                for i in range(max(left_q, left_r), min(right_q, right_r)):
                    p = starts[i]
                    total[p] += mult * discrepancy(p, q * r)
                    labels[p] += 1
            if case == 1:
                for s in qrange:
                    if s < q:
                        continue
                    left_s, right_s = indices(s, starts, left, A0)
                    for i in range(max(left_q, left_s), min(right_q, right_s)):
                        p = starts[i]
                        total[p] -= discrepancy(p, q * s)
                        labels[p] += 1
        failures = sorted(
            p for p, value in total.items() if not pass_gate(p, value, gains[case])
        )
        record_results = [
            (p, labels.get(p, 0), not pass_gate(p, total.get(p, 0), gains[case]))
            for p in RECORDS
        ]
        worst = max(total, key=lambda p: abs(total[p]) * log(p) / (isqrt(4 * p) + 1))
        print(
            "range case,eligible,nonzero,failed,first,worst,norm",
            case + 1,
            len(labels),
            sum(x != 0 for x in total.values()),
            len(failures),
            failures[:1],
            worst,
            float(abs(total[worst])) * log(worst) / (isqrt(4 * worst) + 1),
        )
        print("records (p,terms,failed)", record_results)


def selected(primes, p, low, high):
    # Approximate only for locating the two neighboring primes; validate boundaries.
    i = bisect_right(primes, exp(float(low) * log(p)))
    j = bisect_right(primes, exp(float(high) * log(p)))
    for idx, slope in ((i, low), (j, high)):
        assert idx > 0 and idx < len(primes)
        assert below(primes[idx - 1], p, slope) and not below(primes[idx], p, slope)
    return primes[i:j]


def large_gates():
    alpha = (A0 + NARROW) / 2
    starts = [
        int(nextprime(int(exp(log(q) / float(alpha))))) for q in (11, 13, 17, 19, 23)
    ]
    assert 2**30 < min(starts) and max(starts) < 3**30
    primes = primes_to(int(exp(float(B_RIGHT) * log(max(starts)))) + 1000)
    for p in starts:
        H = isqrt(4 * p) + 1
        r_list = selected(primes, p, B_LEFT, B_RIGHT)
        for case, (left, mult) in enumerate(((A_LEFT, F(1, 4)), (NARROW, F(1)))):
            qs = selected(primes, p, left, A0)
            assert qs and r_list
            errors = sum(mult * discrepancy(p, q * r) for q in qs for r in r_list)
            if case == 1:
                errors -= sum(
                    discrepancy(p, q * s) for i, q in enumerate(qs) for s in qs[i:]
                )
            print(
                "extra p,case,#q,#r,signed normalized discrepancy,pass",
                p,
                case + 1,
                len(qs),
                len(r_list),
                float(errors) * log(p) / H,
                pass_gate(p, errors, local_gains()[case]),
            )


if __name__ == "__main__":
    small_gates(primes_to(LIMIT))
    large_gates()

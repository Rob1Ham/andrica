"""Exact adaptive CRT phase tests on record-centered shells. Run with python3 -B."""

from fractions import Fraction as F
from itertools import combinations
from math import isqrt, prod

from b1_23_richert_gate import RECORDS, primes_to, root_floor
from b1_25_transfer_gate import factor_interval
from b3_06_large_prime_neighbors import LARGE, log_bounds


def log_interval(x):
    """Rational bounds by powers-of-two reduction and a truncated atanh expansion."""
    power = 0
    while x >= 2:
        power += 1
        x /= 2
    lo, hi = log_bounds(x)
    lo2, hi2 = log_bounds(F(2))
    return lo + power * lo2, hi + power * hi2


def inequalities():
    demand = F(25, 4) * log_interval(F(3))[0] - F(5, 8)
    pool = (
        F(25, 2) * log_interval(F(17, 4))[1] + 4 * log_interval(F(498 * 16, 2 * 34))[1]
    )
    donor_demand = F(16, 5) * log_interval(F(13, 12))[0] - F(256, 1000)
    assert 0 < demand and pool / demand < F(5951, 1000)
    assert donor_demand > F(1366, 10**7)
    print(
        "rationally bounded demand, pool, ratio, donor demand (decimal displays)",
        *(float(v) for v in (demand, pool, pool / demand, donor_demand)),
    )


def shell(x, base):
    starts = [x]
    n = x + 1
    while len(starts) < 8 and n <= 2 * x:
        if all(n % q for q in base if q * q <= n):
            starts.append(n)
        n += 1
    ymax = max(p + 1 + isqrt(4 * p) for p in starts)
    factors = factor_interval(x, ymax - x)
    rows = {}
    benchmark_failures = [0, 0]
    for p in starts:
        h = 1 + isqrt(4 * p)
        low = root_floor(p, 2, 25)
        donor_low = root_floor(p, 3, 10)
        high = root_floor(p, 249, 500) + 1
        top = isqrt(p + h)
        free = set()
        for d in range(high, top + 1):
            free.update(range((-p - 1) % d, h, d))
        residual = []
        residual_all = donor_all = 0
        for i, fs in enumerate(factors[p - x : p - x + h]):
            if i in free or min(fs) <= low:
                continue
            residual_all += 1
            donor_all += min(fs) > donor_low
            if len(fs) == 1:
                continue
            options = {q for q in fs if low < q < high and q <= top}
            assert options
            residual.append(options)
        rows[p] = residual
        log_lo, log_hi = log_interval(F(p))
        for j, (count, benchmark) in enumerate(
            ((residual_all, F("6.24132")), (donor_all, F(".0001366")))
        ):
            if count * log_hi < h * benchmark:
                benchmark_failures[j] += 1
            else:
                assert count * log_lo >= h * benchmark
    results = []
    for capacity in (1, 2):
        donors = starts[:capacity]
        menu = {}
        for p in donors:
            for options in rows[p]:
                for q in options:
                    menu.setdefault(q, set()).add(p % q)
        assert all(len(phases) <= capacity for phases in menu.values())
        supports = {}
        captured = []
        complete = 0
        for p in starts:
            admitted = {q for q, phases in menu.items() if p % q in phases}
            supports[p] = {(q, p % q) for q in admitted}
            hits = sum(bool(options & admitted) for options in rows[p])
            if p in donors:
                assert hits == len(rows[p])
            else:
                captured.append((hits, len(rows[p])))
                complete += bool(rows[p]) and hits == len(rows[p])
        intersections = 0
        for p, r in combinations(starts, 2):
            same = supports[p] & supports[r]
            assert (r - p) % prod(q for q, _ in same) == 0
            intersections += len(same)
        assert sum(map(len, supports.values())) - intersections <= len(
            set.union(*supports.values())
        )
        results.append(
            (
                capacity,
                sum(v for v, _ in captured),
                sum(w for _, w in captured),
                complete,
            )
        )
    return starts, results, benchmark_failures


if __name__ == "__main__":
    inequalities()
    base = primes_to(isqrt(2 * LARGE))
    for x in (*RECORDS, LARGE):
        ps, rs, fails = shell(x, base)
        print(
            x,
            len(ps),
            len(ps) * (len(ps) - 1) // 2,
            "(K,captured,residual,complete non-donors)",
            rs,
            "demand failures",
            fails,
        )

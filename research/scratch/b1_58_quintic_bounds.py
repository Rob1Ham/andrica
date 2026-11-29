"""Outward bounds for the B1_58 quintic debit and exact B1_57 cofactor checks.

Run python3 -B research/scratch/b1_58_quintic_bounds.py (standard library).
Inequality decisions use integers or fractions throughout. The split-divisor
identity uses additive log-grid coordinates. The measured quintic debit uses
separate outward enclosures for the true real logarithms.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import isqrt, prod

from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import LARGE, RECORDS, S, lg
from b1_55_signed_balance import log_interval


def triple_ratio_grid():
    """Bound debit/[g(A)+g(B)] for B≤1/3; B>1/3 has bound 25/48."""
    size = 64

    def decreasing(y):
        return (1 - y) ** 2 * (1 + 2 * y)

    maximum = F(0)
    for i in range(size):
        x0, x1 = F(i, 2 * size), F(i + 1, 2 * size)
        for j in range(size):
            v0, v1 = F(j, size), F(j + 1, size)
            numerator = (1 - x0) * (1 - v0 * x0) * (1 + (1 + v1) * x1)
            numerator *= 1 + v1 + v1**2
            denominator = 3 * (decreasing(x1) + v0**2 * decreasing(v1 * x1))
            maximum = max(maximum, numerator / denominator)
    assert maximum == F(18304968877, 31577440000)
    return max(maximum, F(25, 48))


def pair_integral():
    """Enclose the unordered-pair upper-sieve integral through product exponent 2/5."""
    scale = 10**17
    lower = upper = 0
    for left, right in [(F(1, 3), F(3, 8)), (F(3, 8), F(2, 5))]:
        width = (right - left) / 2048
        for i in range(2048):
            a = left + i * width
            b = a + width
            la = min(1 - 2 * a, F(1, 2) - 2 * a / 3)
            lb = min(1 - 2 * b, F(1, 2) - 2 * b / 3)
            lo = width * 2 * max(0, log_interval(6 * a - 1)[0]) / (b * la)
            hi = width * 2 * log_interval(6 * b - 1)[1] / (a * lb)
            lower += (scale * lo).__floor__()
            upper += (scale * hi).__ceil__()
    return F(lower, scale), F(upper, scale)


def certify():
    ratio = triple_ratio_grid()
    log_lo, log_hi = log_interval(F(11, 7))
    # 60 ∫ t (1-2t) (1-3t)^2/(5/8-t) dt over [1/6,1/3].
    left = F(4015, 1152) - F(3675, 512) * log_hi
    right = F(4015, 1152) - F(3675, 512) * log_lo
    pair_lo, pair_hi = pair_integral()
    # Every quintuple supplies at least three pairs below the 2/5 cutoff.
    quint = F(1080, 3 * 5**5) * pair_hi
    triple = ratio * right
    bound = triple + quint
    assert 0 < left <= right < F(24102, 100000)
    assert 0 < pair_lo <= pair_hi < F(2657, 10000)
    assert bound < F(171, 1000)
    print(
        "64x64 triple cells; rational maximum",
        ratio,
        "triple integral",
        float(left),
        float(right),
        "upper triple debit",
        float(triple),
    )
    print(
        "4096 pair cells; integral enclosure",
        float(pair_lo),
        float(pair_hi),
        "upper quint debit",
        float(quint),
        "combined upper",
        float(bound),
    )


def row_kernel(t, u):
    """Continuous complementary kernel with taper flat on [11/60,49/60]."""
    base = min(1, max(0, 3 * u / 2 - F(1, 4)))
    taper = min(1, 60 * max(0, min(u, 1 - u) - F(1, 6)))

    def positive(v):
        return max(0, 1 - 2 * t - 2 * (1 - t) * v)

    return base - taper * (positive(u) - positive(1 - u)) / (8 * t)


def marked_divisor_sum(t, other_logs):
    total = sum(other_logs)
    result = F(0)
    for count in range(len(other_logs) + 1):
        sign = (-1) ** count
        for subset in combinations(other_logs, count):
            u = F(total - sum(subset), total)
            result += sign * row_kernel(t, u)
    return result


def check_row_identity(n, primes, logs):
    length = sum(logs)
    marked = F(0)
    rows = 0
    for i, (q, x) in enumerate(zip(primes, logs)):
        assert (2 * x < length) == (q * q < n)
        if q * q >= n:
            continue
        others = logs[:i] + logs[i + 1 :]
        t = F(x, length)
        assert row_kernel(t, F(0)) == 0 and row_kernel(t, F(1)) == 1
        if len(primes) == 4:
            m = n // q
            for r in primes:
                if r != q:
                    # Certify the same plateau in the genuine logarithms.
                    assert m**11 <= r**60 <= m**49
            assert all(F(11, 60) <= F(y, sum(others)) <= F(49, 60) for y in others)
        marked += 2 * t * marked_divisor_sum(t, others)
        rows += 1

    target = F(2 * min(logs), length) if len(primes) == 2 else F(0)
    extra_credit = F(0)
    if len(primes) == 4:
        pair_credit = F(0)
        for i, j in combinations(range(4), 2):
            below = (primes[i] * primes[j]) ** 2 < n
            assert below == (2 * (logs[i] + logs[j]) < length)
            if below:
                pair_credit += 1 - F(2 * (logs[i] + logs[j]), length)
        target = -1 - pair_credit
        t = [F(x, length) for x in logs]
        cubic_credit = 24 * prod(t) * sum(1 / (1 - u) ** 3 for u in t)
        assert 0 < cubic_credit <= F(8, 9)
        assert pair_credit == max(1 - 4 * min(t), 4 * max(t) - 1)
        extra_credit = 1 + pair_credit - cubic_credit
        assert extra_credit >= F(1, 9)
    assert marked == target
    return rows, extra_credit


MEASURE_GRID = 10**22


def debit_interval(n, primes, logs):
    """True, rather than additive-grid, quintic debit on triple and quint sites."""
    rank = len(logs)
    if rank not in (3, 5):
        return 0, 0
    length = lg(n)
    lo, hi = prod(logs), prod(x + 1 for x in logs)
    if rank == 3:
        differences = [abs(a - b) for a, b in combinations(logs, 2)]
        lo *= 15 * sum(max(0, d - 1) ** 2 for d in differences)
        hi *= 15 * sum((d + 1) ** 2 for d in differences)
    else:
        assert sum((q * r) ** 5 <= n**2 for q, r in combinations(primes, 2)) >= 3
        lo *= 1080
        hi *= 1080
    return lo * MEASURE_GRID // (length + 1) ** 5, -(-hi * MEASURE_GRID // length**5)


def site_gate():
    totals = Counter()
    witnesses = []
    failures = []
    maximum_width = F(0)
    for p in (*RECORDS, LARGE):
        width = 1 + isqrt(4 * p)
        factors = factor_interval(p, width)
        gap = next(i for i, fs in enumerate(factors) if len(fs) == 1)
        counts = Counter()
        sums = {"full": [0, 0], "gap": [0, 0]}
        for i, fs in enumerate(factors, 1):
            if fs[0] ** 6 <= p or len(set(fs)) != len(fs):
                continue
            n = p + i
            assert prod(fs) == n and len(fs) <= 5
            logs = tuple(lg(q) for q in fs)
            rows, extra = check_row_identity(n, fs, logs)
            lo, hi = debit_interval(n, fs, logs)
            for name in ("full", "gap") if i <= gap else ("full",):
                sums[name][0] += lo
                sums[name][1] += hi
            counts[len(fs)] += 1
            counts["rows"] += rows
            if extra and len(witnesses) < 4:
                witnesses.append((p, n, tuple(fs), round(float(extra), 8)))
        totals.update(counts)
        data = {}
        for name, h in [("full", width), ("gap", gap)]:
            lo, hi = sums[name]
            lower = F(lo * lg(p), h * S * MEASURE_GRID)
            upper = F(hi * (lg(p) + 1), h * S * MEASURE_GRID)
            maximum_width = max(maximum_width, upper - lower)
            if upper >= F(171, 1000):
                assert lower >= F(171, 1000)
                failures.append((p, name))
            data[name] = round(float(upper), 9)
        print(
            "start",
            p,
            "widths",
            width,
            gap,
            "rough ranks 1..5",
            [counts[i] for i in range(1, 6)],
            "literal rows",
            counts["rows"],
            "true quintic debit/N",
            data,
        )
    assert len(witnesses) == 4 and maximum_width < F(1, 10**15)
    print(
        "ranks 1..5", [totals[k] for k in range(1, 6)], "literal rows", totals["rows"]
    )
    print("quartet witnesses (p,n,primes,additional credit over cubic)", witnesses)
    print(
        "finite 0.171 failures among ten full windows and ten true gap interiors",
        failures,
        "maximum arithmetic enclosure width",
        float(maximum_width),
    )


if __name__ == "__main__":
    certify()
    site_gate()

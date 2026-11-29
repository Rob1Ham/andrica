"""Certify the interpolated Richert debit and test its remaining signed Liouville sum."""

from fractions import Fraction as F
from math import isqrt

from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import RECORDS, LARGE, S, lg
from b1_42_reciprocal_sample import mangoldt_sieve

GRID = 10**24
ALPHA = F(1, 4)


def log_interval(x):
    p, q = x.numerator, x.denominator
    return (F(lg(p) - lg(q) - 1, S), F(lg(p) - lg(q) + 1, S))


def certify_margin(alpha):
    z, b, c, end = F(1, 6), F(3, 8), F(5, 8), F(1, 2)
    a = 2 / c
    slope = -8 * alpha
    constant = (12 - 8 * c) * alpha
    bterm = 4 * (alpha - 1) + a - constant * c
    polynomial = (
        constant * (b - z)
        + slope * (b * b - z * z) / 2
        + 4 * alpha * (end - b - (end * end - b * b) / 2)
    )
    # Lower rough bound minus both integrals; integration is exact.
    terms = [
        (2 / c, c / z - 1),
        (-a, b / z),
        (-bterm, (c - z) / (c - b)),
        (-2, end / b),
    ]
    lo = hi = -polynomial
    for factor, value in terms:
        l, u = log_interval(value)
        lo += min(factor * l, factor * u)
        hi += max(factor * l, factor * u)
    return lo, hi


def pair_pool_upper():
    """Outward rectangles for the single debit on unordered prime-factor pairs."""
    left, right = F(1, 3), F(1, 2)
    mesh = (right - left) / 4096
    grid = 10**14
    total = 0
    for i in range(4096):
        a = left + mesh * i
        b = a + mesh
        # (1-2s)/A(s) decreases until 3/8 and is identically 1 afterwards.
        factor = (1 - 2 * a) / (F(1, 2) - 2 * a / 3) if a < F(3, 8) else F(1)
        log_upper = log_interval(6 * b - 1)[1]
        area = mesh * factor * 2 / a * log_upper
        total += -(-area.numerator * grid // area.denominator)
    return F(total, grid)


def kernel_scaled(log_n, log_r, quarters):
    # Four times the interpolated weight k_(quarters/4)(t), with t=log_r/log_n and denominator log_n^3.
    return (log_n - 2 * log_r) * (4 * log_n**2 + 2 * quarters * log_r * (log_n - log_r))


def observe(p, factors, quarters):
    h = len(factors)
    gap = next(i for i, fs in enumerate(factors) if len(fs) == 1)
    endpoints = {gap: "interior", h: "full"}
    totals = [[0, 0] for _ in range(2)]
    counts = [0, 0]
    outcomes = {}
    for i, fs in enumerate(factors, 1):
        if len(set(fs)) == len(fs) and min(fs) ** 6 > p:
            n = p + i
            l = lg(n)
            par = (-1) ** len(fs)
            lower = upper = GRID
            for r in fs:
                if r * r >= n:
                    continue
                v = lg(r)
                # This kernel decreases for 0 <= t <= 1/2.
                dlo = GRID * kernel_scaled(l, v + 1, quarters) // (4 * l**3)
                dhi = -(-GRID * kernel_scaled(l + 1, v, quarters) // (4 * (l + 1) ** 3))
                lower -= dhi
                upper -= dlo
            totals[0][0] += lower
            totals[0][1] += upper
            totals[1][0] += min(par * lower, par * upper)
            totals[1][1] += max(par * lower, par * upper)
            counts[0] += int(len(fs) == 1)
            counts[1] += 1
        if i in endpoints:
            intervals = []
            for values in totals:
                corners = [v * lp for v in values for lp in (lg(p), lg(p) + 1)]
                intervals.append(
                    (F(min(corners), i * GRID * S), F(max(corners), i * GRID * S))
                )
            assert all(u - l < F(1, 10**14) for l, u in intervals)
            # The exact odd-site one-sided weight is bounded above by prime count.
            assert totals[0][0] - totals[1][1] <= 2 * GRID * counts[0]
            outcomes[endpoints[i]] = (*intervals, *counts)
    return outcomes


def main():
    for alpha in [0, ALPHA, 1]:
        lower, upper = certify_margin(F(alpha))
        print("margin", alpha, float(lower), float(upper))
        if alpha == ALPHA:
            assert lower > F(2864, 10000)
            assert upper < F(2865, 10000)
    pool = pair_pool_upper()
    assert pool < F(29665, 100000)
    assert certify_margin(F(0))[0] - pool > F(255, 1000)
    print("Certified pair debit upper", str(pool), float(pool))
    flags, _ = mangoldt_sieve(10_000_000)
    grid = {
        flags.find(b"\x01", 10**e + 9 * i * 10**e // 32)
        for e in range(3, 7)
        for i in range(32)
    }
    grid.add(flags.rfind(b"\x01", 0, 10_000_001))
    starts = sorted(grid | set(RECORDS) | {10_000_019, 1_300_000_003, LARGE})
    assert len(starts) == 141
    panels = {(k, name): [] for k in (0, 1) for name in ("full", "interior")}
    for p in starts:
        factors = factor_interval(p, 1 + isqrt(4 * p))
        for quarters in (0, 1):
            for name, values in observe(p, factors, quarters).items():
                panels[quarters, name].append((p, *values))
    for (quarters, name), rows in panels.items():
        bound = F(5516, 10000) if quarters == 0 else F(2864, 10000)
        proposal = F(55, 100) if quarters == 0 else F(28, 100)
        plain_above = twisted_below = both = 0
        for p, unweighted, twisted, primes, sites in rows:
            plain = unweighted[0] > bound
            target = twisted[1] < proposal
            assert plain or unweighted[1] < bound
            assert target or twisted[0] > proposal
            plain_above += plain
            twisted_below += target
            both += plain and target
            if p in RECORDS or p == LARGE:
                print(
                    "gate",
                    p,
                    name,
                    "alpha",
                    F(quarters, 4),
                    "B/N T/N",
                    float(unweighted[0]),
                    float(twisted[0]),
                    "prime and squarefree rough sites",
                    primes,
                    sites,
                )
        print(
            "panel",
            name,
            "alpha",
            F(quarters, 4),
            "cases",
            len(rows),
            "B above bound",
            plain_above,
            "T below proposal",
            twisted_below,
            "both",
            both,
            "T minimum",
            min((float(row[2][0]), row[0]) for row in rows),
            "T maximum",
            max((float(row[2][1]), row[0]) for row in rows),
        )


if __name__ == "__main__":
    main()

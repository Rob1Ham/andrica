"""Section 6–7 tests for the 14/30 to 15/30 band. Run with NumPy, SciPy and SymPy."""

from bisect import bisect_right
from fractions import Fraction
from itertools import combinations
from math import isqrt, log

import numpy as np
from scipy.integrate import quad
from scipy.optimize import linprog
from sympy import Matrix, linsolve

from wave30_harman_lp_and_kloosterman_type2 import (
    build_harman_sparse_model,
    pinned_for_set,
)


def check_geometry():
    band_lo, band_hi = Fraction(14, 30), Fraction(15, 30)
    nu = band_hi - band_lo
    # The singleton weight -1 on [1/5,2/5] handles the triple and its merger.
    # Seven factors near 1/7 are another residual class. The same sign test fails.
    for parts, expected in [
        ([Fraction(1, 3)] * 3, -2),
        ([Fraction(1, 3), Fraction(2, 3)], 0),
        ([Fraction(1, 7)] * 7, 1),
    ]:
        assert all(
            not band_lo <= sum(s) <= band_hi
            for k in range(1, len(parts)) for s in combinations(parts, k)
        )
        assert 1 - sum(Fraction(1, 5) <= t <= Fraction(2, 5) for t in parts) == expected
    pattern = tuple(Fraction(n, 32) for n in (1, 9, 9, 13))
    assert sum(pattern) == 1 and pattern[0] < nu
    subsums = {sum(s) for k in (1, 2, 3) for s in combinations(pattern, k)}
    assert all(not band_lo <= s <= band_hi for s in subsums)
    divisor = pattern[1] + pattern[2]
    for gamma in (Fraction(13, 23), Fraction(17, 30), Fraction(585, 1000)):
        assert max(pattern) < 1 - gamma
        assert divisor <= gamma < divisor + pattern[0]
    integral, _ = quad(
        lambda t: log(0.4 / (0.6 - t)) / (3 * t * (1 - t)), 0.2, 0.4
    )
    print(f"Ordered triple integral {integral:.12f}, upper bound on C^- {1-2*integral:.12f}")
    pair_loss, _ = quad(lambda t: log(t-1) / (t * (1-t/30)), 2, 6)
    # Integrate a rational lower bound. On each cell the logarithm increases
    # and the reciprocal denominator decreases. The positive atanh series at
    # the left endpoint gives a rational underestimate of log(left - 1).
    width = Fraction(1, 32)
    lower = Fraction(0)
    for i in range(128):
        left = 2 + i * width
        right = left + width
        z = (left - 2) / left
        log_lower = 2 * sum(z ** (2*j + 1) / (2*j + 1) for j in range(6))
        lower += width * log_lower / (right * (1 - right/30))
    assert lower > Fraction(11, 10)
    print(f"Pair sector loss {pair_loss:.12f}, certified > 1.10; "
          f"necessary pair-weight integral > K+2J-1 = {pair_loss + 2*integral - 1:.12f}")


def check_finite_countermodel():
    parts, reference, _, _, masks, rows = build_harman_sparse_model(
        30, theta_arb_I=Fraction(13, 23), theta_smooth_I=Fraction(2, 3)
    )
    band = pinned_for_set(parts, masks, 30, [14, 15], include_t128_half=True)
    fixed_band = {i for i, p in enumerate(parts) if band[i] and len(p) <= 4}
    triples = {i for i, p in enumerate(parts) if len(p) == 3 and 6 <= min(p) and max(p) <= 12}
    assert not triples & fixed_band
    # Outside this small system we leave every class at its reference mass.
    pinned = fixed_band | triples
    adjustable = [
        i for i, p in enumerate(parts)
        if i not in pinned and p.count(1) <= 1 and p.count(2) <= 2 and len(p) <= 7
    ]
    column = {i: j for j, i in enumerate(adjustable)}
    restricted = []
    targets = []
    for row in rows:
        entries = [(column[i], coeff) for i, coeff in row if i in column]
        if entries:
            vector = [0] * len(adjustable)
            for j, coeff in entries:
                vector[j] = coeff
            restricted.append(vector)
            targets.append(sum(coeff * reference[adjustable[j]] for j, coeff in entries))
    cost = [int(parts[i] == (30,)) for i in adjustable]
    result = linprog(
        cost, A_eq=restricted, b_eq=[float(b) for b in targets], method="highs",
        options={"dual_feasibility_tolerance": 1e-9, "primal_feasibility_tolerance": 1e-9},
    )
    assert result.success and result.fun == 0
    support = np.flatnonzero(result.x > 1e-12).tolist()
    reduced = Matrix([[row[j] for j in support] for row in restricted])
    solution, = linsolve((reduced, Matrix(targets)))
    assert all(m.is_Rational for m in solution)
    masses = reference.copy()
    for i in adjustable:
        masses[i] = Fraction(0)
    for j, m in zip(support, solution, strict=True):
        masses[adjustable[j]] = Fraction(int(m.p), int(m.q))

    assert min(masses) >= 0 and masses[parts.index((30,))] == 0
    assert all(masses[i] == reference[i] for i in fixed_band | triples)
    for row in rows:
        assert sum(coeff * (masses[i] - reference[i]) for i, coeff in row) == 0
    print(f"{len(parts)} classes, {len(rows)} Type I rows, {len(fixed_band)} fixed band classes, "
          f"{len(triples)} additional fixed triple classes, exact prime mass zero")


def primes_through(limit):
    flags = bytearray(b"\x01") * (limit + 1)
    flags[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p*p::p] = b"\x00" * ((limit - p*p) // p + 1)
    return [p for p in range(2, limit + 1) if flags[p]]


def check_windows():
    limit = 10_000_000
    upper = limit + isqrt(4 * limit) + 1
    primes = primes_through(limit)
    small = [q for q in primes if q**5 <= upper**2]
    products = sorted(
        m for q, r, s in combinations(small, 3)
        if (m := q*r*s) <= upper and q**5 >= m and s**5 <= m*m
    )
    records = {7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733}
    evaluated = failures = 0
    last_failure = None
    closest = float("inf")
    record_counts = {}
    for p in primes:
        if p < 1000 and p not in records:
            continue
        length = isqrt(4 * p) + 1
        count = bisect_right(products, p + length) - bisect_right(products, p)
        score = count * log(p) / length
        closest = min(closest, abs(score - 1 / 20))
        if score < 1 / 20:
            failures += 1
            last_failure = (p, count, length, score)
        evaluated += 1
        if p in records:
            record_counts[p] = count
    assert set(record_counts) == records and closest > 1e-12
    print(f"{evaluated} windows, {failures} failures, last failure {last_failure}, "
          f"closest distance to cutoff {closest:.10g}")
    print("Record start -> distinct-prime triple count:", record_counts)


if __name__ == "__main__":
    check_geometry()
    check_finite_countermodel()
    check_windows()

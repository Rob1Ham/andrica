"""Optimize lower weights over exact section-7 residual factor lattices.

SciPy selects primal/dual points. Integer and rational arithmetic then certifies
feasibility and an optimal-value enclosure, independently of solver tolerances.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import ceil, factorial, floor, prod

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix


def residual_patterns(n):
    """All positive N-lattice refinements in R and all their coagulations."""
    assert n % 30 == 0
    forbidden = sum(1 << v for v in range(7 * n // 15, 8 * n // 15 + 1))
    seeds = []

    def visit(parts, remaining, start, bits):
        if not remaining:
            seeds.append(parts)
            return
        for v in range(start, min(remaining, (10 * n - 1) // 23) + 1):
            extended = bits | bits << v
            if not extended & forbidden:
                visit(parts + (v,), remaining - v, v, extended)

    visit((), n, 1, 1)
    seen = set(seeds)
    queue = seeds.copy()
    while queue:
        parts = queue.pop()
        for i, j in combinations(range(len(parts)), 2):
            if i and parts[i - 1] == parts[i] or j > i + 1 and parts[j - 1] == parts[j]:
                continue
            merged = tuple(
                sorted(
                    parts[:i]
                    + parts[i + 1 : j]
                    + parts[j + 1 :]
                    + (parts[i] + parts[j],)
                )
            )
            if merged not in seen:
                seen.add(merged)
                queue.append(merged)
    rough_patterns = sorted(p for p in seen if len(p) > 1 and 30 * p[0] >= n)
    bad_completions = set()
    for p in seen:
        tiny = sum(v for v in p if 30 * v < n)
        if not tiny:
            continue
        rough = tuple(v for v in p if 30 * v >= n)
        for length in range(1, len(rough) + 1):
            for key in combinations(rough, length):
                total = sum(key)
                if 23 * total <= 13 * n < 23 * (total + tiny):
                    bad_completions.add(key)
    return rough_patterns, bad_completions


def setup(n, patterns, degree, cross, support, bad_completions):
    """Subset multiplicities, permutation masses and the chosen weight support."""
    labels = {}
    rows = []
    mass = []
    for p in patterns:
        entries = Counter()
        for length in range(1, min(degree, len(p)) + 1):
            for key in combinations(p, length):
                if 23 * sum(key) > 13 * n or (
                    support == "low" and 15 * sum(key) >= 7 * n
                ):
                    continue
                if key in bad_completions and (
                    support == "lattice"
                    or (isinstance(support, int) and length > support)
                    or (support == "pairs" and length != 2)
                ):
                    continue
                if length == 2 and not cross and 15 * (2 * key[0] + key[1]) > 8 * n:
                    continue
                column = labels.setdefault(key, len(labels))
                entries[column] += 1
        rows.append(entries)
        mass.append(
            Fraction(n, prod(p) * prod(factorial(m) for m in Counter(p).values()))
        )
    return list(labels), rows, mass


def exact_dual(rows, weights, hints):
    """Solve A'y=c on the numerical support, rechecking every rational row."""
    active = [i for i, d in enumerate(hints) if -d > 1e-12]
    equations = [{} for _ in weights]
    for j, i in enumerate(active):
        for column, coeff in rows[i].items():
            equations[column][j] = Fraction(coeff)
    pivots = {}
    for coeffs, target in sorted(zip(equations, weights), key=lambda r: len(r[0])):
        while coeffs:
            j = min(coeffs)
            value = coeffs.pop(j)
            if j not in pivots:
                pivots[j] = ({v: t / value for v, t in coeffs.items()}, target / value)
                break
            other, right = pivots[j]
            target -= value * right
            for v, t in other.items():
                new = coeffs.get(v, 0) - value * t
                if new:
                    coeffs[v] = new
                else:
                    coeffs.pop(v, None)
        else:
            assert target == 0, "numerical support cannot balance the objective"
    assert len(pivots) == len(active)
    solution = [Fraction(0)] * len(active)
    for j in sorted(pivots, reverse=True):
        coeffs, target = pivots[j]
        solution[j] = target - sum(t * solution[v] for v, t in coeffs.items())
    assert min(solution) >= 0
    balance = weights.copy()
    for i, y in zip(active, solution):
        for col, a in rows[i].items():
            balance[col] -= a * y
    assert not any(balance)
    return sum(solution), len(active)


def certificate(n, patterns, degree, cross, support, bad_completions):
    labels, rows, masses = setup(n, patterns, degree, cross, support, bad_completions)
    weights = [Fraction(0)] * len(labels)
    row_idx, column_idx, values = [], [], []
    for i, (row, mu) in enumerate(zip(rows, masses)):
        for j, coefficient in row.items():
            weights[j] += mu * coefficient
            row_idx.append(i)
            column_idx.append(j)
            values.append(coefficient)
    matrix = csr_matrix((values, (row_idx, column_idx)), shape=(len(rows), len(labels)))
    result = linprog(
        -np.array([float(c) for c in weights]),
        A_ub=matrix,
        b_ub=-np.ones(len(rows)),
        bounds=(None, None),
        method="highs",
        options={
            "primal_feasibility_tolerance": 1e-9,
            "dual_feasibility_tolerance": 1e-9,
        },
    )
    assert result.success, result.message

    scale = 10**10
    primal = [Fraction(round(x * scale), scale) for x in result.x]
    residuals = [1 + sum(a * primal[j] for j, a in row.items()) for row in rows]
    # A convex combination with the all-singletons -2 weight repairs rounding.
    # Each residual has at least one singleton of total less than 7/15.
    excess = max(0, max(residuals))
    if excess:
        primal = [
            (g + excess * (-2 if len(key) == 1 else 0)) / (1 + excess)
            for key, g in zip(labels, primal)
        ]
        residuals = [1 + sum(a * primal[j] for j, a in row.items()) for row in rows]
    assert max(residuals) <= 0
    lower = 1 + sum(mu * h for mu, h in zip(masses, residuals))

    dual_sum, entries = exact_dual(rows, weights, result.ineqlin.marginals)
    upper = 1 + sum(masses) - dual_sum
    assert lower <= upper and upper - lower < Fraction(1, 100_000)
    # Display outward, six-decimal bounds using integer quantization.
    scale = 10**6
    low = floor(lower * scale) / scale
    high = ceil(upper * scale) / scale
    print(
        n,
        len(rows),
        len(labels),
        degree,
        cross,
        support,
        entries,
        f"[{low:.6f}, {high:.6f}]",
        flush=True,
    )
    return lower, upper


if __name__ == "__main__":
    for n in (30, 60, 90):
        patterns, bad_completions = residual_patterns(n)
        for degree, cross in (
            (2, True),
            (3, False),
            (3, True),
            (max(map(len, patterns)), True),
        ):
            certificate(n, patterns, degree, cross, "low", bad_completions)
        for support in (
            ("lattice", "relaxed")
            if n == 30
            else ("lattice", 1, "pairs", 2, 3, 4, "relaxed")
        ):
            certificate(
                n, patterns, max(map(len, patterns)), True, support, bad_completions
            )

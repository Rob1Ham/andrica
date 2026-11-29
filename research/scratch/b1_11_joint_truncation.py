"""Exact denominator-90 checks of a joint tiny-cofactor truncation."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from math import factorial, prod

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

import b1_09_weight_search as prev

N = 90


def all_coagulations():
    def visit(remaining, smallest, bits, parts):
        if not remaining:
            yield parts
        for v in range(smallest, min(39, remaining) + 1):
            shifted = bits | (bits << v)
            if not shifted & band:
                yield from visit(remaining - v, v, shifted, parts + (v,))

    band = sum(1 << i for i in range(42, 49))
    queue = list(visit(N, 1, 1, ()))
    all_parts = set(queue)
    while queue:
        p = queue.pop()
        choices = set(combinations(p, 2))
        for a, b in choices:
            left = list(p)
            left.remove(a)
            left.remove(b)
            key = tuple(sorted(left + [a + b]))
            if key not in all_parts:
                all_parts.add(key)
                queue.append(key)
    return sorted(p for p in all_parts if len(p) > 1)


def mass(p):
    return F(N, prod(p) * prod(factorial(m) for m in Counter(p).values()))


def lp(rows, masses, num, rhs):
    weights = [F(0)] * num
    ii, jj, vv = [], [], []
    for i, (row, m) in enumerate(zip(rows, masses)):
        for j, a in row.items():
            weights[j] += m * a
            ii.append(i)
            jj.append(j)
            vv.append(a)
    matrix = csr_matrix((vv, (ii, jj)), shape=(len(rows), num))
    res = linprog(
        -np.array([float(c) for c in weights]),
        A_ub=matrix,
        b_ub=rhs,
        bounds=(None, None),
        method="highs",
        options={
            "primal_feasibility_tolerance": 1e-9,
            "dual_feasibility_tolerance": 1e-9,
        },
    )
    assert res.success, res.message
    return res, weights


def build(mode, complete=False):
    rough, bad = prev.residual_patterns(N)
    labels, rows, masses = prev.setup(
        N, rough, max(map(len, rough)), True, "relaxed" if complete else 3, bad
    )
    rhs = [-1] * len(rows)
    source = Path(__file__).with_name("b1_11_weight.tsv")
    fixed = {}
    for line in source.read_text().splitlines()[1:]:
        coordinates, numerator = line.split("\t")
        key = tuple(int(v) for v in coordinates.split(","))
        assert key not in fixed
        fixed[key] = F(int(numerator), 22620)
    assert len(fixed) == 1538 and set(fixed) <= set(labels)
    g = [fixed.get(k, F(0)) for k in labels]
    signs = [1 + sum(a * g[j] for j, a in row.items()) for row in rows]
    assert max(signs) <= 0
    original = 1 + sum(mu * h for mu, h in zip(masses, signs))
    assert F(59096, 10**6) <= original < F(59097, 10**6)
    # Tags on correction variables prevent overlap with bare rough labels.
    index = {key: j for j, key in enumerate(labels)}
    excluded = {key: j for key, j in index.items() if key in bad}
    assert {sum(key) for key in excluded} == {49, 50}
    extras = {
        key: len(labels) + i
        for i, key in enumerate(k for k in excluded if sum(k) == 49)
    }
    all_parts = all_coagulations()
    assert [p for p in all_parts if min(p) >= 3] == rough
    mixed = [p for p in all_parts if min(p) < 3]
    max_degree = max(map(len, excluded))
    mixed_rows = []
    hard = []
    for p in mixed:
        big = tuple(t for t in p if t >= 3)
        row = Counter()
        for k in range(1, 1 + min(len(big), max_degree)):
            for key in combinations(big, k):
                if key not in excluded:
                    continue
                j = excluded[key]
                row[j] += 1
                if key in extras and p.count(1):
                    if mode == "hard":
                        row[j] -= p.count(1)
                    else:
                        row[extras[key]] += p.count(1)
        mixed_rows.append({j: a for j, a in row.items() if a})
        if mode == "hard":
            hard.append(sum(g[j] * a for j, a in row.items()))
    print(
        "original",
        float(original),
        "max abs",
        float(max(map(abs, g))),
        "nonzero G2",
        sum(g[j] != 0 for j in excluded.values()),
        "rows (rough, mixed)",
        len(rough),
        len(mixed),
        flush=True,
    )
    if hard:
        positive = sum(mass(p) * max(z, 0) for p, z in zip(mixed, hard))
        negative = sum(mass(p) * max(-z, 0) for p, z in zip(mixed, hard))
        i = max(range(len(mixed)), key=lambda i: hard[i])
        print(
            "mixed mass gains/loss, peak violation",
            float(positive),
            float(negative),
            mixed[i],
            hard[i],
            flush=True,
        )
        assert sum(h > 0 for h in hard) == 3013 and sum(h < 0 for h in hard) == 1367
        witness = (1, 9, 10, 30, 40)
        fine = (1, 9, 10, 20, 20, 30)
        assert hard[mixed.index(witness)] == 1
        assert max(fine) * 23 < 10 * N and sum(fine) == N
        assert not any(
            42 <= sum(sub) <= 48
            for k in range(1, len(fine))
            for sub in combinations(fine, k)
        )
        assert labels[excluded[(10, 40)]] == (10, 40) and g[excluded[(10, 40)]] == 1
        print(
            "positive and negative mixed rows",
            sum(h > 0 for h in hard),
            sum(h < 0 for h in hard),
            flush=True,
        )
    return labels, g, original, rows, masses, rhs, mixed, mixed_rows, extras


def run(mode, complete=False):
    labels, g, original, rows, masses, rhs, mixed, mixed_rows, extras = build(
        mode, complete
    )
    # Combine duplicate coefficient rows exactly. The subsets have identical sign.
    combined = Counter()
    for p, row in zip(mixed, mixed_rows):
        if row:
            combined[tuple(sorted(row.items()))] += mass(p)
    print("distinct nonzero mixed rows", len(combined), flush=True)
    all_rows = rows + [dict(key) for key in combined]
    all_masses = masses + list(combined.values())
    all_rhs = rhs + [0] * len(combined)
    num = len(labels) + (len(extras) if mode == "free" else 0)
    if mode == "free":
        blocked = [
            row
            for row in combined
            if all(j < len(labels) for j, a in row)
            and sum(g[j] * a for j, a in row) > 0
        ]
        assert blocked
        if not complete:
            witness = (1, 9, 10, 30, 40)
            wi = mixed.index(witness)
            witness_row = mixed_rows[wi]
            assert all(j < len(labels) for j in witness_row)
            assert sum(g[j] * a for j, a in witness_row.items()) == 1
            assert (
                sum(
                    1
                    for row in mixed_rows
                    if all(j < len(labels) for j in row)
                    and sum(g[j] * a for j, a in row.items()) > 0
                )
                == 16
            )
        print(
            "unrepairable fixed-g no-correction distinct nonzero rows",
            len(blocked),
            flush=True,
        )
    res, weights = lp(all_rows, all_masses, num, all_rhs)
    # For two RHS values reconstruct the dual and its separate rough total.
    y = exact_mixed_dual(all_rows, weights, res.ineqlin.marginals)
    upper = 1 + sum(masses) - sum(y[: len(rows)])
    print(
        mode,
        "all rough degrees" if complete else "G2 degrees up to three",
        "unrestricted joint optimum upper",
        float(upper),
        "weights",
        num,
        flush=True,
    )
    cap = -46265 if complete else (-97156 if mode == "hard" else -46271)
    assert upper < F(cap, 10**6)
    return labels, g, original


def exact_mixed_dual(rows, weights, hints):
    # Same exact elimination as B1_09. Return the full dual to include 0 RHS rows.
    active = [i for i, h in enumerate(hints) if -h > 1e-12]
    equations = [{} for _ in weights]
    for j, i in enumerate(active):
        for c, v in rows[i].items():
            equations[c][j] = F(v)
    pivots = {}
    for left, right in sorted(zip(equations, weights), key=lambda e: len(e[0])):
        while left:
            j = min(left)
            a = left.pop(j)
            if j not in pivots:
                pivots[j] = ({k: v / a for k, v in left.items()}, right / a)
                break
            row, x = pivots[j]
            right -= a * x
            for k, v in row.items():
                t = left.get(k, 0) - a * v
                if t:
                    left[k] = t
                else:
                    left.pop(k, None)
        else:
            assert right == 0
    assert len(pivots) == len(active)
    vals = [F(0)] * len(active)
    for j in sorted(pivots, reverse=True):
        row, x = pivots[j]
        vals[j] = x - sum(v * vals[k] for k, v in row.items())
    assert min(vals) >= 0
    y = [F(0)] * len(rows)
    balance = weights.copy()
    for i, x in zip(active, vals):
        y[i] = x
        for k, a in rows[i].items():
            balance[k] -= a * x
    assert not any(balance)
    return y


if __name__ == "__main__":
    run("hard")
    run("free")
    run("free", True)

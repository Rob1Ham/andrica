"""Upper bounds for continuous signed weights constant on nearest-1/90 cells.

The only numerical optimization step selects a dual support. The imported verifier
reconstructs and validates the dual using rational arithmetic. Python, NumPy, SciPy.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, groupby, islice
from math import factorial, floor, prod

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

from b1_08_complete_weight import ordered_cells, eulerian
from b1_09_weight_search import exact_dual, residual_patterns, setup

MASS_SCALE = 10**11


def partitions(total, length, minimum=3):
    if length == 1:
        if total >= minimum:
            yield (total,)
        return
    for first in range(minimum, total//length+1):
        for rest in partitions(total-first, length-1, first):
            yield (first, *rest)


def has_refinement(xs, denominator):
    """Split the greatest coordinate into up to five equal parts and check R."""
    if 30 * min(xs) < denominator:
        return False
    for pieces in range(1, 6):
        parts = [pieces*x for x in xs[:-1]] + [xs[-1]]*pieces
        scale = pieces*denominator
        if 23*max(parts) >= 10*scale:
            continue
        sums = {0}
        for a in parts:
            sums |= {s+a for s in sums}
        if all(15*s < 7*scale or 15*s > 8*scale for s in sums):
            return True
    return False


def point_rows(dimensions, column):
    for k in dimensions:
        for delta in (-1, 1):
            den = 90*k
            for bins in partitions(90+delta, k):
                xs = tuple(k*j-delta for j in bins)
                if not has_refinement(xs, den):
                    continue
                row = Counter()
                for size in range(1, k):
                    for indices in combinations(range(k), size):
                        if 23*sum(xs[i] for i in indices) <= 13*den:
                            j = column(tuple(bins[i] for i in indices))
                            if j is not None:
                                row[j] += 1
                yield row


def inner_cells(low, height, mesh):
    """Certify a refinement throughout each open slice of a mesh cube."""
    k = low.shape[1]
    high = low+1
    inside = np.zeros(len(low), dtype=bool)
    for pieces in range(1, 5):
        good = (23*high[:, -1] <= 10*pieces*mesh) & (23*high[:, -2] <= 10*mesh)
        for size in range(k):
            for subset in combinations(range(k-1), size):
                for number in range(pieces+1):
                    if (size, number) in ((0, 0), (k-1, pieces)):
                        continue
                    w = np.zeros(k, dtype=np.int64)
                    w[list(subset)] = pieces
                    w[-1] = number
                    order = np.sort(w)
                    origin = (low*w).sum(axis=1)
                    smallest = origin+np.r_[0, np.cumsum(order)][height]
                    largest = origin+np.r_[0, np.cumsum(order[::-1])][height]
                    good &= (15*largest <= 7*mesh*pieces) | (15*smallest >= 8*mesh*pieces)
        inside |= good
    return inside


def add_cell_masses(k, mesh, masses, column):
    assert mesh % 180 == 0
    seq = iter(ordered_cells(mesh, k))
    for batch in iter(lambda: list(islice(seq, 30000)), []):
        low = np.array(batch, dtype=np.int64)
        height = mesh-low.sum(axis=1)
        bins = (180*low+mesh)//(2*mesh)
        inside = inner_cells(low, height, mesh)
        subsets = []
        for size in range(1, k):
            for indices in combinations(range(k), size):
                start = low[:, indices].sum(axis=1)
                lo = start+np.maximum(0, height-(k-size))
                hi = start+np.minimum(size, height)
                inside &= (23*hi <= 13*mesh) | (23*lo >= 13*mesh)
                subsets.append((indices, 23*hi <= 13*mesh))
        for i in np.flatnonzero(inside):
            row = Counter()
            for indices, active in subsets:
                if active[i]:
                    j = column(tuple(bins[i, v] for v in indices))
                    if j is not None:
                        row[j] += 1
            ties = prod(factorial(len(list(g))) for _, g in groupby(low[i]))
            den = prod(int(v)+1 for v in low[i])*factorial(k-1)*ties
            num = MASS_SCALE*mesh*eulerian(k-1, int(height[i])-1)
            masses[tuple(sorted(row.items()))] += num//den


def certify(original_basis, patterns, forbidden):
    cols = {}
    if original_basis:
        labels, _, _ = setup(90, patterns, 9, True, 3, forbidden)
        cols.update((key, j) for j, key in enumerate(labels))
        column = cols.get
        dimensions = (3, 4)
        meshes = ((2, 900), (3, 900))
    else:
        def column(key):
            if key in forbidden:
                return None
            return cols.setdefault(key, len(cols))
        dimensions = (3, 4, 5, 6)
        meshes = ((2, 900), (3, 900), (4, 360))

    points = list(point_rows(dimensions, column))
    masses = Counter()
    for k, mesh in meshes:
        add_cell_masses(k, mesh, masses, column)
    rows = [dict(row) for row in masses] + points
    weights = [Fraction(0)]*len(cols)
    for row, amount in masses.items():
        mass = Fraction(amount, MASS_SCALE)
        for j, multiplicity in row:
            weights[j] += multiplicity*mass
    A = csr_matrix(([a for row in rows for a in row.values()],
                    [j for row in rows for j in row],
                    [0, *np.cumsum([len(row) for row in rows])]),
                   shape=(len(rows), len(cols)))
    result = linprog(-np.array(weights, dtype=float), A_ub=A, b_ub=-np.ones(len(rows)),
                     bounds=(None,None), options={'primal_feasibility_tolerance':1e-9,
                                                   'dual_feasibility_tolerance':1e-9})
    assert result.success, result.message
    dual, active = exact_dual(rows, weights, result.ineqlin.marginals)
    covered_mass = Fraction(sum(masses.values()), MASS_SCALE)
    cap = 1+covered_mass-dual
    if not original_basis:
        assert covered_mass < 10 and dual < 12
    upper = -floor(-cap*10**9)
    print('original table' if original_basis else 'all cells with witnessed exclusions',
          'points',len(points),'mass rows',len(masses),'columns',len(cols),'dual entries',active,
          'continuous upper rounded up (billionths)',upper,flush=True)
    assert upper <= (-492371415 if original_basis else -10644757)


if __name__ == '__main__':
    patterns, forbidden = residual_patterns(90)
    for original in (True, False):
        certify(original, patterns, forbidden)

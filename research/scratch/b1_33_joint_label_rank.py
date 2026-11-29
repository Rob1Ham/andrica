"""Exact rational joint shared-label perturbation test on nine Andrica windows.

Run python3 -B research/scratch/b1_33_joint_label_rank.py [--certificates].
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, isqrt

from b1_23_richert_gate import RECORDS, SCALE, primes_to, root_floor
from b1_24_rough_gate import log_floor
from b1_25_transfer_gate import factor_interval
from b1_32_shared_labels import column

FIELD = 65521


def mobius(K):
    mu = [1] * (K + 1)
    for q in primes_to(K):
        for n in range(q, K + 1, q):
            mu[n] *= -1
        for n in range(q*q, K + 1, q*q):
            mu[n] = 0
    return mu


def inventory(p, h, K, factors):
    M = p // root_floor(p, 1, 5)
    by_prime = defaultdict(list)
    singles = defaultdict(list)
    for n, factors_n in enumerate(factors, p + 1):
        for r in set(factors_n):
            by_prime[r].append(n // r)
    for r, hits in by_prime.items():
        if len(hits) == 1 and hits[0] <= K:
            assert p // r + 1 == (p + h) // r == hits[0]
            singles[hits[0]].append(r)
    shared = {}
    omitted = 0
    for r in primes_to(h):
        hits = tuple(range(p // r + 1, min(M, (p + h) // r) + 1))
        assert hits == tuple(j for j in by_prime[r] if j <= M)
        if len(hits) >= 2:
            assert r > root_floor(p, 1, 5)
            if r <= isqrt(p):
                shared[r] = hits
            else:
                omitted += 1
    assert 1 in singles
    return shared, singles, omitted


def matrix(shared, K):
    mu = mobius(K)
    rows = [dict() for _ in range(K + 1)]
    for r, hits in shared.items():
        lo, hi = hits[0], hits[-1]
        counts = [0] + [hi // k - (lo - 1) // k for k in range(1, K + 1)]
        compensator = column(hits, K)
        for d in range(1, K + 1):
            coefficient = sum(mu[a] * counts[a*d] for a in range(1, K // d + 1))
            assert coefficient == -compensator[d]
            if coefficient:
                rows[d][r] = coefficient
    return rows


def mod_minor(rows, frozen, labels):
    """Choose a nonsingular minor by pivoting on the original row/column labels."""
    table = [[rows[d].get(r, 0) % FIELD for r in labels] for d in frozen]
    row_ids = list(frozen)
    pivot_cols = []
    determinant = 1
    for c, label in enumerate(labels):
        i = len(pivot_cols)
        k = next((j for j in range(i, len(table)) if table[j][c]), None)
        if k is None:
            continue
        table[i], table[k] = table[k], table[i]
        row_ids[i], row_ids[k] = row_ids[k], row_ids[i]
        pivot = table[i][c]
        determinant = determinant * pivot % FIELD
        inverse = pow(pivot, -1, FIELD)
        nz = [(j, value * inverse % FIELD) for j, value in enumerate(table[i]) if j > c and value]
        for row in table[i + 1:]:
            v = row[c]
            if v:
                row[c] = 0
                for j, w in nz:
                    row[j] = (row[j] - v*w) % FIELD
        pivot_cols.append(label)
    return row_ids[:len(pivot_cols)], pivot_cols, determinant, table[:len(pivot_cols)]


def column_shapes(rows, frozen, labels):
    """Proportional columns give an exact rank upper bound and small joint tests."""
    prototypes = {}
    solo = []
    pairs = []
    for r in labels:
        v = tuple(rows[d].get(r, 0) for d in frozen)
        first = next((x for x in v if x), None)
        if first is None:
            if rows[1].get(r):
                solo.append({r: 1})
            continue
        g = gcd(*v) * (1 if first > 0 else -1)
        shape = tuple(x//g for x in v)
        if shape in prototypes:
            s, h = prototypes[shape]
            if rows[1].get(s, 0)*g != rows[1].get(r, 0)*h:
                pairs.append({s: g, r: -h})
        else:
            prototypes[shape] = r, g
    return len(prototypes), solo, pairs


def certify_nullity(table, pivots, labels, rows, frozen):
    """Lift modular null vectors of small height and verify every dot product over Q."""
    pivot_cols = [labels.index(r) for r in pivots]
    free_cols = sorted(set(range(len(labels))) - set(pivot_cols))
    witnesses = []
    for c in free_cols:
        modular = {c: 1}
        for row, j in reversed(list(zip(table, pivot_cols))):
            val = -sum(row[k]*v for k, v in modular.items()) * pow(row[j], -1, FIELD) % FIELD
            if val:
                modular[j] = val
        # Representatives need not be uniquely reconstructed: exact checks below
        # certify any common-denominator lift, and the free submatrix is diagonal.
        for den in range(1, 129):
            y = {labels[k]: (den*v + FIELD//2) % FIELD - FIELD//2 for k, v in modular.items()}
            if all(dot(rows[d], y) == 0 for d in frozen):
                assert y[labels[c]] == den
                assert all(k == c or y.get(labels[k], 0) == 0 for k in free_cols)
                witnesses.append(y)
                break
        else:
            raise AssertionError(f'No verified small lift for free label {labels[c]}')
    assert len(witnesses) + len(pivots) == len(labels)
    return witnesses


def dot(row, y):
    return sum(v*y.get(r, 0) for r, v in row.items())


def witness(rows, frozen, y, shared, single, K, factors):
    divisor = gcd(*y.values())
    sign = 1 if dot(rows[1], y) > 0 else -1
    y = {r: sign*x//divisor for r, x in y.items()}
    one_hit = {d: -dot(rows[d], y) for d in range(1, K+1) if dot(rows[d], y)}
    assert one_hit[1] < 0 and all(d in single and d not in frozen for d in one_hit)
    assert all(dot(rows[d], y) == 0 for d in frozen)
    # Select one real prime label per adjustable row, with exact log-mass changes.
    actual = dict(y)
    actual.update({min(single[d]): v for d, v in one_hit.items()})
    assert len(actual) == len(y) + len(one_hit)
    # Independently recompute every row by actual multiples. Only these stated
    # multi-hit labels may change; their truncated cofactor list is the full J_r.
    hits = Counter()
    for r, v in y.items():
        for j in shared[r]:
            hits[j] += v
    hits.update(one_hit)
    assert all(sum(v for j, v in hits.items() if j % k == 0) == 0 for k in range(1, K+1))
    assert all(max(ff) not in actual for ff in factors if len(ff) == 2)
    amplitude = Fraction(1, 4*max(abs(v) for v in actual.values()))
    assert all(abs(v)*amplitude <= Fraction(1, 4) for v in actual.values())
    return y, one_hit, amplitude


def terminal_cap(rows, kernel, single):
    """A five-term positive certificate for the entire largest boundary system."""
    for y in kernel:
        right = (-y.get(1171, 0) - y.get(1361, 0) + 2*dot(rows[82], y)
                 + 2*dot(rows[106], y) + dot(rows[394], y))
        assert dot(rows[1], y) == right
    assert sorted(single[82]) == [24527, 24533, 24547, 24551]
    assert sorted(single[106]) == [18973, 18979] and single[394] == [5107]
    assert len(single[1]) == 188
    labels = [1171, 1361] + 2*single[82] + 2*single[106] + single[394]
    upper = Fraction(sum(log_floor(r) + 1 for r in labels), SCALE)
    terminal = Fraction(sum(log_floor(r) for r in single[1]), SCALE)
    assert upper < Fraction('143.088') and terminal > Fraction('2728.7721')
    assert upper/terminal < Fraction('0.05244')
    print(' five-term cap <143.088, ordinary terminal >2728.7721, ratio <0.05244')


def report(p, K, h, factors, verbose):
    shared, single, omitted = inventory(p, h, K, factors)
    rows = matrix(shared, K)
    prime_row = set(primes_to(K))
    frozen = [d for d in range(2, K+1) if d in prime_row or d not in single]
    labels = sorted(shared)
    I, J, det, table = mod_minor(rows, frozen, labels)
    rank = len(J)
    assert det and rank == len(I)
    shapes, solo_examples, pair_examples = column_shapes(rows, frozen, labels)
    upper = min(len(frozen), shapes)
    kernel = []
    if rank < upper:
        kernel = certify_nullity(table, J, labels, rows, frozen)
        upper = len(labels) - len(kernel)
        if (p, K) == (2010733, 709):
            support = {r for direction in kernel for r, amount in direction.items() if amount}
            assert support == {677, 941, 1021, 1117, 1171, 1277, 1291, 1361, 1399}
    assert upper == rank
    full = rank == len(labels)
    # All rank-deficient cases in this nine-start gate admit a terminal witness.
    # Prefer a single prime when that is possible, then the simplest joint pair.
    allowed = solo_examples or pair_examples
    y = allowed[0] if allowed else None
    assert y is not None or full
    solo = len(solo_examples)
    extra = sum(r<=h for candidates in single.values() for r in candidates)
    print('p K shared omitted frozen rank(F) rank(F+C1) det solo single<=H',
          p, K, len(labels), omitted, len(frozen), rank, rank+(y is not None), det, solo, extra)
    if (p, K) == (2010733, 709):
        terminal_cap(rows, kernel, single)
    if verbose:
        print(' minor rows', I, 'columns', J)
        if kernel:
            print(' independent rational kernel basis', kernel)
    if y is not None:
        y, one_hit, amp = witness(rows, frozen, y, shared, single, K, factors)
        print(' witness', sorted(y.items()), 'single-hit changes', sorted(one_hit.items()),
              'C1.y', -one_hit[1], 'step', amp)
        if verbose:
            print(' single-hit actual primes', [(d,min(single[d])) for d in sorted(one_hit)])
    if full:
        relations = {7: {2: Fraction(1, 2)}, 23: {2: 2, 3: -3}, 113: {3: -1, 6: 2}}
        relation = relations[p]
        assert set(relation) <= set(frozen)
        assert all(sum(v*rows[d].get(r, 0) for d, v in relation.items()) == rows[1].get(r, 0)
                   for r in labels)
    assert not solo or y
    return rank, len(labels), y is not None, solo


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--certificates', action='store_true', help='print selected minor indices and actual compensators')
    args = parser.parse_args()
    assert all(FIELD % q for q in primes_to(isqrt(FIELD)))
    totals = Counter()
    for p in RECORDS:
        h = 1 + isqrt(4*p)
        fs = factor_interval(p, h)
        for mode, K in [('quarter', root_floor(p, 1, 4)), ('boundary', (p+h)//h)]:
            rank, n, possible, solo = report(p, K, h, fs, args.certificates)
            totals[mode, 'possible'] += possible
            totals[mode, 'joint-only'] += bool(possible and not solo)
            totals[mode, 'full rank'] += rank == n
    assert [totals['quarter',k] for k in ('possible','joint-only','full rank')] == [9,3,0]
    assert [totals['boundary',k] for k in ('possible','joint-only','full rank')] == [6,4,3]
    print('totals', dict(totals))

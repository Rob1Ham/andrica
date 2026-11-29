"""Finite arithmetic and reciprocal-box gates for B1_34. Python stdlib only.

Uses B1_31's segmented factorization and certified harmonic/log enclosures.
Run python3 -B research/scratch/b1_34_mobius_tail.py from the repository root.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import ceil, floor, isqrt, prod

from b1_31_visible_cofactor_rows import (
    LARGE, RECORDS, S, harmonic, lg, power, primes, segment,
)

CONFIGS = ((1, 3, 1, 4), (1, 12, 41, 100))
SCALE = 10**23


def box_gate():
    grid = 128
    count = lower = 0
    for i, j, k in combinations(range(1, grid), 3):
        if i + j + k > grid and j + k + 2 < grid:
            count += 1
            lower += SCALE // ((i + 1) * (j + 1) * (k + 1))
    lower = Fraction(lower, SCALE)
    assert count == 22820 and lower > Fraction(33963, 100000)
    assert Fraction(lg(2), S) + lower > Fraction(103277, 100000)
    print('certified positive triple cells, reciprocal lower', count, float(lower))


@lru_cache(None)
def mobius(cutoff):
    values = [1] * (cutoff + 1)
    for prime in primes(cutoff):
        for k in range(prime, cutoff + 1, prime):
            values[k] *= -1
        for k in range(prime**2, cutoff + 1, prime**2):
            values[k] = 0
    return values


@lru_cache(None)
def reference(cutoff, endpoint):
    low = high = 0
    for k, sign in enumerate(mobius(cutoff)[1:], 1):
        if sign:
            bounds = harmonic(endpoint // k)
            terms = [sign * h * SCALE / k for h in bounds]
            low += floor(min(terms))
            high += ceil(max(terms))
    assert high - low < SCALE // 10**14
    return Fraction(low, SCALE), Fraction(high, SCALE)


@lru_cache(None)
def weight(factors, cutoff):
    if not factors:
        return 1
    if prod(factors) <= cutoff:
        return 0
    divisors = {1: 1}
    for prime in set(factors):
        divisors.update({prime*d: -sign for d, sign in divisors.items() if prime*d <= cutoff})
    return sum(divisors.values())


def amounts(p, site_factors, config, independent=False):
    a, b, c, d = config
    cutoff = power(p, c, d)
    endpoint = p // power(p, a, b)
    length = len(site_factors)
    classes = [[0, 0] for _ in range(8)]
    terminal = [0, 0]
    all_signed = all_count = 0
    for site, factors in enumerate(site_factors, p + 1):
        if len(factors) == 1:
            terminal[0] += lg(site)
            terminal[1] += 1
        for prime in set(factors):
            j = site // prime
            if j > endpoint:
                continue
            cofactor = list(factors)
            cofactor.remove(prime)
            coeff = weight(tuple(cofactor), cutoff)
            if independent:
                explicit = sum(mobius(cutoff)[k] for k in range(1, min(cutoff, j) + 1) if j % k == 0)
                assert explicit == coeff
                all_signed += explicit * lg(prime)
                all_count += explicit
            if j == 1 or coeff == 0:
                continue
            assert j > cutoff
            i = (0 if coeff > 0 else 4) + min(3, len(cofactor) - 1)
            classes[i][0] += abs(coeff) * lg(prime)
            classes[i][1] += abs(coeff)
    if independent:
        for column, expected in enumerate((all_signed, all_count)):
            total = sum(row[column] for row in classes[:4]) - sum(row[column] for row in classes[4:])
            assert terminal[column] + total == expected

    def normalized(entry):
        fixed_log, hits = entry
        return Fraction(fixed_log, length*S), Fraction(fixed_log + hits, length*S)

    rates = [normalized(row) for row in classes]
    theta = normalized(terminal)
    positive = [sum(r[i] for r in rates[:4]) for i in (0, 1)]
    negative = [sum(r[i] for r in rates[4:]) for i in (0, 1)]
    ref = reference(cutoff, endpoint)
    discrepancy = (theta[0] + positive[0] - negative[1] - ref[1],
                   theta[1] + positive[1] - negative[0] - ref[0])
    return positive, negative, theta, discrepancy, ref, rates


def include(stats, p, result):
    positive, negative, theta, error, ref, rates = result
    stats['number'] += 1
    for name, bounds in [('pos', positive), ('neg', negative), ('theta', theta), ('err', error), ('ref', ref)]:
        assert bounds[1] - bounds[0] < Fraction(1, 10**13)
        for side, value in zip(('lo', 'hi'), bounds):
            key = (name, side)
            old = stats.get(key)
            if old is None or (value < old[0] if side == 'lo' else value > old[0]):
                stats[key] = (value, p)
    for label, threshold in [('positive>=.95', Fraction(95, 100)), ('positive>=1', 1)]:
        assert positive[0] >= threshold or positive[1] < threshold
        stats[label] += positive[0] >= threshold
    tol = Fraction(1, 10)
    assert max(abs(x) for x in error) < tol or min(error) > tol or max(error) < -tol
    stats['ref error>.10'] += min(error) > tol or max(error) < -tol
    for i, (low, high) in enumerate(rates):
        stats['class', i] += floor(low*SCALE)
        assert high - low < Fraction(1, 10**14)


def report(stats):
    for key, group in stats.items():
        print(key, 'N and counts (U>=.95, U>=1, |residual|>.10)',
              *[group[x] for x in ('number', 'positive>=.95', 'positive>=1', 'ref error>.10')],
              'pos min/max', [(round(float(v), 5), p) for v, p in (group['pos', 'lo'], group['pos', 'hi'])],
              'referr min/max', [(round(float(v), 5), p) for v, p in (group['err', 'lo'], group['err', 'hi'])],
              'mean positive, negative classes',
              *[round(group['class', i]/(group['number']*SCALE), 6) for i in range(8)], flush=True)


def batch(name, starts, precomputed=None):
    stats = defaultdict(Counter)
    for p in starts:
        h = 1 + isqrt(4*p)
        if precomputed is None:
            assert len(segment(p - 1, 1)[0]) == 1
            factors = segment(p, h)
        else:
            start, data = precomputed
            factors = data[p-start:p-start+h]
        assert len(factors) == h
        g = next(i for i, f in enumerate(factors, 1) if len(f) == 1)
        prime_count = sum(len(f) == 1 for f in factors)
        density_lo = Fraction(prime_count * lg(p), S*h)
        density_hi = Fraction(prime_count * (lg(p) + 1), S*h)
        threshold = Fraction(803, 1000)
        assert density_hi < threshold or density_lo >= threshold
        for i, config in enumerate(CONFIGS):
            for kind, length in [('full', h), ('interior', g-1)]:
                result = amounts(p, factors[:length], config, independent=name == 'records')
                include(stats[name, i, kind], p, result)
                if name in ('primary', 'holdout') and density_hi < threshold:
                    include(stats[name+' low', i, kind], p, result)
                if name in ('records', 'large'):
                    print('actual', p, h, g-1, i, kind, 'theta positive negative ref discrepancy',
                          *[f'{float(x[0]):.6f}' for x in (result[2], result[0], result[1], result[4], result[3])],
                          flush=True)
    report(stats)


def ranged(name, start, end):
    max_length = 1 + isqrt(4*end)
    data = segment(start - 1, end - start + 1 + max_length)
    prime_starts = [start+i for i, f in enumerate(data[:end-start+1]) if len(f) == 1]
    batch(name, prime_starts, (start, data[1:]))


if __name__ == '__main__':
    box_gate()
    batch('records', RECORDS)
    ranged('primary', 1000, 20000)
    ranged('holdout', 10000001, 10002000)
    batch('large', [LARGE])

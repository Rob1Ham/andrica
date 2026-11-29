"""Test partial negative Möbius sums on full prime-deficient windows and gap interiors."""
from collections import Counter, defaultdict
from fractions import Fraction
from math import isqrt

from b1_23_richert_gate import primes_to
from b1_25_candidate_gate import select_deficient
from b1_31_visible_cofactor_rows import LARGE, RECORDS, S, lg, power, segment
from b1_34_mobius_tail import CONFIGS, amounts, weight


def screened_groups():
    candidates, population = select_deficient(primes_to(11_008_000))
    assert sum(population) == 726_352
    groups = defaultdict(list)
    threshold = Fraction(73948, 100000)
    for p in sorted(set(candidates) | set(RECORDS) | {LARGE}):
        width = 1 + isqrt(4*p)
        factors = segment(p, width)
        count = sum(len(row) == 1 for row in factors)
        lower = Fraction(count*lg(p), S*width)
        upper = Fraction(count*(lg(p) + 1), S*width)
        assert upper < threshold or lower >= threshold
        if p in candidates and upper < threshold:
            groups['low'].append((p, factors))
        if p in RECORDS:
            groups['records'].append((p, factors))
        if p == LARGE:
            groups['large'].append((p, factors))
    assert len(groups['low']) == 68
    return groups


def partial_bounds(factors, p, config, interior):
    if interior:
        first_prime = next(i for i, row in enumerate(factors) if len(row) == 1)
        factors = factors[:first_prime]
    positive, _, _, _, _, classes = amounts(p, factors, config)
    for last in (2, 3):
        # Classes 4 to 7 are negative contributions for Ω(j)=1,2,3,≥4.
        retained = classes[4:4+last]
        lower = positive[0] - sum(row[1] for row in retained)
        upper = positive[1] - sum(row[0] for row in retained)
        assert upper - lower < Fraction(1, 10**12)
        yield last, lower, upper


def adjacent_coefficients(p, factors, config):
    """Check the signed coefficients of every retained adjacent even cofactor."""
    a, b, c, d = config
    cutoff = power(p, c, d)
    endpoint = p // power(p, a, b)
    upper = p + len(factors)
    counts = Counter()
    for n, primes_at_site in enumerate(factors, p+1):
        if len(primes_at_site) < 3:
            continue
        for r in set(primes_at_site):
            j = n // r
            proper_factors = list(primes_at_site)
            proper_factors.remove(r)
            if j > endpoint or min(proper_factors) <= cutoff:
                continue
            counts['eligible'] += 1
            signs = []
            for k in (j-1, j+1):
                other_site = k*r
                if p < other_site <= upper and k <= endpoint:
                    assert k % 2 == 0
                    other_factors = list(factors[other_site-p-1])
                    other_factors.remove(r)
                    signs.append(weight(tuple(other_factors), cutoff))
            if not signs:
                counts['outside cutoff'] += 1
            elif min(signs) < 0:
                counts['negative neighbor'] += 1
            else:
                counts['only nonnegative neighbors'] += 1
            if p == 492113 and config == CONFIGS[0] and n == 492137 and r == 283:
                assert j == 37*47 and signs == [1]
    return counts


def run():
    threshold = Fraction(99, 100)
    for name, starts in screened_groups().items():
        for config in CONFIGS:
            for interior in (False, True):
                results = defaultdict(list)
                for p, factors in starts:
                    for last, lower, upper in partial_bounds(factors, p, config, interior):
                        assert upper < threshold or lower > threshold
                        results[last].append((lower, upper, p))
                for last, rows in results.items():
                    worst = max(rows)
                    print(name, config, 'interior' if interior else 'full',
                          'retain negative through Ω', last, 'cases', len(rows),
                          'exceed .99', sum(lo > threshold for lo, _, _ in rows),
                          'maximum', f'{float(worst[0]):.6f}', 'start', worst[2], flush=True)

    for p in sorted(set(RECORDS) | {LARGE}):
        if p < 16:
            continue
        factors = segment(p, 1 + isqrt(4*p))
        for config in CONFIGS:
            print('adjacent signs', p, config, dict(adjacent_coefficients(p, factors, config)))


if __name__ == '__main__':
    run()

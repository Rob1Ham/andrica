"""Test the floor candidate with genuine prime factors on (p^1/4,p^3/10].

All weights and exponent cutoffs are frozen at the starting prime. The
normalization uses the actual tested width, including for gap interiors.
The masked test sets the prime count to zero and preserves every semiprime.
Run with python3 -B research/scratch/b1_25_candidate_gate.py.
"""

from bisect import bisect_right
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from math import isqrt

from b1_23_richert_bounds import ramp_integral
from b1_24_rough_gate import (
    HOLDOUT, RECORDS, SCALE, factors, log_floor, primes_to, signed_mass, weights,
)


MEAN = ramp_integral(Fraction(1), Fraction(1, 4), Fraction(3, 10))
BAND_CAP = tuple(z*3/4 for z in MEAN)
TARGET = Fraction(23, 100)
OTHER_CAP = TARGET-BAND_CAP[1], TARGET-BAND_CAP[0]
LOW = Fraction(803, 1000)


def exceeds(enclosure, cap):
    if enclosure[1] <= cap[0]:
        return False
    assert enclosure[0] > cap[1], (enclosure, cap)
    return True


def in_band(p, q):
    return q**4 > p and q**10 <= p**3


def floor_pairs(p, h, marked, primes):
    """Independently enumerate all marked prime products, including further multiples."""
    if not marked:
        return set()
    first_r = p//max(marked) + 1
    last_r = (p+h)//min(marked)
    result = set()
    for i in range(bisect_right(primes, first_r-1), bisect_right(primes, last_r)):
        r = primes[i]
        q0 = p//r + 1
        stop = min(r, (p+h)//r)
        if r > h:
            assert stop <= q0
        for q in range(q0, stop+1):
            if q in marked:
                result.add((q, r))
    return result


@dataclass
class Window:
    p: int
    h: int
    pi: int
    low: bool
    band: tuple
    rest: tuple
    masked_rest: tuple
    total: tuple
    masked_total: tuple
    counts: dict


def observe(p, h, primes, marked):
    actual = set()
    pi = 0
    for n in range(p+1, p+h+1):
        fs = factors(n)
        pi += len(fs) == 1
        if len(fs) == 2 and fs[0] in marked:
            actual.add(fs)
    assert actual == floor_pairs(p, h, marked, primes)

    counts = Counter()
    band_counts, other_counts = Counter(), Counter()
    for q, r in actual:
        band = in_band(p, q)
        (band_counts if band else other_counts)[q] += 1
        status = 'large' if r > h else ('small_first' if q == p//r+1 else 'small_later')
        assert r <= h or q == p//r+1
        counts[('band' if band else 'rest', status)] += 1
    lp = log_floor(p)
    den = SCALE*h
    density = (Fraction(pi*lp, den), Fraction(pi*(lp+1), den))
    assert density[1] < LOW or density[0] >= LOW
    total_counts = band_counts + other_counts
    return Window(p, h, pi, density[1] < LOW,
                  signed_mass(band_counts, 0, marked, lp, h),
                  signed_mass(other_counts, pi, marked, lp, h),
                  signed_mass(other_counts, 0, marked, lp, h),
                  signed_mass(total_counts, pi, marked, lp, h),
                  signed_mass(total_counts, 0, marked, lp, h), counts)


def describe(label, rows, mask=False):
    decisions = Counter()
    examples = {}
    for r in rows:
        rest, total = (r.masked_rest, r.masked_total) if mask else (r.rest, r.total)
        b = exceeds(r.band, BAND_CAP)
        c = exceeds(rest, OTHER_CAP)
        t = exceeds(total, (TARGET, TARGET))
        assert not t or b or c
        decisions['band'] += b
        decisions['above_mean'] += exceeds(r.band, MEAN)
        decisions['rest'] += c
        decisions['both'] += b and c
        decisions['total'] += t
        for name, bad in (('band', b), ('rest', c), ('total', t)):
            if bad and name not in examples:
                examples[name] = r.p
    print(label, len(rows), 'failures band, complement, both, total',
          *(decisions[k] for k in ('band', 'rest', 'both', 'total')), 'first', examples)
    print(label, 'band exceeds full long mean', decisions['above_mean'])
    for region in ('band', 'rest'):
        print(label, region, 'incidences (r>h, r<=h first, r<=h later)',
              *(sum(r.counts[(region, s)] for r in rows)
                for s in ('large', 'small_first', 'small_later')))
    if rows:
        top = max(rows, key=lambda r: r.band[0])
        assert all(r.p == top.p or r.band == top.band or r.band[1] < top.band[0] for r in rows)
        print(label, 'band max', f'{float(top.band[0]):.9f}', 'at', top.p)


def scan(label, starts, primes):
    full, interiors = [], []
    for p in starts:
        h = 1+isqrt(4*p)
        next_p = primes[bisect_right(primes, p)]
        marked = weights(p, log_floor(p))
        full.append(observe(p, h, primes, marked))
        interiors.append(observe(p, next_p-p-1, primes, marked))
    assert all(r.pi == 0 for r in interiors)
    print(label, 'empty full windows', sum(r.pi == 0 for r in full),
          'gap widths', (min(r.h for r in interiors), max(r.h for r in interiors)))
    describe(label+' full', full)
    describe(label+' full low', [r for r in full if r.low])
    describe(label+' full masked', full, mask=True)
    describe(label+' interiors', interiors)
    if label == 'primary':
        for r in full:
            if r.p in RECORDS:
                print('record', r.p, 'H P', r.h, r.pi, 'band, rest-3P, total-3P',
                      *(f'{float(z[0]):.9f}' for z in (r.band, r.rest, r.total)),
                      'band incidences (large, small first, small later)',
                      *(r.counts[('band', s)] for s in ('large', 'small_first', 'small_later')))
    width = max(z[1]-z[0] for r in full+interiors
                for z in (r.band, r.rest, r.total, r.masked_rest, r.masked_total))
    assert width < Fraction(1, 10**17)
    print(label, 'maximum normalized-mass enclosure width', float(width))


def select_deficient(primes):
    """Certify the density filter cheaply on the full B1_24 population."""
    selected = []
    population = [0, 0]
    for i, p in enumerate(primes):
        if p > 11_000_000:
            break
        if p < 1000 and p not in RECORDS:
            continue
        population[p > 10_000_000] += 1
        h = 1+isqrt(4*p)
        pi = bisect_right(primes, p+h)-i-1
        # 2^s m <= p < 2^s (m+1). These coarse bounds use cached logarithms.
        shift = max(0, p.bit_length()-9)
        m = p >> shift
        lp_lo = shift*log_floor(2) + log_floor(m)
        lp_hi = shift*(log_floor(2)+1) + log_floor(m+1)+1
        rhs = LOW.numerator*SCALE*h
        if pi*lp_lo*LOW.denominator >= rhs:
            continue
        if pi*lp_hi*LOW.denominator >= rhs:
            lp = log_floor(p)
            if pi*lp*LOW.denominator >= rhs:
                continue
            assert pi*(lp+1)*LOW.denominator < rhs
        selected.append(p)
    assert population == [664_414, 61_938]
    assert len(selected) == 351 and max(selected) < HOLDOUT[0]
    return selected, population


def all_deficient(primes):
    selected, population = select_deficient(primes)
    rows = [observe(p, 1+isqrt(4*p), primes, weights(p, log_floor(p))) for p in selected]
    assert all(r.low for r in rows)
    assert all(hi-lo < Fraction(1, 10**17) for r in rows for lo, hi in (r.band, r.rest, r.total))
    print('parent populations, selected primary and holdout', population,
          len(selected), 0, 'range', (min(selected), max(selected)))
    describe('extended full low', rows)


if __name__ == '__main__':
    print('L, .75L, .23-.75L', *(f'{float(z[0]):.12f}' for z in (MEAN, BAND_CAP, OTHER_CAP)))
    primes = primes_to(11_000_001+isqrt(4*11_000_000))
    primary = sorted(set(RECORDS) | set(primes[bisect_right(primes, 999):bisect_right(primes, 10000)]))
    holdout = primes[bisect_right(primes, HOLDOUT[0]-1):bisect_right(primes, HOLDOUT[1])]
    scan('primary', primary, primes)
    scan('holdout', holdout, primes)
    all_deficient(primes)

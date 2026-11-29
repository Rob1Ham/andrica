"""Check the B1_26 cofactor residual on true full windows and gap interiors.

Uses theta (one contribution per distinct prime divisor for a given site).
Every threshold decision has a rational enclosure. Run from the repository
root with python3 -Bu research/scratch/b1_26_cofactor_gate.py.
"""
from bisect import bisect_right
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt

from b1_23_richert_bounds import A, LEFT, RIGHT, log_bounds, ramp_integral
from b1_23_richert_gate import root_floor
from b1_24_rough_gate import (
    HOLDOUT, PRIMES, RECORDS, SCALE, factors, log_floor, primes_to, signed_mass, weights,
)
from b1_25_candidate_gate import TARGET, select_deficient


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def subtract(a, b):
    return a[0]-b[1], a[1]-b[0]


def scale(a, positive):
    return a[0]*positive, a[1]*positive


def ceil_div(n, d):
    return -(-n//d)


MEAN = add(ramp_integral(1, LEFT, A), log_bounds(RIGHT*(1-A)/(A*(1-RIGHT))))
assert MEAN[1]-MEAN[0] < F(1, 10**50)
DONOR_CAP = scale(log_bounds(F(150,147)), 3)
HARMONIC_SCALE = 10**26


def harmonic_table(limit):
    """Bound sum(1/m for m in [2,M]) by summing outward-rounded terms."""
    lower = [0, 0]
    for m in range(2, limit+1):
        lower.append(lower[-1] + HARMONIC_SCALE//m)
    return lower


@lru_cache(None)
def coefficients(p):
    lp = log_floor(p)
    w = weights(p, lp)
    c = {}
    for q, (lo, hi) in w.items():
        lq = log_floor(q)
        denominator_lo = 15093*(lp-lq-1)
        denominator_hi = 15093*(lp+1-lq)
        c[q] = lo*SCALE//denominator_hi, ceil_div(hi*SCALE, denominator_lo)
        assert 0 <= c[q][0] <= c[q][1] <= 2*SCALE
    donor = set()
    for q in PRIMES:
        if q**20 > p**3:
            break
        if q**1000 > p**147:
            donor.add(q)
    return w, c, donor


@dataclass
class Observation:
    p: int
    h: int
    prime_count: int
    residual: tuple
    margin: tuple
    signed: tuple
    total_error: tuple
    marked_error: tuple
    donor_rows: int
    donor_excess: tuple
    outside_excess: tuple
    outside_margin: tuple


def check_record_theta(p, h, m_max, coeff, counted):
    """Independently sum theta((p+h)/m)-theta(p/m) for all record rows."""
    primes = primes_to((p+h)//2)
    raw_log = raw_count = marked_lo = marked_hi = 0
    for m in range(2, m_max+1):
        lo = bisect_right(primes, p//m)
        hi = bisect_right(primes, (p+h)//m)
        observed = sum(log_floor(r) for r in primes[lo:hi])
        raw_log += observed
        raw_count += hi-lo
        if m in coeff:
            marked_lo += coeff[m][0]*observed
            marked_hi += coeff[m][1]*(observed+hi-lo)
    assert (raw_log, raw_count, marked_lo, marked_hi) == counted


def observe(p, h, harmonics):
    z = root_floor(p, 1, 3)
    m_max = p//z
    lp = log_floor(p)
    w, coeff, donor = coefficients(p)
    assert all(2 <= q <= m_max for q in coeff)
    raw_log = raw_count = marked_lo = marked_hi = prime_count = 0
    donor_log = donor_count = 0
    semiprimes = Counter()
    for n in range(p+1, p+h+1):
        fs = factors(n)
        if len(fs) == 1:
            prime_count += 1
        if len(fs) == 2 and fs[0] in w:
            semiprimes[fs[0]] += 1
        for r in set(fs):
            m = n//r
            if not 2 <= m <= m_max:
                continue
            assert r > z
            lr = log_floor(r)
            raw_log += lr
            raw_count += 1
            if m in donor:
                donor_log += lr
                donor_count += 1
            if m in coeff:
                clo, chi = coeff[m]
                marked_lo += clo*lr
                marked_hi += chi*(lr+1)
    if p in RECORDS:
        check_record_theta(p, h, m_max, coeff, (raw_log, raw_count, marked_lo, marked_hi))
    raw = F(raw_log, h*SCALE), F(raw_log+raw_count, h*SCALE)
    harmonic = (F(harmonics[m_max], HARMONIC_SCALE),
                F(harmonics[m_max]+m_max-1, HARMONIC_SCALE))
    excess = subtract(raw, harmonic)
    reciprocal = (F(sum(lo//q for q, (lo, _) in coeff.items()), SCALE),
                  F(sum(ceil_div(hi,q) for q, (_, hi) in coeff.items()), SCALE))
    weighted_raw = F(marked_lo,h*SCALE**2), F(marked_hi,h*SCALE**2)
    marked_excess = subtract(weighted_raw, reciprocal)
    residual = subtract(excess, scale(marked_excess, F(1,2)))
    density = F(prime_count*lp, h*SCALE), F(prime_count*(lp+1), h*SCALE)
    rhs = subtract(add((1,1), scale(subtract(MEAN, (TARGET,TARGET)), F(1,2))),
                   scale(density, F(5,2)))
    signed = signed_mass(semiprimes, prime_count, w, lp, h)
    unsigned = signed_mass(semiprimes, 0, w, lp, h)
    total_error = subtract(add(excess, density), (1,1))
    marked_error = add(subtract(marked_excess, unsigned), MEAN)
    donor_main = sum(F(1,q) for q in donor)
    donor_excess = (F(donor_log, h*SCALE)-donor_main,
                    F(donor_log+donor_count, h*SCALE)-donor_main)
    outside_excess = subtract(excess, donor_excess)
    outside_rhs = subtract(subtract((1,1), density), DONOR_CAP)
    return Observation(p, h, prime_count, residual, subtract(residual, rhs), signed,
                       total_error, marked_error, len(donor), donor_excess,
                       outside_excess, subtract(outside_excess, outside_rhs))


def report(label, rows):
    fails = [r.p for r in rows if r.margin[1] < 0]
    signed_fails = [r.p for r in rows if r.signed[0] > TARGET]
    assert all(r.margin[1] < 0 or r.margin[0] >= 0 for r in rows)
    assert all(r.signed[0] > TARGET or r.signed[1] <= TARGET for r in rows)
    print(label, 'N', len(rows), 'empty', sum(r.prime_count == 0 for r in rows),
          'width', (min(r.h for r in rows), max(r.h for r in rows)),
          'residual / original signed failures', len(fails), len(signed_fails),
          'first residual failures', fails[:4],
          'fail-both', len(set(fails) & set(signed_fails)))
    for group, selected in [('all', rows), ('D nonempty', [r for r in rows if r.donor_rows])]:
        donor_fails = [r for r in selected if r.donor_excess[0] > DONOR_CAP[1]]
        outside_fails = [r for r in selected if r.outside_margin[1] < 0]
        assert all(r.donor_excess[1] <= DONOR_CAP[0] or r.donor_excess[0] > DONOR_CAP[1]
                   for r in selected)
        assert all(r.outside_margin[0] >= 0 or r.outside_margin[1] < 0 for r in selected)
        print(' ', group, 'starts', len(selected), 'donor upper / outside lower failures',
              len(donor_fails), len(outside_fails))
    max_width = F(0)
    for name in ('residual', 'margin', 'total_error', 'marked_error',
                 'donor_excess', 'outside_excess', 'outside_margin'):
        values = [(getattr(r,name), r.p) for r in rows]
        small, p1 = min(values)
        large, p2 = max(values, key=lambda v: v[0][1])
        max_width = max(max_width, max(hi-lo for (lo,hi), _ in values))
        print(' ', name, f'{float(small[0]):.9f}', p1, f'{float(large[1]):.9f}', p2)
    print('  largest enclosure width', float(max_width))
    assert max_width < F(1, 10**14)


def main():
    primes = primes_to(11_000_001 + isqrt(4*11_000_000))
    deficient, population = select_deficient(primes)
    primary = sorted(set(RECORDS) | set(primes[bisect_right(primes,999):bisect_right(primes,10000)]))
    holdout = primes[bisect_right(primes,HOLDOUT[0]-1):bisect_right(primes,HOLDOUT[1])]
    all_starts = sorted(set(deficient) | set(primary) | set(holdout))
    harmonics = harmonic_table(max(p//root_floor(p,1,3) for p in all_starts))
    print('density-screen populations and selected', population, len(deficient))
    print('middle mean', f'{float(MEAN[0]):.12f}', 'empty-window threshold',
          f'{float(1+(MEAN[0]-TARGET)/2):.12f}')
    full = {p: observe(p, 1+isqrt(4*p), harmonics) for p in all_starts}
    report('all selected low full', [full[p] for p in deficient])
    for name, starts in [('primary', primary), ('holdout', holdout)]:
        report(name+' full', [full[p] for p in starts])
        interiors = [observe(p, primes[bisect_right(primes,p)]-p-1, harmonics) for p in starts]
        assert all(r.prime_count == 0 for r in interiors)
        report(name+' interiors', interiors)
    for p in RECORDS:
        r = full[p]
        print('record', p, 'H,P', r.h, r.prime_count, 'R, margin, original signed',
              *(f'{float(v[0]):.9f}' for v in (r.residual, r.margin, r.signed)))


if __name__ == '__main__':
    main()

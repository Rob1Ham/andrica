"""Check single-cell transfers off primes onto zero-weight semiprimes in the same window.

Each donor keeps its original unit and gains P/D, where D is the number of
donor products. The altered mass is nonnegative and may exceed one at a site.
Run python3 -B research/scratch/b1_25_transfer_gate.py.
"""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from math import isqrt
from typing import NamedTuple

from b1_23_richert_bounds import B, D
from b1_23_richert_gate import SCALE, primes_to
from b1_24_rough_gate import HOLDOUT, log_floor, signed_mass
from b1_25_candidate_gate import BAND_CAP, OTHER_CAP, TARGET, exceeds, in_band, select_deficient


BIG_START = 1_300_000_003


class Transfer(NamedTuple):
    p: int
    width: int
    prime_count: int
    donor_count: int
    first_donor: tuple
    least_donor_prime: int
    greatest_donor_prime: int
    u: int
    z: int
    increment: Fraction
    background_change: Fraction
    failures: tuple
    normalized_weights: tuple
    enclosure_width: Fraction


def factor_interval(p, h):
    """Complete segmented trial sieve on the actual window, including the large witness."""
    rest = list(range(p+1, p+h+1))
    fact = [[] for _ in rest]
    for ell in primes_to(isqrt(p+h)):
        for k in range((-p-1) % ell, h, ell):
            while rest[k] % ell == 0:
                rest[k] //= ell
                fact[k].append(ell)
    for k, m in enumerate(rest):
        if m > 1:
            fact[k].append(m)
    return fact


def marked_weights(p, primes, lp):
    w = {}
    for q in primes:
        if q**6 <= p:
            continue
        lq = log_floor(q)
        if 1_000_000*lq > 499_999*(lp+1):
            continue
        assert 1_000_000*(lq+1) <= 499_999*lp
        if q**274 >= p**117:
            w[q] = (15093*lp, 15093*(lp+1))
        else:
            w[q] = (54800*lq-8307*(lp+1), 54800*(lq+1)-8307*lp)
    return w


def transfer(p):
    h = 1+isqrt(4*p)
    lp = log_floor(p)
    assert lp//SCALE == (lp+1)//SCALE
    u = lp//SCALE
    while u**6 > p:
        u -= 1
    z = 1
    while (z+1)**800 <= p**117:
        z += 1
    # The alternative cutoff agrees eventually since log(p) < p^d-1 eventually.
    alt_u = max(1, min(u, z-1))
    window = factor_interval(p, h)
    pi = sum(len(fs) == 1 for fs in window)
    semis = Counter(tuple(fs) for fs in window if len(fs) == 2)
    assert all(k == 1 for k in semis.values())
    small_primes = {q for q, _ in semis}
    donors_q = {q for q in small_primes if q**1000 > p**147 and q**20 <= p**3}
    donors = [(q, r) for q, r in semis if q in donors_q]
    w = marked_weights(p, small_primes, lp)
    band = Counter(q for q, _ in semis if q in w and in_band(p,q))
    rest = Counter(q for q, _ in semis if q in w and not in_band(p,q))
    if not donors:
        return None
    increment = Fraction(pi, len(donors))
    assert pi > 0 and increment > 0
    assert h-pi+len(donors)*increment == h
    assert D < Fraction(147, 1000) < Fraction(3, 20) < B < Fraction(1, 6)

    changes = Counter()
    for q, r in donors:
        # Every donor's only proper divisors are 1 and its two distinct primes.
        # All deleted sites are primes > p. Every composite divisor row <=p
        # is therefore exactly unchanged. No positive semiprime receives mass.
        assert q < r and p < q*r <= p+h and q >= z and q not in w
        assert q**6 <= p and r*r > p
        # Neither donor factor occurs among potential larger marked factor
        # columns for the full band: q is too small, r > Y/p^(1/6).
        assert (r**6)*p > (p+h)**6
        assert q**20 <= p**3 and r**20 > p**3
        changes['rough'] += increment
        changes['background'] += 3*increment*(q > u)
        changes['alternative'] += 3*increment*(q > alt_u)
        changes['donor rows'] += increment
    changes['rough'] -= pi
    changes['background'] -= 3*pi
    changes['alternative'] -= 3*pi
    assert changes['rough'] == changes['alternative'] == 0
    assert changes['donor rows'] == pi
    rates = tuple(signed_mass(c, 0, w, lp, h) for c in (band, rest, band+rest))
    flags = tuple(exceeds(rate, cap) for rate, cap in zip(rates, (BAND_CAP, OTHER_CAP, (TARGET,TARGET))))
    enclosure_width = max(hi-lo for lo, hi in rates)
    assert enclosure_width < Fraction(1, 10**17)
    return Transfer(p, h, pi, len(donors), donors[0], min(donors_q), max(donors_q),
                    u, z, increment, changes['background'], flags, tuple(float(lo) for lo, hi in rates),
                    enclosure_width)


def report(label, starts):
    results = [r for p in starts if (r := transfer(p)) is not None]
    preserved = [r for r in results if r.background_change == 0]
    for group, rows in (('any transfer', results), ('original background retained', preserved)):
        fails = tuple(sum(r.failures[i] for r in rows) for i in range(3))
        print(label, group, len(rows), '/', len(starts), 'masked failures band/complement/total', fails)
    if results:
        print(label, 'first witness', results[0])
        print(label, 'maximum enclosure width', float(max(r.enclosure_width for r in results)))
        assert all(r.background_change in (0, -3*r.prime_count) for r in results)


if __name__ == '__main__':
    reference = primes_to(11_000_001+isqrt(4*11_000_000))
    selected, _ = select_deficient(reference)
    report('full deficient cohort', selected)
    report('ordinary holdout', reference[bisect_right(reference, HOLDOUT[0]-1):bisect_right(reference, HOLDOUT[1])])
    assert BIG_START > 1 and all(BIG_START % d for d in primes_to(isqrt(BIG_START)))
    report('large prime witness', [BIG_START])

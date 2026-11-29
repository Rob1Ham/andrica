"""Stratify the B1_23 signed middle-semiprime bound by prime density.

Run python3 -Bu research/scratch/b1_24_deficit_gate.py with the standard library.
All comparisons use integer enclosures for logarithms. Decimal output is rounded.
"""
from bisect import bisect_right
from dataclasses import dataclass, field
from decimal import Decimal, localcontext
from fractions import Fraction
from math import isqrt

from b1_23_richert_gate import (
    LIMIT, RECORDS, SCALE, WeightedPairs, direct_counts, primes_to, scaled_log,
    weight_bounds,
)


EDGES = tuple(map(Fraction, ("1/4", "1/3", "2/5", "1/2", "3/5",
                             "7/10", "4/5", "9/10", "123/125")))
SIGNED_CAP = Fraction(1, 500)
LOW_DENSITY = Fraction(803, 1000)
NEW_LOWER = Fraction(24, 100)
NEW_SIGNED = Fraction(23, 100)


def exceeds(enclosure, cap):
    low, high, den = enclosure
    if low * cap.denominator > cap.numerator * den:
        return True
    assert high * cap.denominator <= cap.numerator * den
    return False


def below(enclosure, cap):
    low, high, den = enclosure
    if high * cap.denominator < cap.numerator * den:
        return True
    assert low * cap.denominator >= cap.numerator * den
    return False


def better(new, previous, maximize):
    """Certify which enclosure is more extreme, with disjoint endpoints."""
    if previous is None:
        return True
    a, b, c = new
    d, e, f = previous[:3]
    if maximize:
        if a*f > e*c:
            return True
        assert b*f <= d*c
    else:
        if b*f < d*c:
            return True
        assert a*f >= e*c
    return False


def display(row):
    if row is None:
        return "none"
    low, high, den, p = row
    left, right = f"{low/den:.9f}", f"{high/den:.9f}"
    assert left == right
    return f"{left}@{p}"


@dataclass
class Bin:
    size: int = 0
    signed_failures: int = 0
    above_two: int = 0
    above_three: int = 0
    max_signed: tuple = None
    max_weight: tuple = None
    min_prime: tuple = None

    def observe(self, p, signed, weight, prime):
        self.size += 1
        self.signed_failures += exceeds(signed, SIGNED_CAP)
        self.above_two += exceeds(weight, 2)
        self.above_three += exceeds(weight, 3)
        if better(signed, self.max_signed, True):
            self.max_signed = (*signed, p)
        if better(weight, self.max_weight, True):
            self.max_weight = (*weight, p)
        if better(prime, self.min_prime, False):
            self.min_prime = (*prime, p)


@dataclass
class RevisedGate:
    size: int = 0
    lower_failures: int = 0
    signed_failures: list = field(default_factory=lambda: [0]*4)

    def observe(self, total, signed):
        self.size += 1
        self.lower_failures += not exceeds(total, NEW_LOWER)
        for k, enclosure in enumerate(signed):
            self.signed_failures[k] += exceeds(enclosure, NEW_SIGNED)


def middle_terms(pairs, p, end):
    def cut(events):
        i = bisect_right(events, (p, end))
        return events[i-1][1] if i else 0

    cuts = cut(pairs.sixth), cut(pairs.upper), cut(pairs.top_band)
    return pairs.advance("band", p, end, cuts)


def scan(primes, pairs, name, first, stop):
    bins = [Bin() for _ in range(len(EDGES)+1)]
    all_starts = Bin()
    revised_all, revised_low = RevisedGate(), RevisedGate()
    no_primes = 0
    for i in range(first, stop):
        p = primes[i]
        if p < 1000 and p not in RECORDS:
            continue
        h = 1 + isqrt(4*p)
        pi = bisect_right(primes, p+h)-i-1
        no_primes += pi == 0
        terms = middle_terms(pairs, p, p+h)
        lp = scaled_log(p)
        prime = pi*lp, pi*(lp+1), SCALE*h
        weight = weight_bounds(terms, pi, 0, lp, h)
        signed = weight_bounds(terms, pi, 3, lp, h)
        bucket = next((j for j, edge in enumerate(EDGES) if below(prime, edge)), len(EDGES))
        bins[bucket].observe(p, signed, weight, prime)
        all_starts.observe(p, signed, weight, prime)
        total = weight_bounds(terms, pi, -1, lp, h)
        signed_tests = (weight, weight_bounds(terms, pi, 1, lp, h),
                        weight_bounds(terms, pi, 2, lp, h), signed)
        revised_all.observe(total, signed_tests)
        if below(prime, LOW_DENSITY):
            revised_low.observe(total, signed_tests)
        if p in RECORDS or i == stop-1:
            with localcontext() as ctx:
                ctx.prec = 45
                checked_pi, *_, checked_weight = direct_counts(p, p+h, primes[i+1])
                assert checked_pi == pi
                independent = checked_weight*Decimal(p).ln()*weight[2]/h
                assert weight[0] <= independent <= weight[1]
            print("p H P density Wlogp/H signed", p, h, pi,
                  display((*prime, p)), display((*weight, p)), display((*signed, p)))
        if p == 1327:
            # Retain every true semiprime, and assign mass zero to removed
            # primes. These masks relax the arithmetic unit-mass hypothesis.
            retained = [(pi-d, weight_bounds(terms, pi-d, 3, lp, h)) for d in range(pi+1)]
            failures = [pi-n for n, value in retained if exceeds(value, SIGNED_CAP)]
            print("p=1327 masked signed rates by number of retained primes",
                  [(n, display((*value, p))) for n, value in retained],
                  "first failing deletion count", min(failures))

    print(name, "bin start inclusive, stop exclusive | n, signed failures,",
          "W>2, W>3, max signed, max weighted, min prime density")

    def summary(bucket):
        return (bucket.size, bucket.signed_failures, bucket.above_two, bucket.above_three,
                display(bucket.max_signed), display(bucket.max_weight), display(bucket.min_prime))

    count = 0
    print("all", summary(all_starts), "empty windows", no_primes)
    for lo, hi, bucket in zip((0, *EDGES), (*EDGES, "inf"), bins):
        print(lo, hi, summary(bucket))
        count += bucket.size
        if hi in (Fraction("1/2"), Fraction("7/10"), Fraction("9/10"), Fraction("123/125")):
            print(f"density below {hi}: {count}/{all_starts.size} ({count/all_starts.size:.5%})")
    for region, gate in (("all", revised_all), ("density < 803/1000", revised_low)):
        print(name, region, "starts", gate.size, "(W+P)logp/H <= .24", gate.lower_failures,
              "(W-kP)logp/H > .23 counts at k=0..3", gate.signed_failures)
    assert count == all_starts.size
    return all_starts.size


if __name__ == "__main__":
    last = 11_000_000
    end = last + 1 + isqrt(4*last)
    primes = primes_to(end)
    # Only the middle band is queried, so no low-end exclusions are needed.
    pairs = WeightedPairs(primes, end, last, [])
    split = bisect_right(primes, LIMIT)
    primary = scan(primes, pairs, "primary", 0, split)
    holdout = scan(primes, pairs, "holdout", split, bisect_right(primes, last))
    assert (primary, holdout) == (664_414, 61_938)

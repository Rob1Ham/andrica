"""Upper bounds for the part of each B1_08 sector reachable by a bare crossing.

Run with Python 3.10+. All cell predicates and upper sums use integer arithmetic.
Decimal logarithms are used only for the separate, local Selberg-cost comparison.
"""

from bisect import bisect_left, bisect_right
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import product
from math import isqrt

from b1_07_harman_crossing_bound import sieve


SCALE = 10**12


def entirely_in_old_support(i, j, n):
    """The open cell is wholly in at least one of the three old pair supports."""
    return (
        5 * (i + j + 2) <= n
        or (30 * i >= n and 25 * (i + 1) <= 2 * n
            and 6 * j >= n and 3 * (j + 1) <= n)
        or (25 * i >= 2 * n and 25 * (i + 1) <= 3 * n
            and 5 * j >= n and 25 * (j + 1) <= 7 * n)
    )


def projected_caps(n):
    """Outer grid, without assuming any particular equal-part residual refinement."""
    if n % 30:
        raise ValueError("Use a grid denominator divisible by 30.")
    totals = [0, 0]
    for i in range(n // 30, n // 3 + 1):
        for j in range(i, (n - i) // 2 + 1):
            # s=u+v, eta=37/75, required divisor exponent beta>=3/5.
            s_min = i + j
            s_max = i + j + 2
            if 15 * s_min >= 7 * n:
                continue
            outside_boxes = 23 * s_min < 10 * n and not entirely_in_old_support(i, j, n)
            outside_guard = 15 * (2 * (i + 1) + j + 1) > 8 * n
            if not (outside_boxes or outside_guard) or 75 * (i + 1) < 8 * n:
                continue
            # All earlier selected factors are at least as large as the last.
            # s>=1/15 and eta-s<=(37-5)/75 permit at most five added factors.
            attainable = any(
                75 * s_min + (depth - 1) * 8 * n <= 37 * n
                and 5 * (s_max + depth * (i + 1)) >= 3 * n
                for depth in range(1, 6)
            )
            if not attainable:
                continue
            # Upper bound area/(u*v*w) by taking each coordinate's minimum.
            denominator = i * j * (n - s_max)
            upper = (SCALE * n + denominator - 1) // denominator
            if outside_boxes:
                totals[0] += upper
            if outside_guard:
                totals[1] += upper
    return tuple(Fraction(value, SCALE) for value in totals)


def packet_check():
    """Baker–Harman (2.10) throughout the rectangular box with R=x^.007."""
    for q, r, t, extra in product((175, 177), (254, 256), (172, 174), (0, 14)):
        # Exponents in thousandths. The sums below are affine throughout the box.
        beta = q + r + t + extra
        assert q > t and r > q
        assert 75 * (q + r) < 37000 < 75 * (q + r + t)
        assert 600 < beta < 625 and 2 * beta - 1000 < r < 1500 - 2 * beta
    with localcontext() as ctx:
        ctx.prec = 40
        cost = Decimal(1000) / 7
        for a, b in ((175, 177), (254, 256), (172, 174)):
            cost *= (Decimal(b) / a).ln()
    return cost


def rs_packet_check():
    """Check Robert–Sargos exponents on the enlarged second packet, split at 1/2."""
    for beta, m in product((489, 500, 603), (239, 241)):
        if beta >= 500:
            # Four times the worst exponents, in thousandths.
            assert max(2*beta-1000-m, 2*beta-1500+m, 4*beta-2000-2*m,
                       4*beta-3000) < 0
        if beta <= 500:
            assert max(1000-2*beta-m, m-beta, -2*m, 2*beta-2000) < 0
    with localcontext() as ctx:
        ctx.prec = 40
        return 50 * (Decimal(161)/159).ln() * (Decimal(241)/239).ln() * (Decimal(161)/91).ln()


def check_least_prime_identity():
    """Test the restored terms explicitly, including squares and the empty cofactor."""
    bound = 900
    primes = sieve(bound)
    least = [bound + 1] * (bound + 1)
    for ell in reversed(primes):
        for k in range(ell, bound + 1, ell):
            least[k] = ell
    tested = 0
    for q in (3, 5, 7, 11, 13):
        for z in range(2, q+1):
            candidates = [t for t in primes if z <= t < q]
            for k in range(1, bound+1):
                restored = sum(k % t == 0 and least[k//t] >= t for t in candidates)
                assert int(least[k] >= z) == int(least[k] >= q) + restored
                tested += 1
    return tested


def check_short_windows():
    """Exact one-prime crossings at all specified starts through 10^7."""
    limit = 10**7
    primes = sieve(limit)
    records = (7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733)
    starts = sorted(set(primes[bisect_left(primes, 1000):]).union(records))
    counts = {}
    eligible = set()
    # Intersect prime-start ranges by binary search on exact integer powers.
    def indices(ell, a, b):
        target = ell**1000
        return (bisect_right(starts, target, key=lambda p: p**b),
                bisect_left(starts, target, key=lambda p: p**a))

    for q in primes:
        if q**1000 >= limit**161:
            break
        qlo, qhi = indices(q, 159, 161)
        for r in primes:
            if r**1000 >= limit**241:
                break
            rlo, rhi = indices(r, 239, 241)
            for t in primes:
                if t >= q:
                    break
                d = q*r*t
                stop = bisect_left(starts, d**75, key=lambda p: p**37)
                for p in starts[max(qlo, rlo):min(qhi, rhi, stop)]:
                    eligible.add(p)
                    h = 1 + isqrt(4*p)
                    smaller = primes[:bisect_left(primes, t)]
                    count = sum(all(k % ell for ell in smaller)
                                for k in range(p//d + 1, (p+h)//d + 1))
                    counts[p] = counts.get(p, 0) + count
    failures = []
    with localcontext() as ctx:
        ctx.prec = 40
        for p, count in counts.items():
            if count:
                # Certify the side of the rounded benchmark by bounding ln(p).
                value = Decimal(p).ln()
                cutoff = Decimal("0.002972") * (1 + isqrt(4*p))
                assert count*value.next_plus() < cutoff or count*value.next_minus() > cutoff
                if count * value.next_minus() > cutoff:
                    failures.append(p)
    print("RS finite benchmark: starts, eligible, nonzero, failures, hits:",
          len(starts), len(eligible), sum(v > 0 for v in counts.values()),
          len(failures), sum(counts.values()))
    print("record starts (eligible, hits):", [(p, p in eligible, counts.get(p, 0)) for p in records])
    if failures:
        print("first failing start", min(failures), "hits", counts[min(failures)])


if __name__ == "__main__":
    thresholds = (Fraction(6083388776, 10**10), Fraction(1827850804, 10**10))
    for n in (750, 1500, 3000):
        caps = projected_caps(n)
        # Print outward to six places. The exact thresholds/caps are used above/below.
        upper = [(-(-c * 10**6 // 1)) / 10**6 for c in caps]
        lower = [((t - c) * 10**6 // 1) / 10**6 for t, c in zip(thresholds, caps)]
        print(f"mesh 1/{n}: upper projected measures {upper}; minimum outside masses {lower}")
    assert all(c < t for c, t in zip(caps, thresholds))
    cost = packet_check()
    assert cost < Decimal("0.000148")
    print("16 packet corners passed; local cost coefficient", cost)
    print("Robert–Sargos packet coefficient", rs_packet_check())
    print("Exact least-prime regroupings checked:", check_least_prime_identity())
    check_short_windows()

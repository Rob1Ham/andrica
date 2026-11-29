"""Test the finite partition model and the narrow semiprime band's signed budget."""
from bisect import bisect_left, bisect_right
from fractions import Fraction
from itertools import combinations
from math import factorial, isqrt

import numpy as np
from sympy import factorint

from b1_03_harman_band_countermodel import verify
from b1_12_window_checks import LIMIT, RECORDS, SCALE, log_floor
from b1_17_switching_gate import counts_in, prime_mask, rough_counts
from b1_20_residual_comparison_gate import factor_orders
from b1_21_semiprime_gate import total_cents


def model_check():
    parts, reference, masses = verify()

    def weight(part):
        if min(part) <= 5 or len(part) not in (2, 3, 4):
            return Fraction(0)
        credits = 0
        if len(part) > 2:
            # A slot represents a prime of the given size. Equal sizes may be distinct primes.
            for a, b in combinations(part, 2):
                credits += max(0, (1290 - 100 * (a + b)) // 9)
        return 1 - Fraction(credits, 100)

    for name, coefficient in (
        ("band", lambda p: int(len(p) == 2 and 8 <= min(p) <= 10)),
        ("all", weight),
    ):
        model = sum(coefficient(p) * m for p, m in zip(parts, masses))
        ref = sum(coefficient(p) * m for p, m in zip(parts, reference))
        print(name, "model", model, "reference", ref, "signed", model-ref, flush=True)
        if name == "band":
            assert model < Fraction(181, 100)
        else:
            assert model-ref > Fraction(69, 100)


def compare(num, den, log_bounds, target):
    lo, hi = sorted(n * num for n in log_bounds)
    a, b = target
    above = b*lo > a*den*SCALE
    assert above or b*hi <= a*den*SCALE
    return above


def pair_cap(mesh=60000):
    """Outward upper rectangles for the marked-pair integral, rounded up per cell."""
    assert mesh % 600 == 0
    top = 43*mesh//100
    scale = 10**13
    units = 0
    assert 20*scale*top + 3*mesh**3 < 2**63
    for i in range(mesh//6, (top+1)//2):
        j = np.arange(i, top-i, dtype=np.int64)
        upper_sum = i+j+2
        # Three times the mesh times the smaller of the two level exponents.
        level = np.minimum(3*mesh - 6*upper_sum, 3*mesh//2 - 2*upper_sum)
        den = i*j*level
        num = 20*scale*(top-i-j)
        assert np.all(den > 0)
        units += int(((num+den-1)//den).sum())
    return Fraction(units, scale)


def reservoir_certificate(cap):
    """Use H_n-log(n+1/2) > gamma and an odd alternating exponential sum."""
    def log_lo(n):
        return Fraction(log_floor(n), SCALE)

    unit = Fraction(1, SCALE)
    gamma_upper = sum(Fraction(1, k) for k in range(1, 1001)) - log_lo(2001) + log_lo(2) + unit
    assert 0 < gamma_upper < 1
    exp_lower = sum((-gamma_upper)**k / factorial(k) for k in range(10))
    start = exp_lower * Fraction(800, 117) * Fraction(358, 400) * (log_lo(3) - Fraction(15, 1000))
    switch = 4 * (log_lo(683) + unit - log_lo(585))
    direct = start - switch - cap
    room = direct - (4*(log_lo(2)+unit) - Fraction("0.1201135645878")) + Fraction("0.3045982")
    assert start-switch > Fraction("3.1036946")
    assert direct > Fraction("3.0419531")
    assert room > Fraction("0.6940761")
    print("certified lower endpoints (rough, direct, signed room)", *(float(x) for x in (start-switch, direct, room)))


def canonical_rough(starts, p_arr, ends, primes):
    """Count integers free of primes strictly below floor(p^(117/800))."""
    mask = np.ones(int(ends[-1])+1, dtype=bool)
    result = np.zeros(len(starts), dtype=np.int32)
    begin = 0
    for q in primes:
        stop = bisect_left(starts, (q+1)**800, lo=begin, key=lambda p: p**117)
        if begin < stop:
            result[begin:stop] = counts_in(mask, p_arr[begin:stop], ends[begin:stop])
        if stop == len(starts):
            return result
        mask[q::q] = False
        begin = stop
    raise AssertionError("insufficient primes for canonical cutoff")


def narrow_check():
    prime_list = np.flatnonzero(prime_mask(LIMIT)).tolist()
    starts = [p for p in prime_list if 1000 <= p or p in RECORDS]
    p_arr = np.array(starts, dtype=np.int64)
    ends = np.array([p + 1 + isqrt(4*p) for p in starts], dtype=np.int64)
    primes = prime_list[:bisect_right(prime_list, isqrt(int(ends[-1]))+1)]
    pi = prime_mask(int(ends[-1]) // 2).cumsum(dtype=np.int32)
    short = np.zeros(len(starts), dtype=np.int32)
    long = np.zeros_like(short)
    eligible = np.zeros(len(starts), dtype=bool)
    for q in primes:
        # p^(1/4) <= q <= p^(13/50) and q^6 > Y, all decided in integers.
        cutoff = q**50
        if cutoff > starts[-1]**13:
            break
        a = bisect_left(starts, cutoff, key=lambda p: p**13)
        b = min(bisect_right(starts, q**4), bisect_left(ends, q**6))
        if a >= b:
            continue
        eligible[a:b] = True
        y = ends[a:b]
        for left, counts in ((p_arr[a:b], short), (y // 2, long)):
            counts[a:b] += np.maximum(0, pi[y // q] - pi[np.maximum(q-1, left // q)])

    s_all, l_all = total_cents(p_arr, ends, primes)
    end = int(ends[-1])
    orders = factor_orders(primes, end)
    composites = ((orders >= 2) & (orders <= 5)).astype(np.int32)
    raw = rough_counts(6, primes, p_arr, ends, end, composites)
    paid = 100*raw.astype(np.int64) - s_all
    assert np.all(paid >= 0)
    cap = pair_cap()
    reservoir_certificate(cap)
    print("marked-pair upper quadrature", cap, float(cap), flush=True)
    r6 = rough_counts(6, primes, p_arr, ends, end)
    r8 = rough_counts(8, primes, p_arr, ends, end)
    rz = canonical_rough(starts, p_arr, ends, primes)
    assert np.all(rz >= r6)
    failures = [0]*11
    last = [None]*11
    first = [None]*11
    record_failures = [[] for _ in failures]
    for i, p in enumerate(starts):
        y, s, l = int(ends[i]), int(short[i]), int(long[i])
        h = y-p
        band = s*y - 2*h*l
        rest = int(s_all[i])*y - 2*h*int(l_all[i]) - 100*band
        lp = log_floor(p)
        for j, (num, den, target) in enumerate((
            (s, h, (213448, 10**6)), (band, h*y, (160804, 10**6)),
            (rest, 100*h*y, (139, 1000)), (int(paid[i]), 100*h, (cap.numerator, cap.denominator)),
            (rest, 100*h*y, (419, 1000)), (int(r8[i]-r6[i]), h, (1395953, 10**6)),
            (-int(r6[i]), h, (-2998496, 10**6)),
            (rest, 100*h*y, (529, 1000)), (int(rz[i]-r6[i]), h, (619533, 10**6)),
            (-int(rz[i]), h, (-3723226, 10**6)), (-int(r6[i]), h, (-3103694, 10**6)),
        )):
            if compare(num, den, (lp, lp+1), target):
                failures[j] += 1
                last[j] = p
                if first[j] is None:
                    first[j] = p
                if p in RECORDS:
                    record_failures[j].append(p)
        if p in RECORDS:
            independent = 0
            for n in range(p+1, y+1):
                factors = factorint(n)
                if sum(factors.values()) == 2:
                    q = min(factors)
                    independent += int(q**6 > y and q**4 >= p and q**50 <= p**13)
            assert independent == s
            print("record", p, "narrow short", s, "long", l)
    print("starts", len(starts), "eligible", int(eligible.sum()), "positive", int((short>0).sum()))
    print("failures (direct .213448, signed .160804, complement .139, paid cap, "
          "complement .419, switching >1.395953, R6 <2.998496, complement .529, "
          "canonical switch >.619533, starting rough <3.723226, R6 <3.103694)",
          failures, "first", first, "last", last)
    print("nonzero paid charge", int((paid>0).sum()), "nonzero switch", int((r8>r6).sum()),
          "failed records in predicate order", record_failures)


if __name__ == "__main__":
    model_check()
    narrow_check()

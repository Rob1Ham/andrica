"""Test the B1_19 signed comparison with both intervals evaluated at the same cutoffs."""

from bisect import bisect_left
from math import isqrt

import numpy as np

from b1_12_window_checks import LIMIT, RECORDS, SCALE, log_floor
from b1_17_switching_gate import prime_mask, rough_counts
from b1_19_credit_gate import pair_credits


def factor_orders(primes, end):
    leftover = np.arange(end + 1, dtype=np.int32)
    orders = np.zeros(end + 1, dtype=np.int8)
    for q in primes:
        if q * q > end:
            break
        power = q
        while power <= end:
            orders[power::power] += 1
            leftover[power::power] //= q
            power *= q
    return orders + (leftover > 1)


def semiprime_counts(primes, flags, starts, ends):
    """Count middle and all rough semiprimes by their smaller prime, including squares."""
    pi = flags.cumsum(dtype=np.int32)
    short = np.zeros(len(starts), dtype=np.int64)
    long = np.zeros_like(short)
    all_short = np.zeros_like(short)
    all_long = np.zeros_like(short)
    p = np.asarray(starts, dtype=np.int64)
    for q in primes:
        if q * q > ends[-1]:
            break
        # q^1000 <= p^499, p^17 < q^100, Y < q^6.
        first = bisect_left(ends, q*q)
        stop = bisect_left(ends, q**6) if q**6 <= int(ends[-1]) else len(ends)
        if first >= stop:
            continue
        mid_first = bisect_left(starts, q**1000, first, stop, key=lambda v: v**499)
        mid_stop = bisect_left(starts, q**100, mid_first, stop, key=lambda v: v**17)
        region = slice(first, stop)
        upper = pi[ends[region] // q]
        for left, counts, all_counts in ((p[region], short, all_short), (ends[region] // 2, long, all_long)):
            lower = pi[np.maximum(q - 1, left // q)]
            packet = np.maximum(0, upper - lower)
            all_counts[region] += packet
            counts[mid_first:mid_stop] += packet[mid_first-first:mid_stop-first]
    return short, long, all_short, all_long


def direct_cents(p, left, y):
    """Independent trial division for small starts, with integer credit cutoffs."""
    total = 0
    for m in range(left + 1, y + 1):
        n, d, factors = m, 2, []
        while d * d <= n:
            while n % d == 0:
                factors.append(d)
                n //= d
            d += 1
        if n > 1:
            factors.append(n)
        if len(factors) not in (2, 3, 4) or factors[0]**6 <= y:
            continue
        q = factors[0]
        if len(factors) == 2 and (q**100 <= p**17 or q**1000 > p**499):
            continue
        total += 100
        if len(factors) > 2 and len(set(factors)) == len(factors):
            for i, q in enumerate(factors):
                for r in factors[i + 1:]:
                    total -= sum((q*r)**1000 <= m**(430-3*j) for j in range(1, 33))
    return total


def main():
    end = LIMIT + 1 + isqrt(4 * LIMIT)
    flags = prime_mask(end)
    primes = np.flatnonzero(flags).tolist()
    starts = [p for p in primes if 1000 <= p <= LIMIT or p in RECORDS]
    p = np.asarray(starts, dtype=np.int64)
    y = np.array([v + 1 + isqrt(4*v) for v in starts], dtype=np.int64)
    short_pairs, long_pairs, all_short_pairs, all_long_pairs = semiprime_counts(primes, flags, starts, y)
    omega = factor_orders(primes, end)
    triple_quartet_cents = 100 * ((omega == 3) | (omega == 4)).astype(np.int32)
    triple_quartet_cents -= pair_credits(primes, end)
    # Even before imposing roughness, the signed prefix sums fit counts_in's int32.
    assert np.abs(triple_quartet_cents).sum(dtype=np.int64) < np.iinfo(np.int32).max
    short = 100 * short_pairs + rough_counts(6, primes, p, y, end, triple_quartet_cents)
    long = 100 * long_pairs + rough_counts(6, primes, y // 2, y, end, triple_quartet_cents)
    failures = []
    all_failures = []
    best_all = (0.0, 0)
    best_direct_all = (0.0, 0)
    best_lower, best_upper, best_den = 0, 0, 1
    for i, v in enumerate(starts):
        top = int(y[i])
        h = top - v
        s, l = int(short[i]), int(long[i])
        # J = (Y/2, Y] has real length Y/2, even for odd Y.
        num = s * top - 2 * l * h
        den = 100 * h * top
        lp = log_floor(v)
        lower, upper = sorted((num * lp, num * (lp + 1)))
        exceeds = 25 * lower > 2 * den * SCALE
        assert exceeds or 25 * upper <= 2 * den * SCALE
        if exceeds:
            failures.append(v)
        s_all = s + 100 * int(all_short_pairs[i] - short_pairs[i])
        l_all = l + 100 * int(all_long_pairs[i] - long_pairs[i])
        all_num = s_all * top - 2 * l_all * h
        all_lower, all_upper = sorted((all_num * lp, all_num * (lp + 1)))
        all_exceeds = 10 * all_lower > 3 * den * SCALE
        assert all_exceeds or 10 * all_upper <= 3 * den * SCALE
        if all_exceeds:
            all_failures.append(v)
        best_all = max(best_all, (all_lower / (den*SCALE), v))
        best_direct_all = max(best_direct_all, (s_all * lp / (100*h*SCALE), v))
        if lower * best_den > best_upper * den:
            best_lower, best_upper, best_den = lower, upper, den
            worst = (v, s, l, h, top)
        else:
            assert upper * best_den < best_lower * den
        if v in RECORDS or v == 88019:
            print(v, 'short and long cents', s, l, 'difference', lower/(den*SCALE), 'above .08', exceeds)
        if v in (7, 23, 113, 1327):
            assert (s, l) == (direct_cents(v, v, top), direct_cents(v, top//2, top))
        if v == 88019:
            assert s == 12170
    print('tested', len(starts), 'above .08', len(failures), 'first', failures[0], 'last', failures[-1])
    print('greatest discrepancy', worst, 'enclosure numerators', best_lower, best_upper,
          'denominator', best_den*SCALE, 'display', best_lower/(best_den*SCALE))
    for lo, hi in ((1000, 10000), (10000, 100000), (100000, 1000000), (1000000, LIMIT)):
        print(lo, hi, 'above .08', bisect_left(failures, hi) - bisect_left(failures, lo),
              'of', bisect_left(starts, hi) - bisect_left(starts, lo))
    print('all semiprime bands, above .30', len(all_failures), 'last', all_failures[-1:],
          'largest displayed discrepancy', best_all)
    print('all semiprime bands, largest displayed direct rate', best_direct_all)


if __name__ == '__main__':
    main()

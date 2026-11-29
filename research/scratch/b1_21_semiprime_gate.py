"""Measure the fourth-root to cube-root prime-pair band in the B1_20 signed comparison."""
from bisect import bisect_left, bisect_right
from math import isqrt

import numpy as np

from b1_12_window_checks import LIMIT, RECORDS, SCALE, log_floor
from b1_17_switching_gate import prime_mask, rough_counts
from b1_19_credit_gate import pair_credits
from b1_20_residual_comparison_gate import factor_orders, semiprime_counts


def band_counts(starts, ends, primes):
    """Count q <= r in both intervals with p <= q^4, q^3 <= p, Y < q^6."""
    first_q = max(2, isqrt(isqrt(int(starts[0]))))
    pi = prime_mask(int(ends[-1]) // first_q).cumsum(dtype=np.int32)
    short = np.zeros(len(starts), dtype=np.int32)
    long = np.zeros_like(short)
    for q in primes:
        if q**3 > int(starts[-1]):
            break
        a = bisect_left(starts, q**3)
        b = min(bisect_right(starts, q**4), bisect_left(ends, q**6))
        if a >= b:
            continue
        y = ends[a:b]
        upper = pi[y // q]
        for lower, counts in ((starts[a:b], short), (y // 2, long)):
            counts[a:b] += np.maximum(0, upper - pi[np.maximum(q-1, lower // q)])
    return short, long


def total_cents(starts, ends, primes):
    """Use the B1_19 credits once on all rough integers with two to four factors."""
    end = int(ends[-1])
    orders = factor_orders(primes, end)
    weights = (100 * ((orders >= 2) & (orders <= 4))).astype(np.int32)
    del orders
    weights -= pair_credits(primes, end)
    # On the larger holdouts this also keeps counts_in's int32 prefix sums in range.
    for q in primes:
        if q**6 > int(ends[0]):
            break
        weights[q::q] = 0
    assert np.abs(weights).sum(dtype=np.int64) < np.iinfo(np.int32).max
    return (rough_counts(6, primes, starts, ends, end, weights),
            rough_counts(6, primes, ends // 2, ends, end, weights))


def check_records(starts, ends, short, long):
    """Independently classify each integer in both intervals by its least prime factor."""
    end = int(ends[bisect_left(starts, max(RECORDS))])
    flags = prime_mask(end)
    least = np.zeros(end + 1, dtype=np.int32)
    for q in reversed(np.flatnonzero(flags[:isqrt(end)+1]).tolist()):
        least[q*q::q] = q
    for p in RECORDS:
        i = bisect_left(starts, p)
        y = int(ends[i])
        left = y // 2
        n = np.arange(left+1, y+1)
        q = least[n]
        # Keep q^6 in int64 by restricting to q^3 <= p first.
        keep = (q > 0) & (q.astype(np.int64)**3 <= p)
        n, q = n[keep], q[keep].astype(np.int64)
        hit = (p <= q**4) & (q**6 > y) & flags[n // q]
        assert (np.count_nonzero(hit & (n > p)), np.count_nonzero(hit)) == (short[i], long[i])


def bounds(num, den, lp):
    lo, hi = sorted((num * lp, num * (lp+1)))
    return lo, hi, den


def above(interval, a, b):
    lo, hi, den = interval
    yes = b*lo > a*den
    assert yes or b*hi <= a*den
    return yes


def diagnose(start_list, required=False):
    starts = np.array(start_list, dtype=np.int64)
    ends = np.array([p + 1 + isqrt(4*p) for p in start_list], dtype=np.int64)
    primes = np.flatnonzero(prime_mask(isqrt(int(ends[-1]))+1)).tolist()
    short, long = band_counts(starts, ends, primes)
    all_short, all_long = total_cents(starts, ends, primes)
    if required:
        assert len(starts) == 664414
        check_records(starts, ends, short, long)
    names = ('band', 'remainder', 'total', 'band_short_rate', 'total_short_rate')
    old_exceeds = 0
    if not required:
        # Run the audit's narrower signed comparison on the fresh heights as well.
        mid_s, mid_l, all_s, all_l = semiprime_counts(
            primes, prime_mask(int(ends[-1])), start_list, ends)
        old_short = all_short - 100*(all_s-mid_s)
        old_long = all_long - 100*(all_l-mid_l)
        names += ('original_signed',)
    n_exceed = [0, 0, 0]
    over_035 = []
    over_058 = 0
    joined = [0, 0, 0, 0]
    maxima = {}
    total_failures = []
    negative_band_on_failures = 0
    two, three, five = map(log_floor, (2, 3, 5))
    # Three times C = 20 log 3 + 4 log 2 - 12 log 5, from
    # C = (8/3)log(3/2) + 4log(6/5). The long coefficient is log(3/2).
    cap3_lo = 20*three + 4*two - 12*(five+1)
    signed3_lo = 17*three + 7*two - 12*(five+1)
    bt_exceeds = direct_cap_exceeds = signed_cap_exceeds = 0
    candidate_diff = np.zeros(len(starts)+1, dtype=np.int32)
    for q in primes:
        if q**3 > start_list[-1]:
            break
        a = bisect_left(starts,q**3)
        b = min(bisect_right(starts,q**4),bisect_left(ends,q**6))
        if a < b:
            candidate_diff[a] += 1
            candidate_diff[b] -= 1
    eligible = np.count_nonzero(candidate_diff[:-1].cumsum())
    for i, p in enumerate(start_list):
        y = int(ends[i])
        h = y-p
        den = 100*h*y*SCALE
        lp = log_floor(p)
        a, b = int(short[i]), int(long[i])
        c, d = int(all_short[i]), int(all_long[i])
        band_num = 100*(a*y - 2*b*h)
        total_num = c*y - 2*d*h
        nums = (band_num, total_num-band_num, total_num, 100*a*y, c*y)
        if not required:
            nums += (int(old_short[i])*y - 2*int(old_long[i])*h,)
        rates = [bounds(v, den, lp) for v in nums]
        if not required:
            old_exceeds += above(rates[-1], 2, 25)
        flags = [above(v,3,10) for v in rates[:3]]
        if above(rates[2],7,20):
            over_035.append(p)
        over_058 += above(rates[2],29,50)
        for k, flag in enumerate(flags):
            n_exceed[k] += flag
        if flags[2]:
            joined[int(flags[0]) + 2*int(flags[1])] += 1
            total_failures.append(i)
            negative_band_on_failures += band_num < 0
        slo, shi, sden = rates[3]
        bad = slo*SCALE > (4*(two+1))*sden
        assert bad or shi*SCALE <= 4*two*sden
        bt_exceeds += bad
        direct_cap_exceeds += above(rates[3], cap3_lo+36, 3*SCALE)
        signed_cap_exceeds += above(rates[0], signed3_lo+36, 3*SCALE)
        # Comparing against either end must give the same verdict at all starts.
        assert above(rates[3], cap3_lo, 3*SCALE) == above(rates[3], cap3_lo+36, 3*SCALE)
        assert above(rates[0], signed3_lo, 3*SCALE) == above(rates[0], signed3_lo+36, 3*SCALE)
        for name, (lo, hi, denom) in zip(names, rates):
            if name not in maxima or lo*maxima[name][2] > maxima[name][1]*denom:
                maxima[name] = (lo, hi, denom, i)
            else:
                other_lo, other_hi, other_den, _ = maxima[name]
                assert hi*other_den < other_lo*denom or lo == hi == other_lo == other_hi == 0

    def row(i):
        p, y = start_list[i], int(ends[i])
        h = y-p
        a, b, c, d = int(short[i]), int(long[i]), int(all_short[i]), int(all_long[i])
        lp = log_floor(p) / SCALE
        band = lp*(a/h-2*b/y)
        total = lp*(c/(100*h)-2*d/(100*y))
        return (p, h, a, b, c, d, band, total-band, total)
    print('range,starts,eligible-q,positive-band-short', (start_list[0],start_list[-1]),
          len(starts), eligible, np.count_nonzero(short))
    print('above .30 (band,remainder,total)', n_exceed,
          'total exceedances (neither,band only,remainder only,both)',joined,
          'band short above 4log2',bt_exceeds,
          'band direct above C, signed above C-log(3/2)',direct_cap_exceeds,signed_cap_exceeds)
    print('row = p, H, short band, long band, short total cents, long total cents, D_band, D_rest, D_all')
    print('total above .35',len(over_035),'starts',over_035,'total above .58',over_058)
    for name, (lo,hi,den,i) in maxima.items():
        print('max',name,'enclosure numerators,denominator',lo,hi,den,'display',lo/den,'row',row(i))
    if total_failures:
        rows = [row(i) for i in total_failures]
        print('first and last total failures',rows[0][0],rows[-1][0],
              'negative band among total failures',negative_band_on_failures)
        print('smallest and largest band on total failures (display)',
              min(rows,key=lambda r: r[6]), max(rows,key=lambda r: r[6]))
    if not required:
        print('original weighted residual signed above .08',old_exceeds)
    if required:
        assert n_exceed[2] == 28 and start_list[maxima['total'][3]] == 1321
        for p in RECORDS:
            print('record',row(bisect_left(starts,p)))
    print(flush=True)


def primes_on_block(lo, hi):
    keep = np.ones(hi-lo+1, dtype=bool)
    for q in np.flatnonzero(prime_mask(isqrt(hi))).tolist():
        keep[(-lo)%q::q] = False
    return (lo + np.flatnonzero(keep)).tolist()


if __name__ == '__main__':
    required_starts = [p for p in np.flatnonzero(prime_mask(LIMIT)).tolist()
                       if p >= 1000 or p in RECORDS]
    diagnose(required_starts, required=True)
    for q in (17,19):
        center = q**6
        radius = 2*(1 + isqrt(4*center))
        print('sixth-power holdout',q,'requested range',center-radius,center+radius)
        diagnose(primes_on_block(center-radius,center+radius))

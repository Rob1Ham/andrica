"""Certify the signed pair inequality at every prime start through ten million."""
from array import array
from bisect import bisect_left, bisect_right
from collections import Counter
from itertools import accumulate
from math import isqrt

from b1_23_richert_gate import RECORDS, primes_to
from b1_25_transfer_gate import factor_interval
from b1_40_mixed_pairs import LIMIT, RELAXED, above, observe

SIDE = 16
LIMIT_P = 10**7


def prefix_tables(end):
    primes = primes_to(end)
    prime_flags = bytearray(end+1)
    semi_flags = bytearray(end+1)
    for i, q in enumerate(primes):
        prime_flags[q] = 1
        if q*q <= end:
            for j in range(i, bisect_right(primes, end//q)):
                semi_flags[q*primes[j]] = 1
    return primes, array('I', accumulate(prime_flags)), array('I', accumulate(semi_flags))


def certify(p, h, prime, semi):
    # Extend cumulative counts periodically. Offset 0 represents the site p+h.
    # prime_less and semi_less count strictly below a cut; the others include it.
    prime_le, prime_less, semi_le, semi_less = [], [], [], []
    for k in range(SIDE):
        offset, remainder = divmod(k*h, SIDE)
        end = p+offset
        prime_le.append(prime[end]-prime[p])
        semi_le.append(semi[end]-semi[p])
        endpoint = end if offset else p+h
        prime_less.append(prime_le[-1] - (remainder==0 and prime[endpoint]>prime[endpoint-1]))
        semi_less.append(semi_le[-1] - (remainder==0 and semi[endpoint]>semi[endpoint-1]))
    for counts, period in ((prime_le,prime[p+h]-prime[p]),(prime_less,prime[p+h]-prime[p]),
                           (semi_le,semi[p+h]-semi[p]),(semi_less,semi[p+h]-semi[p])):
        counts.extend(v+period for v in counts[:SIDE//2+1])
    for k in range(SIDE):
        upper = semi_le[k+SIDE//2+1] - semi_less[k]
        lower = prime_less[k+SIDE//2] - prime_le[k+1]
        if upper > 6*lower:
            return False
    return True


def main():
    primes, prime, semi = prefix_tables(LIMIT_P+isqrt(4*LIMIT_P)+1)
    starts = sorted(set(primes[bisect_left(primes, 1000):bisect_right(primes,LIMIT_P)]) | set(RECORDS))
    stats = Counter()
    fallback = []
    for p in starts:
        h = 1+isqrt(4*p)
        if certify(p,h,prime,semi):
            stats['semicircle certificate'] += 1
        else:
            exact = observe(p,factor_interval(p,h),verify=(p in RECORDS))
            stats['full weighted evaluation'] += 1
            for label, cutoff in [('positive',0),('first bound',LIMIT),('second bound',RELAXED)]:
                stats[label] += above(*exact['E'],cutoff)
            fallback.append(p)
    assert sum(stats[k] for k in ('semicircle certificate','full weighted evaluation')) == len(starts)
    assert len(starts) == 664414 and stats['positive'] == 0
    print('prime starts',len(starts),'first',starts[0],'last',starts[-1],dict(stats))
    print('fallback ranges', (min(fallback),max(fallback)) if fallback else None)
    print('record fallbacks', sorted(set(RECORDS)&set(fallback)))


if __name__ == '__main__':
    main()

"""Test the even and small-prime-free cofactor balances in true Andrica windows."""

from bisect import bisect_right
from fractions import Fraction as F
from math import gcd, isqrt, prod
from typing import NamedTuple

from b1_23_richert_gate import root_floor
from b1_24_rough_gate import HOLDOUT, RECORDS, SCALE, factors, log_floor, primes_to
from b1_25_candidate_gate import select_deficient
from b1_26_cofactor_gate import HARMONIC_SCALE, add, subtract


class Result(NamedTuple):
    p: int
    u: int
    width: int
    prime_count: int
    even: tuple
    complement: tuple
    rough: tuple
    rough_error: tuple


def observe(p):
    h = isqrt(4*p)+1
    lp = log_floor(p)
    z = root_floor(p, 1, 3)
    m_max = p//z
    u = lp//(4*SCALE)
    assert u == (lp+1)//(4*SCALE)
    primorial = prod(primes_to(u))
    # Each m in [2,M] belongs to one of the rough/complement classes.
    # The even class is a separate, possibly overlapping check.
    classes = [[], [], []]
    membership = []
    for m in range(m_max+1):
        indices = []
        if m >= 2:
            indices = [1 if gcd(m,primorial)>1 else 2]
            if m % 2 == 0:
                indices.append(0)
            for i in indices:
                classes[i].append(m)
        membership.append(indices)
    observed = [0,0,0]
    counts = [0,0,0]
    prime_count = 0
    for n in range(p+1,p+h+1):
        fs = factors(n)
        prime_count += len(fs) == 1
        for r in set(fs):
            m = n//r
            if m > m_max or m < 2:
                continue
            assert r > z
            for i in membership[m]:
                observed[i] += log_floor(r)
                counts[i] += 1
    if p in RECORDS:
        # Independently count each row from the list of primes in the theta interval.
        primes = primes_to((p+h)//2)
        for i, rows in enumerate(classes):
            hits = [r for m in rows for r in
                    primes[bisect_right(primes,p//m):bisect_right(primes,(p+h)//m)]]
            assert len(hits) == counts[i] and sum(log_floor(r) for r in hits) == observed[i]
    rates = []
    for i, rows in enumerate(classes):
        lo = sum(HARMONIC_SCALE//m for m in rows)
        reference = (F(lo,HARMONIC_SCALE),F(lo+len(rows),HARMONIC_SCALE))
        raw = F(observed[i],h*SCALE), F(observed[i]+counts[i],h*SCALE)
        rates.append(subtract(raw,reference))
    density = F(prime_count*lp,h*SCALE), F(prime_count*(lp+1),h*SCALE)
    error = subtract(add(rates[2],density),(1,1))
    return Result(p,u,h,prime_count,*rates,error)


def report(label,rows):
    tol = F(1,10)
    print(label,'starts / entries / U<2 / empty',len(rows),sum(r.width for r in rows),
          sum(r.u < 2 for r in rows),sum(r.prime_count == 0 for r in rows))
    for name in ('even','complement','rough','rough_error'):
        scores = [(getattr(r,name),r.p) for r in rows]
        smallest,pmin = min(scores)
        largest,pmax = max(scores,key=lambda pair: pair[0][1])
        assert all(hi-lo<F(1,10**14) for (lo,hi),_ in scores)
        print(name,'range (rounded) and anchors',f'{float(smallest[0]):.9f}',pmin,
              f'{float(largest[1]):.9f}',pmax)
        if name != 'rough':
            bad = [p for (lo,hi),p in scores if lo > tol or hi < -tol]
            assert all(lo > tol or hi < -tol or -tol <= lo <= hi <= tol
                       for (lo,hi),_ in scores)
            print('  abs > 0.10',len(bad),'first',bad[:4])
    print(flush=True)


if __name__ == '__main__':
    primes = primes_to(11_000_001+isqrt(4*11_000_000))
    deficient,populations = select_deficient(primes)
    holdout = primes[bisect_right(primes,HOLDOUT[0]-1):bisect_right(primes,HOLDOUT[1])]
    print('screened primary and holdout',populations,'selected',len(deficient),flush=True)
    results = {p:observe(p) for p in sorted(set(deficient)|set(RECORDS)|set(holdout))}
    for name, starts in [('full low',deficient),('nine records',RECORDS),('holdout full',holdout)]:
        report(name,[results[p] for p in starts])

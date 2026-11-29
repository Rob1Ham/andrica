"""Exact cents of factor-pair credit in each prescribed Andrica window."""
from fractions import Fraction
from math import isqrt

import numpy as np

from b1_12_window_checks import LIMIT, RECORDS, SCALE, log_floor
from b1_17_switching_gate import (
    prime_mask, counts_in, rough_counts, omega_five_mask,
    least_q_semi, balanced_semiprimes,
)


def squarefree_triples_quartets(primes, end):
    left = np.arange(end+1, dtype=np.int32)
    distinct = np.zeros(end+1, dtype=np.int8)
    squarefree = np.ones(end+1, dtype=bool)
    for q in primes:
        if q*q > end:
            break
        squarefree[q*q::q*q] = False
        # One factor q is enough when testing squarefree numbers.
        distinct[q::q] += 1
        left[q::q] //= q
    distinct += left > 1
    return squarefree & (distinct >= 3) & (distinct <= 4)


def pair_credits(primes, end):
    """Sum the 1-cent threshold events over distinct primes on squarefree integers."""
    credits = np.zeros(end+1, dtype=np.int32)
    maximum = {j: end**(430-3*j) for j in range(1,33)}
    for i,q in enumerate(primes):
        if (q*q)**1000 > maximum[1]:
            break
        for r in primes[i+1:]:
            d = q*r
            power = d**1000
            if power > maximum[1]:
                break
            changes = np.zeros(end//d+1, dtype=np.int8)
            for j in range(1,33):
                if power > maximum[j]:
                    break
                k = 430-3*j
                onset = int(d**(1000/k))
                while onset**k < power:
                    onset += 1
                while (onset-1)**k >= power:
                    onset -= 1
                assert (onset-1)**k < power <= onset**k
                pos=(onset+d-1)//d
                if pos<len(changes):
                    changes[pos] += 1
            credits[::d] += np.cumsum(changes,dtype=np.int32)
    credits[~squarefree_triples_quartets(primes,end)] = 0
    return credits


def check_record(p, end, flags):
    """Independently factor every integer at the nine record starts."""
    credit = k_count = 0
    for m in range(p+1,end+1):
        n, factors, d = m, [], 2
        while d*d<=n:
            while n%d==0:
                factors.append(d)
                n//=d
            d += 1
        if n>1:
            factors.append(n)
        if flags[m] or factors[0]**6<=end or len(factors)>4:
            continue
        if len(factors)==2 and (factors[0]**100<=p**17 or factors[0]**1000>p**499):
            continue
        k_count += 1
        if len(factors)<3 or len(set(factors))!=len(factors):
            continue
        cents=sum(sum((q*r)**1000<=m**(430-3*j) for j in range(1,33))
                  for i,q in enumerate(factors) for r in factors[i+1:])
        assert 0<=cents<=100
        credit+=cents
    return k_count,credit


def main():
    end=LIMIT+1+isqrt(4*LIMIT)
    flags=prime_mask(end)
    primes=[int(v) for v in np.flatnonzero(flags)]
    starts=np.array([p for p in primes if (1000<=p<=LIMIT or p in RECORDS)],dtype=np.int64)
    ends=np.array([int(p)+1+isqrt(4*int(p)) for p in starts],dtype=np.int64)
    c6=rough_counts(6,primes,starts,ends,end)-counts_in(flags,starts,ends)
    c5=rough_counts(6,primes,starts,ends,end,omega_five_mask(primes,end))
    small=least_q_semi(primes,flags,starts,ends,end,Fraction(17,100))
    balanced=balanced_semiprimes(primes,list(map(int,starts)),end)
    k_count=c6-c5-small-balanced
    raw=pair_credits(primes,end)
    # Raw cents before the per-window rough cutoff can exceed 100. All prefix
    # sums are nonnegative; this verifies the int32 range used by counts_in.
    assert int(raw.sum(dtype=np.int64)) < np.iinfo(np.int32).max
    credit=rough_counts(6,primes,starts,ends,end,raw)
    cents=100*k_count-credit
    assert np.min(cents)>=0 and len(starts)==664414
    threshold=Fraction('2.4050633050532566')-Fraction(1,20)
    failures=0
    bestlo,besthi,besth=0,0,1
    for i,entry in enumerate(starts):
        p,y=int(entry),int(ends[i])
        h=y-p
        lp=log_floor(p)
        amount=int(cents[i])
        lo,hi=amount*lp,amount*(lp+1)
        limit=100*SCALE*h*threshold.numerator
        below = hi*threshold.denominator < limit
        assert below or lo*threshold.denominator >= limit
        failures += not below
        if lo*besth>besthi*h:
            bestlo,besthi,besth=lo,hi,h
            worst=p
            maximum=(int(k_count[i]),int(credit[i]),amount)
        else:
            assert hi*besth<bestlo*h
        if p in RECORDS:
            assert check_record(p,y,flags)==(int(k_count[i]),int(credit[i]))
            print('record',p,'K',k_count[i],'credit cents',credit[i],
                  'residual cents',amount,'passed',below,flush=True)
    assert failures==0 and np.count_nonzero(credit)==660842
    assert worst==88019 and maximum==(122,30,12170)
    print('eligible',len(starts),'positive residual',np.count_nonzero(cents),
          'positive credit',np.count_nonzero(credit),'failures',failures)
    print('maximum at',worst,'H',besth,'(K, credit cents, residual cents)',maximum)
    denominator=100*SCALE*besth
    print('exact enclosure endpoints',Fraction(bestlo,denominator),Fraction(besthi,denominator))
    print('normalized upper (decimal display)',float(Fraction(besthi,denominator)))


if __name__ == '__main__':
    main()

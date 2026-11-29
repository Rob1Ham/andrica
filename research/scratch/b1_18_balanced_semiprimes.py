"""Exact balanced-packet counts in every stipulated Andrica window."""
from array import array
from bisect import bisect_left, bisect_right
from decimal import Decimal, localcontext
from fractions import Fraction
from math import gcd, isqrt, lcm

from b1_12_window_checks import primes_to, RECORDS

LIMIT = 10**7
END = LIMIT+1+isqrt(4*LIMIT)
SCALE = 10**18


def last_start(q):
    """Greatest p with p**499 < q**1000, capped at LIMIT."""
    lo, hi = 0, LIMIT+1
    target = q**1000
    while lo+1 < hi:
        mid = (lo+hi)//2
        if mid**499 < target:
            lo = mid
        else:
            hi = mid
    return lo


def add(diff, starts, lo, hi):
    first, end = bisect_left(starts,lo), bisect_right(starts,hi)
    if end > first:
        diff[first] += 1
        diff[end] -= 1


def log_floor(n):
    with localcontext() as ctx:
        ctx.prec = 32
        v = Decimal(n).ln()
        lo, hi = int(v.next_minus()*SCALE), int(v.next_plus()*SCALE)
        assert lo == hi
        return lo


def check_square():
    """Independent rational audit of the two-coordinate Selberg diagonal at R=12."""
    # (squarefree integer, mu, phi) through the chosen radius.
    terms = [(1,1,1), (2,-1,1), (3,-1,2), (5,-1,4), (6,1,2),
             (7,-1,6), (10,1,4), (11,-1,10)]
    radius = 12
    terms = {(a,b):(ma*mb,pa*pb) for a,ma,pa in terms for b,mb,pb in terms
             if a*b<=radius}
    G = sum(Fraction(1,phi) for _,phi in terms.values())
    weights = {}
    for (a,b),(mu,phi) in terms.items():
        restricted = sum(Fraction(1,pk) for (u,v),(_,pk) in terms.items()
                         if a*b*u*v<=radius and gcd(a,u)==gcd(b,v)==1)
        weights[a,b] = Fraction(mu*a*b,phi)*restricted/G
    assert (2,2) in weights and weights[1,1]==1 and all(abs(x)<=1 for x in weights.values())
    form = sum(ld*le/Fraction(lcm(a,c)*lcm(b,d)) for (a,b),ld in weights.items()
               for (c,d),le in weights.items())
    assert form == 1/G


def main():
    check_square()
    primes = primes_to(END)
    small_primes = set(primes[:bisect_right(primes,11000)])
    starts = [p for p in primes if (1000<=p<=LIMIT) or p in RECORDS]
    assert len(starts)==664414
    counts = array('i',[0])*(len(starts)+1)
    eligible = array('i',[0])*(len(starts)+1)
    for j,q in enumerate(primes):
        if q*q>END:
            break
        upper=last_start(q)
        min_start=q*q+1-2*q
        add(eligible,starts,min_start,upper)
        if min_start>upper:
            continue
        largest=upper+1+isqrt(4*upper)
        for r in primes[j:bisect_right(primes,largest//q)]:
            n=q*r
            add(counts,starts,n+1-isqrt(4*n),min(upper,n-1))
    hits = possibilities = fails = nonzero = tested_q = total = 0
    first = None
    for i,p in enumerate(starts):
        hits += counts[i]
        possibilities += eligible[i]
        assert not hits or possibilities
        H = isqrt(4*p)+1
        if p < 10000:
            direct = sum(1 for n in range(p+1,p+H+1)
                         for q in range(2,isqrt(n)+1) if n%q==0 and
                         q in small_primes and n//q in small_primes and q**1000>p**499)
            assert hits == direct
        if hits:
            lp = log_floor(p)
            # Cap 128/1000 = 16/125 in units of H/log(p).
            fail = 125*hits*lp > 16*H*SCALE
            assert fail == (125*hits*(lp+1)>16*H*SCALE)
        else:
            fail=False
        total += hits
        tested_q += possibilities>0
        nonzero += hits>0
        fails += fail
        if fail and first is None:
            first=(p,hits,H)
        if p in RECORDS:
            print('record',p,'eligible q',possibilities,'semiprimes',hits,'fail',fail)
    print('starts, eligible q, nonempty, failures, interval incidences:',len(starts),tested_q,nonzero,fails,total)
    print('first failure',first)


if __name__ == '__main__':
    main()

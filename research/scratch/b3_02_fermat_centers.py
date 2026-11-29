"""Actual-height tests of unions of proper Fermat-difference certificates.

Run python3 -B research/scratch/b3_02_fermat_centers.py (stdlib).
The finite family precredits proper divisors 2,3,5 and uses every integer
center through the specified ceiling. Prime-free gap interiors allow an
exact minimum set-cover test for additional prime labels.
"""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from math import factorial, isqrt, prod

RECORDS = (7,23,113,1327,31397,370261,492113,1357201,2010733)
SCALE = 10**18


@lru_cache(None)
def log_floor(n):
    with localcontext() as ctx:
        ctx.prec = 50
        v = Decimal(n).ln()
        lo = (Fraction(v.next_minus())*SCALE).__floor__()
        assert lo==(Fraction(v.next_plus())*SCALE).__floor__()
        return lo


def root_floor(p, a, b):
    target = p**a
    lo,hi = 0,1
    while hi**b<=target:
        hi *= 2
    while lo+1<hi:
        mid = (lo+hi)//2
        if mid**b<=target:
            lo = mid
        else:
            hi = mid
    return lo


def smallest_factor(n):
    if n%2==0:
        return 2
    return next((d for d in range(3,isqrt(n)+1,2) if n%d==0),n)


def primes_to(n):
    return [m for m in range(2,n+1) if smallest_factor(m)==m]


def certify_constants():
    # H_n-log(n+1/2) decreases to Euler's constant by convexity of 1/x
    # on [n+1/2,n+3/2]. Round H_n up and log(n+1/2) down.
    n = 1000
    harmonic_hi = Fraction(sum(-(-SCALE//j) for j in range(1,n+1)),SCALE)
    gamma_hi = harmonic_hi-Fraction(log_floor(2*n+1)-log_floor(2)-1,SCALE)
    exp_lo = sum((-gamma_hi)**i/factorial(i) for i in range(14))
    assert 0<gamma_hi<1 and Fraction(20,3)*exp_lo>Fraction(374306,100000)
    assert 4*Fraction(log_floor(283)-log_floor(117)-1,SCALE)-Fraction(16,5)>Fraction(33309,100000)


@lru_cache(None)
def anatomy(n):
    fs = []
    rest = n
    while rest > 1:
        d = smallest_factor(rest)
        fs.append(d)
        rest //= d
    assert prod(fs) == n
    if len(fs) == 1:
        return True,False,None,(n,),1
    labels = tuple(sorted(set(fs)))
    wheel = labels[0] <= 5
    divisors = {1}
    for q in fs:
        divisors |= {d*q for d in divisors}
    d = max(d for d in divisors if d*d<=n)
    assert d>1
    return False,wheel,((d+n//d)//2 if n%2 else None),labels,d


def direct_centers(p,h,top):
    hits, offsets = set(), set()
    for m in range(isqrt(p)+1,top+1):
        bottom = max(0,m*m-(p+h))
        lo = isqrt(bottom) + (isqrt(bottom)**2 < bottom)
        hi = min(m-2,isqrt(m*m-p-1))
        for j in range(lo,hi+1):
            n = m*m-j*j
            assert p<n<=p+h and m-j>=2 and j not in offsets
            offsets.add(j)
            if n%2:
                hits.add(n)
    return hits


def minimum_patch(sites):
    """Minimum number of additional prime labels meeting every escaped composite."""
    by_prime = {}
    for i,n in enumerate(sites):
        for q in anatomy(n)[3]:
            by_prime[q] = by_prime.get(q,0) | (1<<i)
    ordered = sorted(by_prime,key=lambda q:(-by_prime[q].bit_count(),q))
    keep = {}
    for q in ordered:
        if not any(by_prime[q]&m == by_prime[q] for m in keep.values()):
            keep[q] = by_prime[q]
    columns = [[q for q,m in keep.items() if (m >> i)&1] for i in range(len(sites))]

    @lru_cache(None)
    def solve(mask):
        if mask==0:
            return ()
        options = min((cols for i,cols in enumerate(columns) if mask>>i&1),key=len)
        return min(((q,)+solve(mask & ~keep[q]) for q in options),key=len)
    result = solve((1<<len(sites))-1)
    assert all(any(n%q==0 for q in result) for n in sites)
    return result


def inspect(p, detailed=False):
    h = isqrt(4*p)+1
    s = isqrt(p)
    assert smallest_factor(p)==p
    width = range(p+1,p+h+1)
    primes = [n for n in width if anatomy(n)[0]]
    assert primes
    gap = primes[0]-p
    caps = (s+isqrt(s),2*s)
    escaped = []
    for m in caps:
        hits = {n for n in width if (best:=anatomy(n)[2]) is not None and best<=m}
        if detailed:
            assert hits == direct_centers(p,h,m)
        escaped.append([n for n in width if n not in hits and not anatomy(n)[1] and not anatomy(n)[0]])
    hard = [n for n in escaped[-1] if n<p+gap]
    if detailed:
        patch = minimum_patch(hard)
        # A prime >gap-1 cannot be reused on two sites of the gap interior.
        private = sum(min(anatomy(n)[3])>gap-1 for n in hard)
        assert private<=len(patch)
        needed = max((anatomy(n)[2] for n in range(p+1,p+gap)
                      if not anatomy(n)[1]),default=0)
        print(p,h,gap,len(primes),len(escaped[0]),len(escaped[1]),len(hard),
              len(patch),private,needed, '/s=',f'{needed}/{s}')
        if p==RECORDS[-1]:
            print('last gap optimal additional labels',patch)
    phase = (s+1)**2-p
    category = 'square in first eighth' if 8*phase<=h else 'last eighth' if 8*phase>=7*h else 'middle'
    return category,len(hard),len(escaped[-1])


def polynomial_gate(p,stats,independent=False):
    h = isqrt(4*p)+1
    gap = next(n-p for n in range(p+1,p+h+1) if anatomy(n)[0])
    z = root_floor(p,117,800)
    lower = 1+root_floor(p,19,40)
    assert (lower-1)**40 < p**19 < lower**40
    if independent:
        # Enumerate all even and odd divisor coordinates. A composite smaller
        # coordinate is allowed and can make multiple representations of a site.
        by_divisor = {d*r for d in range(lower,isqrt(p+h)+1)
                      for r in range(max(d,1+p//d),1+(p+h)//d)}
    for label,length in [('full',h),('gap interior',gap-1)]:
        rough = balanced = pairs = residual_comp = 0
        for n in range(p+1,p+length+1):
            prime,_,_,primes,d = anatomy(n)
            if independent:
                assert (n in by_divisor)==(d>=lower)
            if primes[0]<=z:
                continue
            rough += 1
            balanced += d>=lower
            residual_comp += not prime and d<lower
            # Count every labelled proper pair, as in the Selberg majorant.
            if d>=lower:
                pairs += sum(n%q==0 for q in range(lower,isqrt(n)+1))
        row = stats.setdefault(label,Counter())
        row['cases'] += 1
        row['residual composite present'] += residual_comp>0
        row['multiple balanced pairs at some site'] += pairs>balanced
        lg = log_floor(p)
        for name,number,target,lower_bound in [('rough lower',rough,374306,True),
                ('pair upper',pairs,320000,False),('escape lower',rough-balanced,54306,True)]:
            left, right = number*lg*100000, number*(lg+1)*100000
            cutoff = target*length*SCALE
            assert number < 1000*length  # normalized log enclosure width < 10^-15
            assert right<cutoff or left>cutoff
            row[name+' fails'] += (right<cutoff if lower_bound else left>cutoff)
        if independent:
            print('poly',p,label,'z cutoff / min d / rough / pair incidences / escaped sites / escaped composites',
                  z,lower,rough,pairs,rough-balanced,residual_comp)


if __name__ == '__main__':
    certify_constants()
    print('p H gap primes-in-full hard-composites(narrow,2s) hard-gap(2s) '
          'min-patch private lower bound least max-center for unpatched gap')
    for p in RECORDS:
        inspect(p,True)
    counts = {}
    for p in primes_to(20000):
        if p<1000:
            continue
        cat,inside,full = inspect(p)
        for name in ('all',cat):
            row = counts.setdefault(name,Counter())
            row['starts'] += 1
            row['full with hard composite'] += full>0
            row['interior with hard composite'] += inside>0
            row['max hard interior'] = max(row['max hard interior'],inside)
    print('all primes in [1000,20000], proper wheel through 5 and every center through 2s')
    for cls,row in counts.items():
        print(cls,dict(row))
    for label,starts in [('nine records',RECORDS),
                         ('dense all primes [1000,20000]',[p for p in primes_to(20000) if p>=1000])]:
        stats = {}
        for p in starts:
            polynomial_gate(p,stats,label=='nine records')
        print(label, {name:dict(row) for name,row in stats.items()})

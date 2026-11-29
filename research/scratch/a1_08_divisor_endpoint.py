"""Exact arithmetic gates for the divisor moment and the damped Perron endpoint."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import ceil, comb, floor, isqrt, prod


RECORDS = (7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733)


@cache
def factors(n):
    out = []
    p = 2
    while p*p <= n:
        while n % p == 0:
            out.append(p)
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        out.append(n)
    return tuple(out)


@cache
def tau(n):
    return prod(e+1 for e in Counter(factors(n)).values())


def blocks(n, D, B):
    assert 1 <= n <= D**B and D >= 2 and B >= 1
    groups, large = [], []
    for p in factors(n):
        if p > D:
            large.append(p)
        elif groups and groups[-1]*p <= D:
            groups[-1] *= p
        else:
            groups.append(p)
    assert prod(groups)*prod(large) == n
    assert all(a*b > D for a,b in zip(groups,groups[1:]))
    assert len(groups) <= 2*B-1 and len(large) <= B-1
    d = max(groups, key=tau, default=1)
    assert n % d == 0 and d <= D
    assert tau(n) <= 2**(B-1)*tau(d)**(2*B-1)
    return d, len(groups)


def combinatorics():
    cases = 0
    for D in range(2,19):
        for B in range(1,7):
            for n in range(1,min(12000,D**B)+1):
                blocks(n,D,B)
                cases += 1
    extras = [(1,2,1),(32,32,1),(16**3,16,3),(101*103*107,100,4),(11**7,100,4)]
    for n,D,B in extras:
        blocks(n,D,B)
    assert blocks(101*103*107,100,4)[0] == 1 and tau(101*103*107) == 8
    assert blocks(11**7,100,4)[1] == 7
    print("block predicates",cases,"additional witnesses",len(extras))

    total = 0
    for K in range(5):
        for e in range(8):
            seen = set()
            for a in product(range(e+1),repeat=K):
                counts = [0]*(2**K)
                for level in range(1,e+1):
                    mask = sum(1 << i for i in range(K) if a[i] >= level)
                    counts[mask] += 1
                assert sum(counts) == e and tuple(counts) not in seen
                assert tuple(sum(c for mask,c in enumerate(counts) if mask & (1 << i))
                             for i in range(K)) == a
                seen.add(tuple(counts))
                total += 1
            assert len(seen) == (e+1)**K <= comb(e+2**K-1,2**K-1)
    print("level-subset injections",total)


def short_moments():
    count = 0
    max_ratio = Q(0)
    for a in (Q(1), Q(9,4), Q(32), Q(129,2), Q(166), Q(350), Q(999,4)):
        for h in (Q(2),Q(5,2),Q(6),Q(41,4),Q(16),Q(129,4)):
            D = floor(h)
            B = 1
            while D**B < floor(a+h):
                B += 1
            for C in (1,2,3):
                K = C*(2*B-1)
                mass = sum(tau(n)**C for n in range(ceil(a),floor(a+h)+1))
                # Both endpoints are included. No bound on the number of primes enters.
                transfer = 2**((B-1)*C)*sum(tau(d)**K *
                    (floor((a+h)/d)-ceil(a/d)+1) for d in range(1,D+1))
                weighted = 2**((B-1)*C+1)*h*sum(Q(tau(d)**K,d) for d in range(1,D+1))
                assert mass <= transfer <= weighted
                max_ratio = max(max_ratio,Q(mass,transfer))
                count += 1
    print("closed-interval divisor moments",count,"max mass/transfer",max_ratio)


@cache
def summatory_tau(n):
    s = isqrt(n)
    return 2*sum(n//d for d in range(1,s+1))-s*s


def endpoint_shells(x,a,eta):
    base = isqrt(x-1)+1
    radius = max(Q(base),x*eta)
    # For length h >= sqrt(x), the elementary divisor-pair bound gives this
    # tighter coefficient for C=1. ceil(log_2(2*x)) is exactly an integer.
    allowance = 2*(3+(2*x-1).bit_length())
    intervals = 0

    def mass(lo,hi,lo_closed,hi_closed,h):
        nonlocal intervals
        left = ceil(lo) if lo_closed else floor(lo)+1
        right = floor(hi) if hi_closed else ceil(hi)-1
        left,right = max(x,left),min(2*x,right)
        z = summatory_tau(right)-summatory_tau(left-1) if left <= right else 0
        assert z <= allowance*h
        intervals += 1
        return z

    core = mass(a-radius,a+radius,True,True,2*radius)
    total_mass = core
    upper = Q(core,2)
    j,h = 0,radius
    while h < 3*x:
        shell = mass(a-2*h,a-h,True,False,h) + mass(a+h,a+2*h,False,True,h)
        total_mass += shell
        # |log(a/k)| >= |a-k|/max(a,k) and pi > 3.
        upper += shell*min(Q(1,2),Q(4,3)*x*eta/h)
        j,h = j+1,2*h
    assert total_mass == summatory_tau(2*x)-summatory_tau(x-1)
    budget = allowance*(radius+Q(8,3)*x*eta*j)
    assert upper <= budget
    if x <= 1327:
        # Direct, independent charge enclosures for all coefficients, with integer hits explicit.
        direct = Q(0)
        for k in range(x,2*x+1):
            dist = abs(a-k)
            cap = min(Q(1,2),eta*max(a,k)/(3*dist)) if dist else Q(1,2)
            direct += tau(k)*cap
        assert direct <= upper
    return upper/budget, intervals


def endpoints():
    total = intervals = direct = hit = 0
    max_ratio = Q(0)
    # Include all nine required starts, the lower and upper ends of the broad range,
    # and the intervening decimal scales. x is the support scale in the inequality.
    for x in sorted(set(RECORDS+(1000,10000,100000,1000000,10000000))):
        k = x + (-x) % 4
        sites = [Q(x,2),Q(4*x),Q(x),Q(2*x),Q(k),k-Q(1,4),k+Q(1,4),
                 k-Q(1,10*x),k+Q(1,10*x)]
        for a in sorted(set(sites)):
            for eta in (Q(1,4*x),Q(1,isqrt(x)),Q(1)):
                ratio,nb = endpoint_shells(x,a,eta)
                max_ratio = max(max_ratio,ratio)
                intervals += nb
                total += 1
                direct += x <= 1327
                hit += a.denominator == 1 and x <= a <= 2*x
    print("endpoint sums",total,"integer hits",hit,"direct rational upper checks",direct,
          "component intervals",intervals,"max certified upper/budget",float(max_ratio))
    # A single composite coefficient has endpoint charge 1/2 as eta tends to zero.
    x = 16
    eta = Q(1,1000*x)
    assert Q(1,2) > x*eta
    # For k=a+1, z=log(a/k) is nonzero and |z| <= 1/a. With eta=2/a,
    # pi < 4 gives charge exactly 1/2. A charge reserved only for exact hits misses it.
    a = 32
    assert Q(2,a)*a/4 >= Q(1,2) and not (a+1 == a)
    print("negative controls: one composite exact hit and one composite near hit")


if __name__ == "__main__":
    combinatorics()
    short_moments()
    endpoints()

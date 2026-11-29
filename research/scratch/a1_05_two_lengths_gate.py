"""Bounded gate for Heath-Brown Theorem 4(iii)'s two choices of length.

Run python3 -B research/scratch/a1_05_two_lengths_gate.py (stdlib).
Parameter tests use equivalent integer/rational inequalities, including all
nine record primes as scale labels. Only the printed small supports are
integrated. Neither experiment is a test of a prime window.
"""

from collections import Counter
from fractions import Fraction as F
from math import isqrt

from a1_03_tent_gate import PI, RECORDS
from a1_04_length_bootstrap_gate import UNIT, energy, product_coefficients, tau


def root_floor(n, exponent):
    """Exact floor of the exponent-th root of a nonnegative rational."""
    n = F(n)
    target = n.numerator // n.denominator
    if exponent == 2:
        return isqrt(target)
    if exponent == 4:
        return isqrt(isqrt(target))
    lo, hi = 0, 1 << ((target.bit_length()+exponent-1)//exponent)
    while lo+1 < hi:
        mid = (lo+hi)//2
        if mid**exponent <= target:
            lo = mid
        else:
            hi = mid
    return hi if hi**exponent <= target else lo


def ceil_root(q,d):
    a = root_floor(q,d)
    return a + (a**d < q)


def lower_root(q,d):
    scale = 10**24
    return F(root_floor(q*scale**d,d),scale)


def parameters(t,r,n,stats):
    assert t >= 1 and 1 <= r <= t and n >= 1
    cube = ceil_root(t,3)
    fourth = ceil_root(r*t,4)
    u = max(cube,fourth)
    assert (cube-1)**3 < t <= cube**3 and (fourth-1)**4 < r*t <= fourth**4
    assert t <= u**3 and r*t <= u**4
    assert (u-1)**3 < t or (u-1)**4 < r*t  # minimal joint integer
    assert u**3 <= 8*t or u**4 <= 16*r*t
    U = n*r*t
    V4 = n**4*r**7*t**3
    assert (r**3 <= t) == (V4 <= U**4)
    # Fourth powers remove every radical from the two small-term comparisons.
    assert (n*r*r*t)**4 <= u**4 * V4
    assert n**4*u**4*r**6*t**2 <= 16*max(U**4,V4)
    assert 2*(416*u**4*r*r+13*u*t*r*r) <= 858*u**4*r*r
    # Large-length variant, including nonsquares and the loss floor(sqrt n)>=sqrt(n)/2.
    v = isqrt(n)
    assert v*v <= n < (v+1)**2 and n <= 4*v*v
    if t*t <= n**3:
        assert n*t <= 2*v*n*n
        assert 2*(416*n*n*r*r*v+13*n*t*r*r) <= 884*n*n*r*r*v
        stats['floor large'] += 1
    stats['cases'] += 1
    stats['R³<T' if r**3 < t else 'R³=T' if r**3 == t else 'R³>T'] += 1
    stats['exact cube'] += int(cube**3 == t)
    stats['exact fourth'] += int(fourth**4 == r*t)
    stats['cube alone fails u⁴≥RT'] += int(cube**4 < r*t)
    stats['fourth alone fails u³≥T'] += int(fourth**3 < t)


def parameter_gate():
    dense = Counter()
    for t in range(1,65):
        cut = root_floor(t*t,3)
        for r in range(1,t+1):
            for n in sorted({1,max(1,cut-1),cut,cut+1,t}):
                parameters(t,r,n,dense)
    record = Counter()
    for p in RECORDS:
        # p^3 with R=p makes both roots exactly p. Test the fractional
        # thresholds immediately to either side as well as small and dense R.
        for t in (p,F(2*p**3-1,2),p**3,F(2*p**3+1,2),p**4):
            for r in sorted({1,p,t.__floor__()}):
                for n in (p*p-1,p*p,p*p+1):
                    parameters(t,r,n,record)
    for name, result in [('T=1..64',dense),('nine scale labels',record)]:
        print(name, dict(result), 'failures of full cutoff=0')
    # Two exact infinite families supply concrete witnesses for the one-term alternatives.
    for L in (2,3,5):
        t = L**12
        assert ceil_root(t,3)**4 == L**16 < t*t
        assert ceil_root(t,4)**3 == L**9 < t
    print('single-cutoff controls at L=2: T=4096, R=T gives 16^4<RT; '
          'R=1 gives 8^3<T. Each inequality also holds for every L>=2 with T=L^12.')


def absorption_gate():
    sizes = tuple(F(k,4) for k in range(21))
    cases = equalities = skipped = 0
    for s in sizes:  # s = sqrt(y)
        for b in sizes:
            for a in sorted(set(sizes) | {s*s-b*s}):
                if a < 0 or s*s > a+b*s:
                    skipped += 1
                    continue
                assert 2*b*s <= s*s+b*b
                assert s*s <= 2*a+b*b and a+b*s <= 2*a+b*b
                cases += 1
                equalities += int(s*s == a+b*s)
    print('Young absorption, admissible / hypothesis equalities / skipped',cases,equalities,skipped)


def integral_gate():
    # Each entry lists actual multipliers, integration time, and requested n.
    # n and the exact calibration length u^2 are both <=9 in these tests.
    cases = [((),1,(1,2)), ((1,),1,(1,2,3)), ((1,2),2,(1,2)),
             ((2,3),8,(2,3,4)), ((1,2,4),8,(2,4)),
             ((2,5),16,(2,5)), ((7,14),19,(3,4,5)), ((1,3,7),27,(2,9))]
    c2_lo = 13**2 * 273 * PI[0]**6
    c_lo = lower_root(c2_lo,2)
    s858 = lower_root(858,2)
    phases = (UNIT,(0,1),(F(3,5),F(-4,5)),(-1,0))
    stats = Counter()
    widest = F(0)
    for M,t,lengths in cases:
        assert sorted(set(M)) == list(M) and all(1 <= m <= t for m in M)
        r = len(M)
        u = max(ceil_root(t,3),ceil_root(r*t,4))
        D = max(tau(k) for k in range(1,u*u+1))
        def integrated(n,weighted):
            a = {m:(phases[i%4] if weighted else UNIT) for i,m in enumerate(M)}
            b = {k:(phases[k%4] if weighted else UNIT) for k in range(1,n+1)}
            assert all(x*x+y*y<=1 for x,y in (*a.values(),*b.values()))
            normalized = energy(product_coefficients(a,b),t)
            return normalized[0]*t,normalized[1]*t  # I, not I/T
        seed = integrated(u*u,False)
        widest = max(widest,(seed[1]-seed[0])/t)
        seed_bound = 858*u**4*r*r + c2_lo*u*u*t*r*D**2
        assert seed[1] <= seed_bound
        # At the exact square the recurrence compares the seed with itself.
        aa = 416*u**4*r*r + 13*u*t*r*r
        b2 = c2_lo*u*u*D**2*t*r
        assert seed[1] <= aa + lower_root(b2*seed[0],2)
        assert seed[1] <= 2*aa+b2 <= seed_bound
        stats['seed'] += 1
        for n in lengths:
            U = n*r*t
            V = lower_root(n**4*r**7*t**3,4)
            envelope = 416*n*n*r*r + 13*V + 2*c_lo*s858*D*max(U,V) + c2_lo*D*D*U
            before_simplification = (416*n*n*r*r + 13*F(n,u)*t*r*r +
                c_lo*F(n,u)*D*lower_root(t*r*seed[0],2))
            for weighted in (False,True):
                val = integrated(n,weighted)
                widest = max(widest,(val[1]-val[0])/t)
                assert val[1] <= before_simplification and val[1] <= envelope
                stats['weighted' if weighted else 'positive'] += 1
                stats['R³<=T' if r**3<=t else 'R³>T'] += 1
                stats['n small' if n**3 < t*t else 'n large'] += 1
    assert widest < F(1,10**18)
    print('actual tests',dict(stats),'failures=0; max width for I/T',float(widest))
    print('supports / T / n:',cases)


if __name__ == '__main__':
    parameter_gate()
    absorption_gate()
    integral_gate()

"""B1_36. Exact two-row coefficients and enclosures for signed common prime labels."""
from collections import Counter
from fractions import Fraction
from math import ceil, floor, isqrt

from b1_31_visible_cofactor_rows import LARGE, RECORDS, S, lg, power, primes, segment

CASES = (('A',(1,3),(1,4)), ('B',(1,12),(41,100)))


def log_mass(labels):
    values = tuple(labels)
    low = sum(lg(r) for r in values)
    return Fraction(low,S), Fraction(low+len(values),S)


def ratio(a,b):
    return a[0]/b[1], a[1]/b[0]


def display(bounds):
    return f'[{floor(10**6*bounds[0])},{ceil(10**6*bounds[1])}]/10^6'


def check(p, h, factors, tag, gamma, kappa):
    y = p+h
    z,K = power(p,*gamma),power(p,*kappa)
    M = p//z
    assert h*z<=p
    # A second traversal by floor quotients below will independently check these
    # counts, including the alternating coefficient of every singleton.
    count, evens = Counter(), Counter()
    terminal = []
    first_change = second_change = terminal_loss = 0
    for n,ff in enumerate(factors,p+1):
        if len(ff)==1:
            terminal.append(n)
        for r in set(ff):
            j=n//r
            if j<=M:
                count[r]+=1
                evens[r] += j%2==0
                # An arbitrary reproducible signed test includes r with both
                # signs and tests the row-error sign even when the rows move.
                change = r%17-8
                first_change += change
                second_change += change*(j%2==0)
                if j==1:
                    terminal_loss -= change
    assert terminal and all(r>h for r in terminal)
    alternate_sum = 0
    shared = []
    useful = []
    three = []
    signs = Counter()
    for r,m in count.items():
        lo = p//r+1
        hi = min(M,y//r)
        assert hi==y//r and m==hi-lo+1
        e = hi//2-(lo-1)//2
        d = m-2*e
        assert e==evens[r] and d==m-2*evens[r]
        assert d==((1 if lo%2 else -1) if m%2 else 0)
        if lo==1:
            assert m==1 and d==1
            continue
        alternate_sum += d*(r%17-8)
        if m<2:
            continue
        shared.append(r)
        if 2*r>h:
            assert m==2 and d==0
        if not d:
            continue
        assert 2*r<=h
        if 3*r>h:
            assert m==3
            three.append(r)
        useful.append(r)
        signs[d]+=1
    assert terminal_loss == alternate_sum-first_change+2*second_change
    if p==113:
        # Delete log 17 from terminal label 127 and add log 17 to label 17.
        # Its single exact hit is 119=7*17. This needs its prime cofactor row
        # to be free, and shows why singleton labels cannot be silently omitted.
        assert 127 in terminal and count[17]==1 and p//17+1==y//17==7
        assert 7<=M and all(7%k for k in range(2,K+1))
    # Independently enumerate every prime capable of hitting twice. The
    # alternating objective's extrema are attained by signs d (for its one
    # linear functional); all row constraints together can only lower the cap.
    direct = []
    for r in primes(h):
        lo, hi = p//r+1, min(M,y//r)
        if hi>lo:
            direct.append(r)
    assert sorted(shared)==direct
    theta = log_mass(terminal)
    cap = log_mass(useful)
    half_theta = log_mass(primes(h//2))
    assert cap[1] < half_theta[0] or set(useful)==set(primes(h//2))
    relative = (cap[0]/h, cap[1]/h)
    share = ratio(cap,theta)
    assert relative[1]-relative[0]<Fraction(1,10**15)
    assert share[1]-share[0]<Fraction(1,10**15)
    assert relative[1]<Fraction(1,2) or relative[0]>Fraction(1,2)
    assert share[1]<1 or share[0]>1
    print(tag,p,'H K z M',h,K,z,M,'shared +/-/zero',len(shared),signs[1],signs[-1],
          len(shared)-len(useful),'three over H/3',len(three),'cap/H',display(relative),
          'cap/terminal',display(share),'theta(H/2)/H',display((half_theta[0]/h,half_theta[1]/h)),
          'row 2 included',K>=2,flush=True)
    return K>=2,relative[0]>Fraction(1,2),share[0]>1


if __name__=='__main__':
    totals=Counter()
    for p in (*RECORDS,LARGE):
        assert all(p%r for r in primes(isqrt(p)))
        h=1+isqrt(4*p)
        fs=segment(p,h)
        for tag,gamma,kappa in CASES:
            applicable,over_half,over_terminal=check(p,h,fs,tag,gamma,kappa)
            totals['configurations']+=1
            totals['row 2 available']+=applicable
            totals['cap/H above .5']+=over_half
            totals['cap above terminal']+=over_terminal
    assert totals=={'configurations':20,'row 2 available':19,
                    'cap/H above .5':0,'cap above terminal':0}
    print(dict(totals))

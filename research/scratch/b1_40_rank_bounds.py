"""Exact constants, extremizers, and boundary checks for the mixed-pair argument."""
from fractions import Fraction as F
from itertools import combinations

from b1_40_full_range import SIDE


def check_band_enclosures():
    checks = 0
    for h in range(1,81):
        for center in range(1,h+1):
            start = (4*center+h) % (4*h)
            k = SIDE*start//(4*h)
            for m in range(1,h+1):
                inside = h < 4*abs(m-center) < 3*h
                raw = (m%h)*SIDE
                x = raw if raw>=k*h else raw+SIDE*h
                lower = (k+1)*h < x < (k+SIDE//2)*h
                upper = k*h <= x <= (k+1+SIDE//2)*h
                assert not lower or inside
                assert not inside or upper
                checks += 1
    return checks


def main():
    c, delta, cap = F(48621,100000), F(1,512), F(128)
    gap = c-cap*delta
    bound = gap**2/4
    assert bound == F(13948791025,10**12)
    upper = F(3437889,10**6)
    ratio = (bound-F(43,100000))*2/(gap+3*upper)
    assert ratio > F(25628,10**7)
    assert F(52633,100000)>c
    assert (F(52633,100000)-cap*delta)**2/4 > F(19,1000)
    # Product of two homogeneous one-point measures with label density 128.
    width=c/cap
    assert F(495,1000)+width < F(499999,10**6)
    assert cap**2*(width-delta)**2/4 == bound
    # An eight-cell model with sufficient total weighted marks/primes in every cell.
    marks = list(map(F, ['.487']*5 + ['3.43','0','3.43']))
    primes = [F(0)]*8
    primes[6]=F(1091,600)
    W, P = sum(marks)/8, sum(primes)/8
    assert W-3*P == F('.48')
    assert all(c<=w+p<=upper for w,p in zip(marks,primes))
    span=F('.07')
    assert max(marks)/span<cap
    sep=(1-delta/span)**2
    A=M=F(0)
    for i,j in combinations(range(8),2):
        distance=min(j-i,8-j+i)
        area=F(1,64)*(0 if distance<=1 else F(1,2) if distance==2 else 1)
        A+=area*marks[i]*marks[j]*sep
        M+=area*(marks[i]*primes[j]+marks[j]*primes[i])
    assert A-3*M>F('.1077')
    print('empty lower',bound,'implied prime density',ratio,'eight-cell score',A-3*M)
    print('integer semicircle enclosure checks',check_band_enclosures())


if __name__=='__main__':
    main()

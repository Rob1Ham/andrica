"""Finite gate for the scalar paired kernel in Järviniemi's Proposition 2.1.

Run python3 -B research/scratch/a1_06_paired_kernel_gate.py (stdlib).
For each 0<=a<=b, b>0, compare both sides squared for K_a(t)-(a/b)K_b(t).
Record-prime labels enter only as numerical scale parameters.
"""

from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import lru_cache
from math import factorial, isqrt

from a1_03_tent_gate import RECORDS, ZERO, add, scale, positive_sincos


SCALE = 10**48


def enclose(lo,hi):
    return F((lo*SCALE).__floor__(),SCALE), F((hi*SCALE).__ceil__(),SCALE)


@lru_cache(None)
def real_log1p(d):
    if not d:
        return ZERO
    q = 1+d
    with localcontext() as ctx:
        ctx.prec = 72
        r = Decimal(q.numerator)/Decimal(q.denominator)
        # Enclose the rational input before taking the correctly rounded log.
        return enclose(F(r.next_minus().ln().next_minus()), F(r.next_plus().ln().next_plus()))


@lru_cache(None)
def kernel(d,t):
    L = real_log1p(d)
    if not d or not t:
        return L,ZERO
    if t < 0:
        re,im = kernel(d,-t)
        return re,scale(im,-1)
    lo,hi = scale(L,t)
    if hi > 1:
        s,c = positive_sincos((lo,hi))
        return scale(s,1/t),scale((1-c[1],1-c[0]),1/t)
    # K=L*int_0^1 exp(i*t*L*v)dv, avoiding subtraction of nearly equal cosines.
    # Each coordinate of the integral is 1/2-Lipschitz in x=t*L and is <=1
    # in absolute value. The integrated Taylor remainder at degree 30 is
    # at most |x|^31/32!, from the exponential integral remainder on the real axis.
    x = (lo+hi)/2
    center = (L[0]+L[1])/2
    re,im = F(0),F(0)
    term = F(1)
    for j in range(31):
        if j%2:
            im += term if j%4==1 else -term
        else:
            re += term if j%4==0 else -term
        term *= x/(j+2)
    error = (L[1]-L[0])/2 + L[1]*((hi-lo)/4 + x**31/factorial(32))
    return (enclose(center*re-error,center*re+error),
            enclose(center*im-error,center*im+error))


def square(interval):
    a,b = interval
    return (0 if a<=0<=b else min(a*a,b*b)),max(a*a,b*b)


def groups():
    general = [(b*f,b,t) for b in map(F, ('1/128','1/8','1/2','1','3/2','4'))
               for f in (F(0),F(1,8),F(1,2),1-F(1,2**28),F(1))
               for t in (F(0),F(1,2**20),-F(1,2**20),F(1,3),-F(1,3),
                         F(1),F(-1),F(7),F(-7),F(48),F(-48))]
    records = []
    for p in RECORDS:
        b = F(1,p)
        records.extend((b*f,b,t) for f in (F(0),F(1,2),1-b,F(1))
                       for t in (F(0),b,-b,F(1),F(-1),F(isqrt(p)),-F(isqrt(p)),F(p),-F(p)))
    return [('general',general),('nine scale labels',records)]


def gate(label, inputs):
    stats = Counter()
    widest = F(0)
    largest_ratio_sq = F(0)
    argmax = None
    for a,b,t in inputs:
        assert 0<=a<=b and b>0
        A, B = kernel(a,t),kernel(b,t)
        rhs_sq = (a*(b-a)/2)**2 * (1+t*t)
        if a==b:
            assert A==B and a/b==1
            residual = ZERO,ZERO  # Identical kernels, exact cancellation.
        else:
            residual = tuple(add(z,scale(w,-a/b)) for z,w in zip(A,B))
        lo,hi = add(square(residual[0]),square(residual[1]))
        assert lo >= 0 and hi <= rhs_sq, (a,b,t,lo,hi,rhs_sq)
        widest = max(widest,*(r[1]-r[0] for r in residual))
        if rhs_sq and hi/rhs_sq > largest_ratio_sq:
            largest_ratio_sq, argmax = hi/rhs_sq,(a,b,t)
        stats['cases'] += 1
        stats['zero RHS exact'] += int(rhs_sq==0 and hi==0)
        stats['a=0'] += int(a==0)
        stats['a=b'] += int(a==b)
        stats['t=0'] += int(t==0)
        stats['negative t'] += int(t<0)
        stats['positive close widths b/2<a<b'] += int(b/2<a<b)
    assert widest < F(1,10**27)
    print(label,dict(stats),'failures 0; max residual coordinate width',float(widest),
          'max squared ratio upper (rounded up to 1e-12)',
          (largest_ratio_sq*10**12).__ceil__(),'/10^12 at',argmax)


if __name__ == '__main__':
    for name,inputs in groups():
        gate(name,inputs)
    # Remove a/b at t=0,b=1. The discrepancy tends to log(2), the debit to 0.
    for a in (F(0),F(1,10),F(1,100),F(1,10000)):
        assert real_log1p(F(1))[0]-real_log1p(a)[1] > a*(1-a)/2
    print('unscaled t=0, b=1 control: all four inputs violate the proposed bound')

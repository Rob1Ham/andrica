"""Enclose the exponentially damped finite Perron integral for a half-open interval.

Run with python3 -B research/scratch/a1_07_damped_perron_gate.py. Only the
Python standard library is used. Work in A=T log(a/k), B=T log(b/k), L=eta T.
"""

from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement
from math import ceil, factorial

from a1_03_tent_gate import PI, RECORDS, ZERO, add, log_int, scale


GRID = 10**14
UNITS = 10**70
ORDER = 220


@lru_cache(None)
def damped_sine_primitive(L, z):
    """Enclose the imaginary part of int_0^1 (exp((-L+iz)s)-1)/s ds."""
    if not z:
        return ZERO
    x, y = -L*GRID, z*GRID
    assert x.denominator == y.denominator == 1
    x, y = int(x), int(y)
    radius = ceil(L+abs(z))
    re, im, term_error = UNITS, 0, 0
    total, sum_error = 0, 0
    for n in range(1, ORDER+1):
        re, im = ((x*re-y*im)//(n*GRID), (x*im+y*re)//(n*GRID))
        # Euclidean error from rounding a Gaussian pair is <2 fixed-point units.
        term_error = (radius*term_error+n-1)//n + 2
        total += im//n
        sum_error += (term_error+n-1)//n + 1
    # Integral Taylor remainder uses |exp(s*(-L+iz))| <= 1 on [0,1].
    tail = F(radius**(ORDER+1), (ORDER+1)*factorial(ORDER+1))
    return F(total-sum_error, UNITS)-tail, F(total+sum_error, UNITS)+tail


@lru_cache(None)
def primitive_interval(L, interval):
    lo, hi = interval
    z = F(round((lo+hi)*GRID/2),GRID)
    radius = max(z-lo,hi-z)
    # Derivative in z is int_0^1 exp(-Ls)cos(zs) ds, with absolute value <= 1.
    a,b = damped_sine_primitive(L,z)
    return a-radius,b+radius


def endpoint(L, interval, charge_hits):
    lo,hi = interval
    if interval == ZERO:
        return scale(PI,F(1,2)) if charge_hits else ZERO
    assert not lo <= 0 <= hi
    return (min(PI[0]/2,L/max(abs(lo),abs(hi))),
            min(PI[1]/2,L/min(abs(lo),abs(hi))))


@lru_cache(None)
def damping(L):
    with localcontext() as ctx:
        ctx.prec = 65
        value = (-Decimal(L.numerator)/Decimal(L.denominator)).exp()
        return F(value.next_minus()),F(value.next_plus())


def check(L,A,B,charge_hits=True):
    if A == B:
        return True,F(0)
    assert A[1] < B[0]
    truth = PI if A[1] < 0 <= B[0] else ZERO
    residual = add(truth,add(primitive_interval(L,A),scale(primitive_interval(L,B),-1)))
    charges = add(endpoint(L,A,charge_hits),endpoint(L,B,charge_hits))
    low, high = damping(L)
    budget = add(charges, ((B[0]-A[1])*low/L, (B[1]-A[0])*high/L))
    abs_lo = 0 if residual[0]<=0<=residual[1] else min(map(abs,residual))
    abs_hi = max(map(abs,residual))
    if abs_hi <= budget[0]:
        return True, residual[1]-residual[0]
    assert budget[1] < abs_lo, (L,A,B,residual,budget)
    return False, residual[1]-residual[0]


def analyze(name, groups):
    count = Counter()
    worst_width = F(0)
    for L,A,B in groups:
        passed,width = check(L,A,B)
        assert passed,(name,L,A,B)
        worst_width = max(worst_width,width)
        count['tested'] += 1
        count['equal endpoints'] += A==B
        count['left hit only'] += A==ZERO and B!=ZERO
        count['right hit only'] += B==ZERO and A!=ZERO
        count['interior'] += A[1]<0<B[0]
    assert worst_width < F(1,10**13)
    print(name,dict(count),'failures 0; maximum width in pi times residual < 1e-13')


def record_inputs():
    for p in RECORDS:
        # T=k=p, with actual integer endpoints within two units of the prime.
        points = [scale(add(log_int(p+d),scale(log_int(p),-1)),p) if d else ZERO
                  for d in (-2,-1,0,1,2)]
        for L in map(F, (1,2,4)):
            for A,B in combinations_with_replacement(points,2):
                yield L,A,B


if __name__ == '__main__':
    points = [(F(v),F(v)) for v in (-32,-8,-2,-1,0,1,2,8,32)]
    analyze('signed grid',((L,A,B) for L in map(F, ('1/2','1','2','4'))
                           for A,B in combinations_with_replacement(points,2)))
    analyze('nine actual prime centers',record_inputs())
    for A,B in ((ZERO,points[-1]),(points[0],ZERO)):
        assert not check(F(4),A,B,charge_hits=False)[0]
    print('both controls omitting the charge at an exact endpoint fail')

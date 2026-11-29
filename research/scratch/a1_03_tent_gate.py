"""Exact-enclosure test of the two finite Dirichlet-polynomial comparisons.

Run python3 -B research/scratch/a1_03_tent_gate.py (standard library).
Test I/T <= 13 J_abs for complex c, J_abs <= pi^2 I/T for nonnegative c.
Use the ordered-pair near mass and integrate every exponential term exactly
before bounding its sine/cosine. Check the compact tents of radii 2T, T/2
at all pair frequencies, including zero, in two different closed forms.
"""

from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import factorial, isqrt

from a1_02_sparse_pair_gate import RECORDS, exp_band, pi_bounds


SCALE = 10**34
PI = pi_bounds()
ZERO = F(0),F(0)
ONE = F(1),F(1)
BOUNDARY = '2*pi/log(2)'
stats = Counter()
widest_kernel = F(0)
widest_integral = F(0)


def out(lo, hi):
    return F((lo*SCALE).__floor__(), SCALE), F((hi*SCALE).__ceil__(), SCALE)


def scale(interval, c):
    a,b = interval
    return (a*c,b*c) if c >= 0 else (b*c,a*c)


def add(left, right):
    return left[0]+right[0],left[1]+right[1]


def div_pos(top, bottom):
    a,b = top
    c,d = bottom
    assert c > 0
    return out(min(a/c,a/d),max(b/c,b/d))


def sq(interval):
    a,b = interval
    return out(0 if a<=0<=b else min(a*a,b*b), max(a*a,b*b))


def norm(c):
    n = c[0]**2 + c[1]**2
    ans = isqrt(n)
    assert ans*ans == n
    return ans


@lru_cache(None)
def log_int(n):
    if n == 1:
        return ZERO
    with localcontext() as ctx:
        ctx.prec = 55
        y = Decimal(n).ln()  # correctly rounded by Decimal.
        return out(F(y.next_minus()), F(y.next_plus()))


def positive_sincos(interval):
    lo,hi = interval
    turns = round((lo+hi)/(2*(PI[0]+PI[1])))
    assert turns >= 0 and 0 <= lo <= hi
    a,b = lo-2*turns*PI[1], hi-2*turns*PI[0]
    x = F(round((a+b)*SCALE/2), SCALE)
    assert abs(x) < 4
    radius = max(abs(x-a),abs(x-b))
    s = u = x
    c = v = F(1)
    for j in range(1,31):
        u *= -x*x / (2*j*(2*j+1))
        v *= -x*x / ((2*j-1)*2*j)
        s += u
        c += v
    # Derivatives of sin and cos have absolute value <=1, giving both the
    # Taylor remainder and the argument enclosure after range reduction.
    re_s = radius + abs(x)**62/factorial(62)
    re_c = radius + abs(x)**61/factorial(61)
    return out(s-re_s,s+re_s),out(c-re_c,c+re_c)


def sin_kernel(x):
    if x == ZERO:
        return ONE,ZERO
    sin,cos = positive_sincos(x)
    return div_pos(sin,x), div_pos((1-cos[1],1-cos[0]),x)


def tent(x):
    global widest_kernel
    # Direct integration of 2*int_0^1(1-t)cos(xt)dt gives 2(1-cos x)/x².
    # Compare independently with the square of the sinc at half the argument.
    if x == ZERO:
        stats['zero kernel'] += 1
        assert F(2)*(1-F(1,2)) == 1
        return ONE
    stats['nonzero kernel'] += 1
    _, cos = positive_sincos(x)
    direct = div_pos((2*(1-cos[1]),2*(1-cos[0])),(x[0]**2,x[1]**2))
    squared = sq(sin_kernel(scale(x,F(1,2)))[0])
    lo,hi = max(direct[0],squared[0]),min(direct[1],squared[1])
    assert lo <= hi
    width = max(direct[1],squared[1])-min(direct[0],squared[0])
    widest_kernel = max(widest_kernel,width)
    assert width < F(1,10**11), (x,width)
    return lo,hi


@lru_cache(None)
def kernels(t,k,l):
    assert k >= l
    if k == l:
        x = ZERO
        near = True
    else:
        u = add(log_int(k),scale(log_int(l),-1))
        assert u[0] > 0
        if t == BOUNDARY:
            tlo,thi = div_pos(scale(PI,2),log_int(2))
            x = out(tlo*u[0],thi*u[1])
            near = k <= 2*l
        else:
            x = scale(u,t)
            lo,hi = exp_band(t)
            assert (k <= l*lo) == (k <= l*hi)
            near = k <= l*lo
        if t != BOUNDARY or k != 2*l:
            assert x[1] <= 2*PI[0] if near else x[0] > 2*PI[1]
        else:
            stats['exact boundary pairs'] += 1
    co,si = sin_kernel(x)
    return near,co,si,tent(scale(x,2)),tent(scale(x,F(1,2)))


def observe(label, indices, coeff, t):
    global widest_integral
    assert sorted(set(indices)) == list(indices)
    j_abs, integrated, wide, narrow = 0,ZERO,ZERO,ZERO
    for i,k in enumerate(indices):
        a,b = coeff[i]
        for l,(c,d) in zip(indices[:i+1],coeff[:i+1]):
            near,co,si,long_tent,short_tent = kernels(t,k,l)
            mult = 1 if k == l else 2
            real = mult*(a*c+b*d)
            imag = mult*(b*c-a*d)
            j_abs += mult*near*norm((a,b))*norm((c,d))
            # Re[(a+ib)(c-id) exp(-itu)] integrated over 0<=t/T<=1.
            integrated = add(integrated,add(scale(co,real),scale(si,imag)))
            wide = add(wide,scale(long_tent,real))
            narrow = add(narrow,scale(short_tent,real))
    lo,hi = integrated
    widest_integral = max(widest_integral,hi-lo)
    assert hi-lo < F(1,10**15)
    assert hi <= 13*j_abs and hi <= 4*wide[0]
    stats['forward'] += 1
    nonnegative = all(b==0 and a>=0 for a,b in coeff)
    if nonnegative:
        assert j_abs <= PI[0]**2*lo
        assert 4*j_abs <= PI[0]**2*narrow[0] and narrow[1] <= 4*lo
        stats['reverse nonnegative'] += 1
    else:
        if PI[1]**2*hi < j_abs:
            stats['reverse signed/complex failures'] += 1
        else:
            assert j_abs <= PI[0]**2*lo
        stats['reverse signed/complex probes'] += 1
    if label == 'counterexample':
        assert PI[1]**2*hi < j_abs == 4 and lo > 0
        print('opposite pair', indices, 'J', j_abs, 'I/T approximately', float((lo+hi)/2))
    return integrated, j_abs


def main():
    for t in (1,7,32,128):
        support = (1,2,3,4)
        real = ((-1,0),(0,0),(1,0))
        phases = ((1,0),(-1,0),(0,1),(0,-1))
        for alphabet in (real, phases):
            for coeff in product(alphabet,repeat=4):
                observe('dense',support,coeff,t)
    def families(indices, times):
        arrays = (((1,0),(2,0),(3,0)), ((3,4),(0,-1),(-2,0)), ((1,0),(-1,0)))
        for t in times:
            for arr in arrays:
                observe('mixed',indices,tuple(arr[i % len(arr)] for i in range(len(indices))),t)
    families(RECORDS,(1,20,203,2010734))
    families((1,2,4,8,16,32),(BOUNDARY,))
    base = 10**8
    lo,hi = exp_band(32)
    pivot = (base*lo).__floor__()
    assert pivot < base*lo <= base*hi < pivot+1
    families((base,pivot,pivot+1),(32,))
    for k in (1,2,10,1000,10**6):
        observe('counterexample',(k,k+1),((1,0),(-1,0)),1)
    # A non-even complex example detects replacing the one-sided integral
    # by one half of its symmetric counterpart. I/T=2 +/- 2(1-cos h)/h.
    up,_ = observe('orientation',(1,2),((1,0),(0,1)),1)
    down,_ = observe('orientation',(1,2),((1,0),(0,-1)),1)
    assert up[0] > 2 > down[1]
    print(dict(stats))
    print('Maximum enclosures: individual tent comparison',float(widest_kernel),
          'and normalized one-sided integral',float(widest_integral))


if __name__ == '__main__':
    main()

"""One-sided classical sieve constants and same-start Richert gates. Python 3 stdlib."""

from bisect import bisect_left, bisect_right
from collections import Counter
from contextlib import redirect_stdout
from fractions import Fraction as Q
from functools import cache
from io import StringIO
from math import ceil, floor, isqrt
import re

from b1_23_richert_bounds import A, B, D, LEFT, RIGHT, log_bounds, ramp_integral
from b1_23_richert_gate import RECORDS, SCALE, primes_to
from b1_24_rough_gate import HOLDOUT, log_floor, signed_mass
from b1_24_sieve_bounds import affine_integral_upper
from b1_25_candidate_gate import select_deficient
from b1_25_transfer_gate import BIG_START, factor_interval, marked_weights, transfer
from b1_26_richert_gate import PAIR_TOP, PAIR_WITNESS
from b1_29_signed_transfers import check as old_signed_optimum

THETA = Q(5,8)
CROSS = THETA-3*D
BREAK = Q(3,8)
UNITS = 10**17
NGRID = 2048


def affine(x,y,u,v,c,s):
    x,y,u,v,c,s = map(Q,(x,y,u,v,c,s))
    return (-affine_integral_upper(x,y,-u,-v,c,s),
            affine_integral_upper(x,y,u,v,c,s))


def credit_pair():
    r = Q(3,10)
    return tuple(log_bounds(PAIR_TOP/D)[i]**2*log_bounds(r/D-1)[i]/(3*r) for i in (0,1))


@cache
def J(z):
    """Enclose integral_0^z log(1+v)/(2+v) dv by consecutive alternating sums."""
    assert 0 <= z < Q(3,10)
    c = Q(0)
    total = Q(0)
    for k in range(1,14):
        c = (c+Q(1,k))/2
        total += (-1)**(k+1)*c*z**(k+1)/(k+1)
        if k == 12:
            lower = total
    return Q(floor(lower*UNITS),UNITS), Q(ceil(total*UNITS),UNITS)


def rectangles(x,y,fn):
    """fn(lo,hi) encloses the integrand throughout the closed cell."""
    step = (y-x)/NGRID
    lo = hi = 0
    for i in range(NGRID):
        left = x+i*step
        a,b = fn(left,left+step)
        lo += floor(a*UNITS)
        hi += ceil(b*UNITS)
    return lo*step/UNITS, hi*step/UNITS


def certificate():
    assert D < B < LEFT < CROSS < Q(1,4) < BREAK < A
    # For 4<s<5, (sf(s))'=F(s-1) adds an integral of J(u)/(3+u).
    extra = rectangles(Q(0), THETA/D-4, lambda x,y:(J(x)[0]/(3+y),J(y)[1]/(3+x)))
    rough = tuple(2/THETA*(log_bounds(THETA/D-1)[i]+extra[i]) for i in (0,1))
    # Baseline debit uses 2/A(t). Clip once on [d,b].
    slope = -1/(A-B)
    base_parts = (affine(D,B,1,0,THETA,-1), affine(B,BREAK,-A*slope,slope,THETA,-1),
                  affine(BREAK,A,-A*slope,slope,1,Q(-2)))
    base = tuple(sum(q[i] for q in base_parts) for i in (0,1))
    # Here s>3. Both c(t)/(t*(theta-t)) and J(s-3) decrease on [d,CROSS].
    def debit_J(x,y):
        def at(t,i):
            return 2*min(1,(A-t)/(A-B))*J((THETA-t)/D-3)[i]/(t*(THETA-t))
        return at(y,0),at(x,1)
    correction = rectangles(D,CROSS,debit_J)
    # The small endpoint is a semiprime, so the prime cofactor survives the
    # larger cutoff p^(A(t)/2), even where A(t)>3d.
    small = affine(B,LEFT,B*slope,-slope,THETA,-1)
    high = 128*(Q(1,2)-RIGHT)
    pair = credit_pair()
    lo = rough[0]-base[1]-correction[1]-small[1]-high+pair[0]
    hi = rough[1]-base[0]-correction[0]-small[0]-high+pair[1]
    # A second coarse route uses the pre-existing f(4) and 2/min(A(t),3d).
    def constant(x,y,u,v):
        return 2/(3*D)*(u*log_bounds(y/x)[1]+v*(y-x))
    capped = (constant(D,B,1,0)+constant(B,CROSS,-A*slope,slope)
              +affine(CROSS,BREAK,-A*slope,slope,THETA,-1)[1]+base_parts[-1][1])
    coarse = 2/(4*D)*log_bounds(3)[0]-capped-small[1]-high+pair[0]
    mean = ramp_integral(Q(1),LEFT,Q(399,1000))
    assert coarse > Q('.404') and lo > Q('.4839') and hi < Q('.5') and mean[0]>Q('.52633')
    assert (Q(1,2)-Q('.399'))/(1-Q('.399')) > Q(1,6)
    for name,bounds in [('rough',rough),('baseline capped-charge debit',base),
                        ('F continuation in debit',correction),('low semiprime endpoint',small),
                        ('distinct pair credit',pair),('exact expression',(lo,hi)),
                        ('ordinary model semiprime supply through .399',mean)]:
        print(name,*(f'{float(s):.10f}' for s in bounds))
    print('f(4), level clipped at 3d, lower',float(coarse))
    return Q(floor(lo*10**5),10**5)


def estimates(fs,p,h,lp):
    semis = Counter(t[0] for t in fs[:h] if len(t)==2)
    primes = sum(len(t)==1 for t in fs[:h])
    weights = marked_weights(p,semis,lp)
    marked = {q:semis[q] for q in weights}
    raw = signed_mass(marked,0,weights,lp,h)
    raw = (raw[0]+Q(primes*lp,SCALE*h),raw[1]+Q(primes*(lp+1),SCALE*h))
    signed = signed_mass(marked,primes,weights,lp,h)
    return primes,raw,signed


def actual(gate):
    primes = primes_to(11_000_001+isqrt(44_000_000))
    selected,pop = select_deficient(primes)
    groups = {'records':set(RECORDS),'primary':set(primes[bisect_left(primes,1000):
              bisect_right(primes,10000)])|set(RECORDS), 'holdout':set(primes[
              bisect_left(primes,HOLDOUT[0]):bisect_right(primes,HOLDOUT[1])]), 'low':set(selected)}
    print('density screen',pop,'selected',len(selected))
    stats = Counter()
    minima = {}
    max_width = Q(0)
    unresolved_density = 0
    for p in sorted(set.union(*groups.values())):
        h = 1+isqrt(4*p)
        gp = primes[bisect_right(primes,p)]-p-1
        assert 0<gp<=h
        fs = factor_interval(p,h)
        for name,width in [('full',h),('gap',gp)]:
            n,(l,u),(s,v) = estimates(fs,p,width,log_floor(p))
            if name=='full' and p in groups['low']:
                lp = log_floor(p)
                dl,du = Q(n*lp,SCALE*h),Q(n*(lp+1),SCALE*h)
                assert dl>=Q('.73948') or du<Q('.73948')
                unresolved_density += du<Q('.73948')
            assert (l>gate or u<=gate) and (s>Q('.48') or v<=Q('.48'))
            max_width = max(max_width,u-l,v-s)
            assert name=='full' or n==0
            for g,members in groups.items():
                if p in members:
                    key = g,name
                    for stat,value in [('count',1),('empty',n==0),('lower fail',u<=gate),
                                       ('signed .48 fail',s>Q('.48'))]:
                        stats[key,stat] += value
                    minima[key] = min(minima.get(key,(l,p)),(l,p))
    for g in groups:
        for name in ('full','gap'):
            key = g,name
            print(key,[stats[key,m] for m in ('count','empty','lower fail','signed .48 fail')],
                  'minimum',float(minima[key][0]),'at',minima[key][1])
    assert max_width < Q(1,10**17)
    print('full starts below .73948 across both screened ranges',unresolved_density)
    print('max arithmetic enclosure width',float(max_width))


def models():
    # This routine re-factors and checks every eligible label in the ten old optima.
    failed_40 = failed_48 = 0
    for p in (*RECORDS,PAIR_WITNESS):
        out = StringIO()
        with redirect_stdout(out):
            old_signed_optimum(p)
        m = re.search(r'\(W_m-3P_weighted\)/N=\[(-?\d+),(-?\d+)\]/10\^6',out.getvalue())
        lo,hi = (Q(int(m.group(i)),10**6) for i in (1,2))
        assert all(lo>c or hi<=c for c in (Q('.4'),Q('.48')))
        failed_40 += lo>Q('.4')
        failed_48 += lo>Q('.48')
    v = transfer(BIG_START)
    assert v.background_change==0
    fs = factor_interval(BIG_START,v.width)
    # Exact interval for the unchanged middle mass, recomputed at modeled P=0.
    semis = Counter(t[0] for t in fs if len(t)==2)
    lp = log_floor(BIG_START)
    w = marked_weights(BIG_START,semis,lp)
    lo,hi = signed_mass({q:semis[q] for q in w},0,w,lp,v.width)
    assert lo>Q('.92104') and hi-lo<Q(1,10**17)
    print('B1_29 ten finite optima failing .40 and .48',failed_40,failed_48)
    print('B1_25 finite zero-prime model',BIG_START,'normalized middle mass',float(lo))


if __name__=='__main__':
    certified = certificate()
    print('strict lower target used in finite gates',certified,flush=True)
    actual(certified)
    models()

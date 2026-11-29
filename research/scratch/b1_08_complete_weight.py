"""Continuous sign and integral certificates for four Ford–Maynard weights.

Run with Python 3.10+ and NumPy. All integral bounds are rounded outwards
using integers. Fractions in the tail calculation have unbounded precision.
"""
from fractions import Fraction as F
from itertools import combinations, groupby, islice
from math import comb, factorial, prod
from functools import cache

import numpy as np


SCALE = 10**10
MODES = ("boxes/off", "boxes/on", "expanded/off", "expanded/on")
INT_MAX = 2**63-1


def triangle_certificates(n=3000):
    """Disjoint (u,v) cells contained in the residual triple region."""
    assert n % 30 == 0
    totals = dict.fromkeys(("small_gamma", "outside_boxes", "small_theta", "outside_guard"), 0)
    for i in range(n//30, n//3):
        j = np.arange(i+1, (n-i)//2, dtype=np.int64)
        k = n-i-j  # upper endpoint of n*w
        ordered = j+1 <= k-2
        inside = np.zeros(len(j), dtype=bool)
        for m in range(1, 6):
            # Refine the last coordinate w into m equal parts. For every subset
            # use the extrema of a*u+b*v+l*(1-u-v)/m as an affine function.
            ok = (23*(i+1) <= 10*n) & (23*(j+1) <= 10*n) & (23*k <= 10*m*n)
            for a in (0, 1):
                for b in (0, 1):
                    for l in range(m+1):
                        if (a, b, l) in ((0, 0, 0), (1, 1, m)):
                            continue
                        di, dj = m*a-l, m*b-l
                        origin = l*n+di*i+dj*j
                        lo, hi = origin+min(di,0)+min(dj,0), origin+max(di,0)+max(dj,0)
                        ok &= (15*hi <= 7*m*n) | (15*lo >= 8*m*n)
            inside |= ok
        valid = inside & ordered
        # Superset of the old pair support, including the reopened wedge.
        old_possible = ((5*(i+j) <= n) |
                        ((25*i <= 2*n) & (6*(j+1) >= n) & (3*j <= n)) |
                        ((25*(i+1) >= 2*n) & (25*i <= 3*n) &
                         (5*(j+1) >= n) & (25*j <= 7*n)))
        tests = {"small_gamma": 23*k <= 10*n,
                 "outside_boxes": (23*(k-2) >= 13*n) & ~old_possible,
                 "small_theta": 15*k <= 7*n,
                 "outside_guard": (15*(k-2) >= 8*n) & (15*(2*i+j) >= 8*n)}
        weight = SCALE*n//((i+1)*(j+1)*k)
        for name, mask in tests.items():
            totals[name] += int(weight[valid & mask].sum())
    return {k: F(v, SCALE) for k,v in totals.items()}


def pairs(lo, hi, i, j, n):
    """Certainly/possibly enabled on a cell. Intersections are conservative."""
    a, b, A, B = lo[:, i], lo[:, j], hi[:, i], hi[:, j]
    box1_in = (30*a>=n)&(25*A<=2*n)&(6*b>=n)&(3*B<=n)
    box1_any = (30*A>=n)&(25*a<=2*n)&(6*B>=n)&(3*b<=n)
    box2_in = (25*a>=2*n)&(25*A<=3*n)&(5*b>=n)&(25*B<=7*n)
    box2_any = (25*A>=2*n)&(25*a<=3*n)&(5*B>=n)&(25*b<=7*n)
    old_in = (5*(A+B)<=n) | box1_in | box2_in
    old_any = (5*(a+b)<=n) | box1_any | box2_any
    guard_in = (15*(A+B)<=7*n) & (15*(2*A+B)<=8*n)
    guard_any = (15*(a+b)<=7*n) & (15*(2*a+b)<=8*n)
    wedge_in = box2_in & (75*(2*a+b)>=37*n)
    wedge_any = box2_any & (75*(2*A+B)>=37*n)
    for sure, possible in ((old_in, old_any), (guard_in, guard_any)):
        yield sure & ~wedge_any, possible & ~wedge_in
        yield sure, possible


def ordered_cells(n, k):
    """Sorted floor indices for interior slices with sum(x_i)=1."""
    def build(prefix, minimum, remaining, count):
        if count == 1:
            for last in range(max(minimum, remaining-k+1), remaining):
                yield (*prefix, last)
            return
        for first in range(minimum, (remaining-1)//count+1):
            yield from build((*prefix, first), first, remaining-first, count-1)
    yield from build((), n//30, n, k)


@cache
def eulerian(n, j):
    if n == 0:
        return int(j == 0)
    if not 0 <= j < n:
        return 0
    return (j+1)*eulerian(n-1,j)+(n-j)*eulerian(n-1,j-1)


def ceil_div(a, b):
    return -((-a)//b)


def cell_weights(lo, hi, s, n):
    """Eulerian cube slice volume divided by coordinate product and tie factorials."""
    k = lo.shape[1]
    # Bound the products before accumulating in int64 (AM-GM at fixed sum).
    assert (n+k)**k < INT_MAX*k**k
    eul = np.array([0]+[eulerian(k-1,j) for j in range(k-1)], dtype=np.int64)
    assert SCALE*n*max(map(int,eul)) < INT_MAX
    numerator = SCALE*n*eul[s]
    run = np.ones(len(s), dtype=np.int64)
    ties = run.copy()
    for j in range(1,k):
        run = np.where(lo[:,j] == lo[:,j-1], run+1, 1)
        ties *= run
    den2 = ties*factorial(k-1)
    lower = numerator//np.prod(hi,axis=1)//den2
    upper = ceil_div(ceil_div(numerator,np.prod(lo,axis=1)),den2)
    return lower, upper


def batch_bounds(lo, n):
    k = lo.shape[1]
    hi = lo+1
    s = n-np.sum(lo,axis=1)
    # Every coagulation in H also avoids the symmetric forbidden band.
    outer = np.ones(len(lo),dtype=bool)
    inner = 23*hi[:,-1] <= 10*n
    for m in range(1,k//2+1):
        for sub in combinations(range(k),m):
            left = lo[:,sub].sum(axis=1)
            vmin = left+np.maximum(0,s-(k-m))
            vmax = left+np.minimum(m,s)
            outer &= ~((15*vmin>=7*n)&(15*vmax<=8*n))
            inner &= (15*vmax<=7*n)|(15*vmin>=8*n)
    # Only use inner points in R here. Dedicated finer triple integration
    # also recognizes coagulations and supplies a separate lower loss bound.
    assert np.all(~inner|outer)
    m_min = np.sum(15*hi<=7*n,axis=1)
    m_max = np.sum(15*lo<=7*n,axis=1)
    low = np.tile(m_min-1,(4,1))
    high = np.tile(m_max-1,(4,1))
    for i,j in combinations(range(k),2):
        coeff = i-1   # zero-based i. This is the contribution to -h.
        if coeff == 0:
            continue
        for mode,(sure,possible) in enumerate(pairs(lo,hi,i,j,n)):
            if coeff>0:
                low[mode] += coeff*sure
                high[mode] += coeff*possible
            else:
                low[mode] += coeff*possible
                high[mode] += coeff*sure
    lower_w, upper_w = cell_weights(lo,hi,s,n)
    lower = (lower_w*inner*np.maximum(low,0)).sum(axis=1)
    upper = (upper_w*outer*np.maximum(high,0)).sum(axis=1)
    return lower,upper


def integrate(n,k):
    assert n%30==0 and 3<=k<=9
    lows, highs = [0]*4, [0]*4
    cells = ordered_cells(n,k)
    while block := list(islice(cells,8192)):
        a,b = batch_bounds(np.array(block,dtype=np.int64),n)
        for i in range(4):
            lows[i] += int(a[i])
            highs[i] += int(b[i])
    return [(F(lo,SCALE),F(hi,SCALE)) for lo,hi in zip(lows,highs)]


def high_dimension_loss(first=10,n=600):
    # Remove one coordinate by sum(x_i)=1 and symmetry. Integrate the
    # other k-1 over floor bins, dropping the band condition.
    step = [0]*(n+1)
    for i in range(n//30,n):
        step[i] = ceil_div(SCALE,i)
    coeffs = [1]
    upper = F(0)
    for k in range(2,31):
        cap = n-n//30
        new = [0]*(cap+1)
        for i in range(n//30,cap+1):
            for j in range(min(len(coeffs),cap-i+1)):
                new[i+j] += step[i]*coeffs[j]
        coeffs = new
        if k>=first:
            mass = F(sum(coeffs), SCALE**(k-1)*factorial(k-1))
            upper += (k-1+comb(k-1,3))*mass
    return upper


def core_checks():
    # Verify the slice-volume normalizations and the rank formula against
    # the direct subset definition, including repeated coordinates.
    assert all(sum(eulerian(k,j) for j in range(k))==factorial(k) for k in range(1,10))
    for k in range(3,8):
        volume_num = 0
        for cell in ordered_cells(30,k):
            mult = prod(factorial(sum(1 for _ in group)) for _,group in groupby(cell))
            volume_num += eulerian(k-1,30-sum(cell)-1)*(factorial(k)//mult)
        assert volume_num == (30-k)**(k-1)
    # Rational witnesses with denominator 125. The second is a completion
    # of (20,20,30)/125 by a tiny coordinate, placing that triple in G2.
    for pattern in ((20,30,F(75,2),F(75,2)), (1,20,20,27,27,30)):
        assert sum(pattern)==125 and 23*max(pattern)<10*125
        assert all(15*sum(s)<7*125 or 15*sum(s)>8*125
                   for j in range(1,len(pattern)) for s in combinations(pattern,j))
    assert 70*23<=13*125<71*23 and F(1,125)<F(1,30)
    points = 0
    def partitions(rem,minimum,parts):
        if rem == 0:
            yield parts
        for t in range(minimum,rem+1):
            yield from partitions(rem-t,t,parts+(t,))
    for a in partitions(30,1,()):
        if len(a)<2:
            continue
        sums = 1
        for v in a:
            sums |= sums<<v
        if sums & ((1<<14)|(1<<15)|(1<<16)):
            continue
        points += 1
        for mode in range(4):
            def enabled(x,y):
                box1 = 1 < x and 25*x<60 and 6*y>30 and 3*y<30
                box2 = 25*x>60 and 25*x<90 and 5*y>30 and 25*y<210
                wedge = box2 and 75*(2*x+y)>1110
                old = x+y<6 or box1 or box2
                guard = x+y<14 and 2*x+y<=16
                return (old if mode<2 else guard) and (mode%2==1 or not wedge)
            small = sum(v<14 for v in a)
            direct = 1-small+sum(enabled(x,y) for x,y in combinations(a,2))
            direct -= sum(x+y+z<14 and enabled(y,z) for x,y,z in combinations(a,3))
            ranked = 1-small+sum((1-i)*enabled(a[i],a[j]) for i,j in combinations(range(len(a)),2))
            assert direct == ranked <= 0
    return points


def main():
    print("Sign/rank regression on",core_checks(),"band-avoiding composite partitions of 30")
    tri = triangle_certificates()
    print("Triple measures rounded down at 10^-10 per cell")
    for name,value in tri.items():
        print(name,f"{float(value):.10f}")
    family_loss = [2*tri["small_gamma"]+tri["outside_boxes"]]*2
    family_loss += [2*tri["small_theta"]+tri["outside_guard"]]*2
    lows,highs = [F(0)]*4,[F(0)]*4
    for k,n in ((3,600),(4,240),(5,120),(6,90),(7,60),(8,60),(9,60)):
        intervals = integrate(n,k)
        for i,(lo,hi) in enumerate(intervals):
            lows[i] += max(lo,family_loss[i]) if k==3 else lo
            highs[i] += hi
            assert (max(lo,family_loss[i]) if k==3 else lo) <= hi
        print("dimension",k,"mesh",n,[(round(float(a),5),round(float(b),5)) for a,b in intervals])
    tail=high_dimension_loss()
    print("loss in dimensions 10-30 at most",float(tail))
    for name,lo,hi in zip(MODES,lows,highs):
        # Outward rounding of the complete Theorem 7.3 expression, not of C^-.
        left=(1000*(1-hi-tail)).__floor__()/1000
        right=(1000*(1-lo)).__ceil__()/1000
        print(name,"complete margin in",left,right)
        assert right < 0


if __name__ == "__main__":
    main()

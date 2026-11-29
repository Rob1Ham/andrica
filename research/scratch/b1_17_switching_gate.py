"""Buchstab reference enclosures and actual-window tests of two switching layers."""
from bisect import bisect_right
from decimal import Decimal, localcontext
from fractions import Fraction
from math import isqrt

import numpy as np

from b1_12_window_checks import LIMIT, RECORDS, SCALE, log_floor


def buchstab(m=10000):
    """Enclose U(t)=t omega(t) at grid points with integer outward rounding."""
    precision = 10**16
    low = [precision]*(8*m+1)
    high = low.copy()
    for j in range(2*m, 8*m):
        # U is nondecreasing. Integrate U(t-1)/(t-1) on this one mesh cell.
        low[j+1] = low[j]+low[j-m]//(j-m+1)
        high[j+1] = high[j]+(high[j+1-m]+j-m-1)//(j-m)
    return [(u, Fraction(low[u*m],precision), Fraction(high[u*m],precision))
            for u in (4,5,6,7,8)]


def prime_mask(end):
    flag = np.ones(end+1, dtype=bool)
    flag[:2] = False
    for q in range(2,isqrt(end)+1):
        if flag[q]:
            flag[q*q::q] = False
    return flag


def counts_in(mask, p, y):
    acc = np.cumsum(mask, dtype=np.int32)
    return acc[y]-acc[p]


def rough_counts(u, primes, p, y, end, use=None):
    rough = np.ones(end+1,dtype=bool) if use is None else use.copy()
    rough[:2] = False
    result = np.zeros(len(p),dtype=np.int32)
    begin = 0
    for q in primes:
        cut = q**u
        stop = np.searchsorted(y, cut) if cut <= end else len(y)
        if stop>begin:
            result[begin:stop] = counts_in(rough,p[begin:stop],y[begin:stop])
        if cut > end:
            return result
        rough[q::q] = False
        begin = stop
    raise AssertionError('exhausted primes')


def least_q_semi(primes, flags, p, y, end, exponent):
    """q*r with both prime, Y^(1/6)<q<=p^exponent, q<=r."""
    top,bot = exponent.numerator,exponent.denominator
    result = np.zeros(len(p), dtype=np.int32)
    for q in primes:
        if q**bot>int(p[-1])**top:
            break
        # Both integer conditions are monotone in start.
        lo, hi = 0, len(p)
        while lo<hi:
            mid = (lo+hi)//2
            if int(p[mid])**top >= q**bot:
                hi = mid
            else:
                lo = mid+1
        stop = np.searchsorted(y,q**6) if q**6 <= end else len(y)
        if lo>=stop:
            continue
        mask = np.zeros(end+1,dtype=bool)
        mask[q*q::q] = flags[q:end//q+1]
        result[lo:stop] += counts_in(mask,p[lo:stop],y[lo:stop])
    return result


def constants():
    with localcontext() as ctx:
        ctx.prec = 50
        # Every logarithm is correctly rounded. All combinations below have
        # absolute error < 10^-46 (at most four small terms and multipliers).
        two, three = map(Decimal,(2,3))
        L6 = 4*two.ln()
        L8 = 4*three.ln()
        B = 4*(Decimal(14).ln()-Decimal(13).ln())
        M = Decimal(35).ln()-Decimal(33).ln()
        return [L8,L6,L8-L6,B,L6-B], M


def quint_cap(mesh=60000):
    """Upper Darboux rectangle mass on u<=v, u+v<=2/5; divide by three."""
    assert mesh%30==0
    scale = 10**12
    units=0
    for i in range(mesh//6,mesh//5):
        j=np.arange(i,2*mesh//5-i,dtype=np.int64)
        den=3*i*j*(mesh//2-i-j-2)
        # Boundary cells (including ties) may be counted in full.
        units+=int(((2*mesh*scale+den-1)//den).sum())
    cap=Fraction(units,scale)
    assert cap<Fraction(173,1000)
    return cap


def balanced_semiprimes(primes,starts,end):
    # Reuse the exact start intervals from the B1_18 certificate.
    from b1_18_balanced_semiprimes import add, last_start
    diff=np.zeros(len(starts)+1,dtype=np.int32)
    for j,q in enumerate(primes):
        if q*q>end:
            break
        upper=last_start(q)
        if (q-1)**2>upper:
            continue
        largest=upper+1+isqrt(4*upper)
        for r in primes[j:bisect_right(primes,largest//q)]:
            n=q*r
            add(diff,starts,n+1-isqrt(4*n),min(upper,n-1))
    return np.cumsum(diff[:-1],dtype=np.int32)


def omega_five_mask(primes,end):
    left=np.arange(end+1,dtype=np.int32)
    orders=np.zeros(end+1,dtype=np.int8)
    for q in primes:
        if q*q>end:
            break
        power=q
        while power<=end:
            orders[power::power]+=1
            left[power::power]//=q
            power*=q
    return orders+(left>1)==5


def main():
    refs = buchstab()
    print('u, lower and upper composite coefficient (rounded display only)')
    for u,a,b in refs:
        print(u, float(a-1),float(b-1))
    thresholds, small_reference = constants()
    cap5=quint_cap()
    print('quintuple cap',float(cap5))
    print('L8,L6,B1,B2,remaining cap' ,[float(v) for v in thresholds])
    for u, lo, hi in refs:
        if u in (6,8):
            L = Fraction(thresholds[0 if u==8 else 1])
            err = Fraction(1,10**46)
            margin_lo, margin_hi = L-hi+1-err, L-lo+1+err
            print('margin',u,float(margin_lo),float(margin_hi))
            if u==6:
                remain = Fraction(thresholds[-1])+Fraction(small_reference)
                print('residual excess room',float(remain-hi+1-2*err),float(remain-lo+1+2*err))
    end = LIMIT+isqrt(4*LIMIT)+1
    flags = prime_mask(end)
    primes = [int(v) for v in np.flatnonzero(flags)]
    starts = np.array([q for q in primes if (1000<=q<=LIMIT) or q in RECORDS],dtype=np.int64)
    y = np.array([int(p)+1+isqrt(4*int(p)) for p in starts],dtype=np.int64)
    pc = counts_in(flags, starts, y)
    r6=rough_counts(6, primes,starts,y,end)
    r8=rough_counts(8, primes,starts,y,end)
    c6=r6-pc
    c8=r8-pc
    n2=least_q_semi(primes,flags,starts,y,end,Fraction(7,40))
    slim=least_q_semi(primes,flags,starts,y,end,Fraction(17,100))
    c5=rough_counts(6,primes,starts,y,end,omega_five_mask(primes,end))
    n1=r8-r6
    remain=c6-n2
    assert min(remain)>=0 and min(n1)>=0 and np.all(c8==remain+n2+n1)
    balanced=balanced_semiprimes(primes,list(map(int,starts)),end)
    counts = (r8,r6,n1,n2,remain,c6,c5,c6-c5,slim,c6-c5-slim,c6-c5-slim-balanced)
    with localcontext() as ctx:
        ctx.prec=50
        slim_cap=4*(Decimal(34).ln()-Decimal(33).ln())
        quint=Decimal(cap5.numerator)/Decimal(cap5.denominator)
        thresholds+= [thresholds[1],quint,thresholds[1]-quint,slim_cap,thresholds[1]-quint-slim_cap]
        print('slim and quintuple branch remaining cap',thresholds[-1])
        thresholds.append(thresholds[-1]-Decimal('.128'))
        print('combined branch remaining cap',thresholds[-1])
    assert np.min(counts[-1])>=0
    eps = Fraction(1,10**46)
    bounds = [(int((Fraction(v)-eps)*SCALE),int((Fraction(v)+eps)*SCALE)+1)
              for v in thresholds]
    failures = [0]*len(counts)
    nonzero = [0]*len(counts)
    first = [None]*len(counts)
    best_lower, best_upper, best_length, worst = 0,0,1,0
    for i,v in enumerate(starts):
        p,Y = int(v),int(y[i])
        n = Y-p
        lp = log_floor(p)
        value = int(counts[-1][i])
        lower, upper = value*lp, value*(lp+1)
        if lower*best_length > best_upper*n:
            best_lower,best_upper,best_length,worst=lower,upper,n,p
        else:
            assert upper*best_length < best_lower*n
        flags_record=[]
        for j,(a,(cl,ch)) in enumerate(zip(counts,bounds)):
            num=int(a[i])
            nonzero[j] += num>0
            # At tested starts the enclosures for count log(p)/H and thresholds
            # are disjoint, deciding both strict and nonstrict comparisons.
            above = num*lp > ch*n
            below = num*(lp+1) < cl*n
            assert above or below
            passed = above if j<=1 else below
            flags_record.append(passed)
            if not passed:
                failures[j]+=1
                if first[j] is None:
                    first[j]=p
        if p in RECORDS:
            print('record',p,'counts',[int(a[i]) for a in counts],'pass',flags_record)
    assert len(starts)==664414
    assert worst==1232003 and Fraction(best_upper,best_length*SCALE)<Fraction('2.349993014067')
    print('maximum K normalized at',worst,'upper',float(Fraction(best_upper,best_length*SCALE)))
    print('all starts',len(starts),'nonzero',nonzero,'failures',failures,'first',first)


if __name__=='__main__':
    main()

"""Upper quadrature, exact small-window counts, and segmented checks above the Lean prefix."""
from decimal import Decimal, localcontext
from fractions import Fraction
from math import isqrt, log
import numpy as np
from sympy import integer_nthroot, nextprime

from b1_17_switching_gate import LIMIT, RECORDS, SCALE, log_floor, omega_five_mask, prime_mask, rough_counts


def packet_cap(mesh=60000):
    assert mesh % 600 == 0
    scale = 10**13
    units = 0
    top = 43*mesh//100
    for i in range(mesh//6, (top+1)//2):
        j = np.arange(i,top-i,dtype=np.int64)
        # Upper endpoints in reciprocal denominator for the leftover level,
        # lower endpoints for both primes and for their sum in the numerator.
        den = 3*i*j*(mesh//2-i-j-2)
        num = 20*scale*(top-i-j)
        assert np.all(den > 0) and 20*scale*top < 2**63-1
        units += int(((num+den-1)//den).sum())
    return Fraction(units,scale)



def triple_credit(mesh=6000):
    """Inner cells for the long-reference sum of the rational pair credits."""
    assert mesh % 600 == 0
    scale = 10**13
    units = 0
    for i in range(mesh//6,43*mesh//200):
        j = np.arange(i+1,43*mesh//100-i,dtype=np.int64)
        cents = np.maximum(0,(430*mesh-1000*(i+j+2))//(3*mesh))
        den = 100*(i+1)*(j+1)*(mesh-i-j)
        units += int((cents*(mesh*scale)//den).sum())
    return Fraction(units,scale)


def naive_quartet_cost(mesh=6000):
    """Lower Darboux rectangles for the cost of the discarded two-least-prime majorant."""
    units = 0
    scale = 10**11
    for i in range(mesh//6,9*mesh//40):
        # Require (i+1)+3(j+1) <= mesh and j>i throughout the cell.
        j = np.arange(i+1,(mesh-i-1)//3,dtype=np.int64)
        den = (i+1)*(j+1)*(mesh//2-i-j)
        units += int((2*mesh*scale//den).sum())
    return Fraction(units,scale)


def small_gate(cap):
    end = LIMIT+isqrt(4*LIMIT)+1
    primes = list(map(int,np.flatnonzero(prime_mask(end))))
    starts = np.array([p for p in primes if 1000 <= p <= LIMIT or p in RECORDS],dtype=np.int64)
    ends = np.array([int(p)+1+isqrt(4*int(p)) for p in starts],dtype=np.int64)
    counts = rough_counts(6,primes,starts,ends,end,omega_five_mask(primes,end))
    bad = []
    for p,y,count in zip(starts,ends,counts):
        p, h, n = int(p),int(y-p),int(count)
        if not n:
            continue
        lf = log_floor(p)
        target = h*SCALE*cap.numerator
        assert n*(lf+1)*cap.denominator < target or n*lf*cap.denominator > target
        if n*lf*cap.denominator > target:
            bad.append(p)
    assert len(starts) == 664414 and bad == [23]
    print('required starts',len(starts),'nonzero',np.count_nonzero(counts),
          'failures',len(bad),'first',bad[:6],'failed records',set(bad).intersection(RECORDS))


def segment(p):
    h = 1+isqrt(4*p)
    y = p+h
    left = np.arange(p+1,y+1,dtype=np.int64)
    order = np.zeros(h,dtype=np.uint8)
    squarefree = np.ones(h,dtype=bool)
    least = np.zeros(h,dtype=np.int64)
    for q in map(int,np.flatnonzero(prime_mask(isqrt(y)))):
        off = (-p-1) % q
        view = least[off::q]
        view[view == 0] = q
        squarefree[(-p-1) % (q*q)::q*q] = False
        power = q
        while power <= y:
            off = (-p-1) % power
            order[off::power] += 1
            left[off::power] //= q
            power *= q
    order += (left > 1)
    single = least == 0
    least[single] = left[single]
    rough = least > int(integer_nthroot(y,6)[0])
    small = int(integer_nthroot(p**17,100)[0])
    balanced = int(integer_nthroot(p**499,1000)[0])
    keep = rough & ((order == 3) | (order == 4) |
                    ((order == 2) & (least > small) & (least <= balanced)))
    assert np.all(order[rough] <= 5)
    # Price exactly the positive cent credits actually present in this window.
    cutoff = int(integer_nthroot(y,6)[0])
    last_product = int(integer_nthroot(y**427,1000)[0])
    primes = np.flatnonzero(prime_mask(last_product//(cutoff+1)))
    primes = list(map(int,primes[primes>cutoff]))
    eligible = rough & squarefree & ((order == 3) | (order == 4))
    credits = 0
    for i,q in enumerate(primes):
        for r in primes[i+1:]:
            d = q*r
            if d > last_product:
                break
            start = (-p-1) % d
            dpow = d**1000
            for pos in np.flatnonzero(eligible[start::d]):
                n = p+1+start+int(pos)*d
                cents = max(0,int((430-1000*log(d)/log(n))/3))
                if cents:
                    assert dpow <= n**(430-3*cents)
                assert dpow > n**(430-3*(cents+1))
                credits += cents
    count = int(np.count_nonzero(keep))
    return h,int(np.count_nonzero(rough & (order==5))),count,credits


if __name__ == '__main__':
    cap = packet_cap()
    assert cap < Fraction(121,1000)
    print('outward quintuple cap', cap, float(cap),flush=True)
    credit = triple_credit()
    five_reference = Fraction(5**5, 6**4*24*120)
    room = Fraction('0.0114186')+Fraction('.172698453844')-cap+five_reference+Fraction(188,100)*credit
    print('triple reference credit',float(credit),'residual reference headroom lower',float(room))
    print("naive quartet cost lower", float(naive_quartet_cost()))
    assert naive_quartet_cost() > Fraction(27,10)
    small_gate(cap)
    with localcontext() as ctx:
        ctx.prec = 48
        c = Decimal(cap.numerator)/Decimal(cap.denominator)
        threshold = 4*(Decimal(2).ln()+Decimal(33).ln()-Decimal(34).ln())-Decimal('.128')-c
        print('residual threshold',threshold,flush=True)
        for anchor in (10000733,10**8,10**10,10**12):
            p = int(nextprime(anchor))
            h,c5,count,credits = segment(p)
            rate = Decimal(count)*Decimal(p).ln()/h
            w_rate = (Decimal(count)-Decimal(credits)/100)*Decimal(p).ln()/h
            passed = w_rate < threshold-Decimal('.05')-Decimal('1e-42')
            assert passed and credits >= 0
            print('large',p,h,c5,count,credits,float(rate),float(w_rate),'delta=.05',passed,flush=True)

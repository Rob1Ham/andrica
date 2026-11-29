"""B1_40 tests (A-3M)/N² <= 0.00043 on actual intervals using rational enclosures.

A counts unordered coprime, exponent-separated pairs of marked semiprimes.
M counts a marked semiprime and a prime, in either order, once. Both sites lie
in the test interval. Only H/4 < |i-j| < 3H/4 is used. Python 3 stdlib.
"""
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, isqrt

from b1_23_richert_gate import RECORDS, SCALE, primes_to
from b1_24_rough_gate import WEIGHT_SCALE, log_floor
from b1_25_candidate_gate import select_deficient
from b1_25_transfer_gate import factor_interval, marked_weights
from b1_39_separated_semiprimes import BIG, SCREEN, SEPARATION, above

LIMIT = F(43,100000)
RELAXED = F(1394,100000)


class RankMass:
    """Fenwick sums of eligible left sites by rank of their smaller prime."""
    def __init__(self, length):
        self.count = [0]*(length+1)
        self.lower = [0]*(length+1)
        self.upper = [0]*(length+1)

    def update(self, rank, weight, sign):
        j = rank+1
        while j<len(self.count):
            self.count[j] += sign
            self.lower[j] += sign*weight[0]
            self.upper[j] += sign*weight[1]
            j += j&-j

    def prefix(self, stop):
        count = low = high = 0
        while stop:
            count += self.count[stop]
            low += self.lower[stop]
            high += self.upper[stop]
            stop -= stop&-stop
        return count,low,high


def sweep(p, h, sites, prime_positions, weights):
    q_values = sorted(weights)
    power = [q**SEPARATION for q in q_values]
    indexing = {q:(i,bisect_right(power,power[i]//p),bisect_left(power,p*power[i]))
                for i,q in enumerate(q_values)}
    tree = RankMass(len(q_values))
    # Integer distances in this inclusive interval meet the two strict inequalities.
    near, far = h//4+1,(3*h-1)//4
    if near>far:
        return (0,0,0),(0,0,0)
    left = right = 0
    a_count = a_lo = a_hi = m_count = m_lo = m_hi = 0
    by_partner = defaultdict(list)
    for i,q,r in sites:
        while right<len(sites) and sites[right][0]<=i-near:
            old_q = sites[right][1]
            tree.update(indexing[old_q][0],weights[old_q],1)
            right += 1
        while left<right and sites[left][0]<i-far:
            old_q = sites[left][1]
            tree.update(indexing[old_q][0],weights[old_q],-1)
            left += 1
        _,low_stop,high_start = indexing[q]
        smaller = tree.prefix(low_stop)
        excluded = tree.prefix(high_start)
        total = tree.prefix(len(q_values))
        count,lo,hi = [a+b-c for a,b,c in zip(smaller,total,excluded)]
        a_count += count
        a_lo += weights[q][0]*lo
        a_hi += weights[q][1]*hi
        # A marked smaller factor is <sqrt(p) while its partner is >sqrt(p).
        # Only equality of two larger factors can spoil coprimality of a separated pair.
        for j,qq in by_partner[r]:
            if near<=i-j<=far and max(q,qq)**SEPARATION >= p*min(q,qq)**SEPARATION:
                a_count -= 1
                a_lo -= weights[q][0]*weights[qq][0]
                a_hi -= weights[q][1]*weights[qq][1]
        by_partner[r].append((i,q))
        left_primes = bisect_right(prime_positions,i-near)-bisect_left(prime_positions,i-far)
        right_primes = bisect_right(prime_positions,i+far)-bisect_left(prime_positions,i+near)
        partners = left_primes+right_primes
        m_count += partners
        m_lo += partners*weights[q][0]
        m_hi += partners*weights[q][1]
    return (a_count,a_lo,a_hi),(m_count,m_lo,m_hi)


def direct(p, h, sites, prime_positions, weights):
    """Unordered brute force with integer gcd, raw powers and both strict tests."""
    powers = {q:q**SEPARATION for q in weights}
    ac=al=au=mc=ml=mu=0
    for (i,q,_),(j,s,_) in combinations(sites,2):
        if h < 4*(j-i) < 3*h and gcd(p+i,p+j)==1:
            if max(powers[q],powers[s]) >= p*min(powers[q],powers[s]):
                ac += 1
                al += weights[q][0]*weights[s][0]
                au += weights[q][1]*weights[s][1]
    for i,q,_ in sites:
        for j in prime_positions:
            if h < 4*abs(j-i) < 3*h:
                mc += 1
                ml += weights[q][0]
                mu += weights[q][1]
    return (ac,al,au),(mc,ml,mu)


def atomic_gate():
    # Different weighted measures; include atoms at the separation threshold.
    x=(-3,0,2,7)
    masses=list(product(range(3),repeat=len(x)))
    cases=equal_nonzero=0
    for delta in (2,4,6):
        residual={}
        for mass in masses:
            cap=max(sum(m for u,m in zip(x,mass) if s<=u<=s+delta) for s in x)
            residual[mass]=sum(mass)-cap
        for a,b in product(masses,repeat=2):
            count=sum(a[i]*b[j] for i in range(len(x)) for j in range(len(x))
                      if abs(x[i]-x[j])>=delta)
            bound=residual[a]*residual[b]
            assert count>=bound
            cases+=1
            equal_nonzero+=count==bound>0
    # Three unit atoms per measure spaced 11 apart, half a spacing offset.
    # Each cap at width 10 is one. Exactly four of the nine products are far.
    first=(0,11,22)
    second=(5,16,27)
    assert sum(abs(a-b)>=10 for a in first for b in second)==(3-1)**2
    equal_nonzero+=1
    cases+=1
    print('atomic rank products',cases,'positive equality',equal_nonzero)


def check_cross_cell(p,h,sites,weights):
    blocks=([q for i,q,_ in sites if h<8*i<=3*h],
            [q for i,q,_ in sites if 5*h<8*i<=7*h])
    power={q:q**SEPARATION for q in weights}
    nontrivial=False
    for side in (0,1):
        residual=[]
        for block in blocks:
            mass=Counter()
            for q in block:
                mass[q]+=weights[q][side]
            cap=max((sum(v for s,v in mass.items() if q<=s and power[s]<=p*power[q])
                     for q in mass),default=0)
            residual.append(sum(mass.values())-cap)
        far=sum(weights[q][side]*weights[s][side] for q in blocks[0] for s in blocks[1]
                if max(power[q],power[s])>=p*min(power[q],power[s]))
        assert far>=residual[0]*residual[1]
        nontrivial |= residual[0]*residual[1]>0
    return nontrivial


def observe(p, fs, verify):
    h = len(fs)
    assert h >= 1
    lp = log_floor(p)
    unit_log = WEIGHT_SCALE//SCALE
    assert unit_log*SCALE == WEIGHT_SCALE
    weights=marked_weights(p,{f[0] for f in fs if len(f)==2},lp)
    sites=[(i,q,r) for i,f in enumerate(fs,1) if len(f)==2
           for q,r in (f,) if q in weights]
    primes=[i for i,f in enumerate(fs,1) if len(f)==1]
    assert all(q*q<p<r*r and q*r==p+i for i,q,r in sites)
    a,m=sweep(p,h,sites,primes,weights)
    if verify:
        assert (a,m)==direct(p,h,sites,primes,weights)
    cross_check=p in RECORDS
    cross_nontrivial=check_cross_cell(p,h,sites,weights) if cross_check else False
    den=(h*WEIGHT_SCALE)**2
    A=F(a[1],den),F(a[2],den)
    M=F(m[1]*unit_log*lp,den),F(m[2]*unit_log*(lp+1),den)
    E=A[0]-3*M[1],A[1]-3*M[0]
    assert E[1]-E[0] < F(1,10**15)
    assert 0<=A[0]<=A[1] and 0<=M[0]<=M[1]
    assert primes or E==A
    return dict(h=h, pi=len(primes), marks=len(sites), pairs=a[0], mixed=m[0],
                A=A, M=M, E=E, checked=verify,cross=cross_check,cross_positive=cross_nontrivial)


def main():
    atomic_gate()
    primes=primes_to(11_010_000)
    low,_=select_deficient(primes)
    deficient=set()
    for p in low:
        width=1+isqrt(4*p)
        n=bisect_right(primes,p+width)-bisect_right(primes,p)
        lp=log_floor(p)
        if not above(F(n*lp,SCALE*width),F(n*(lp+1),SCALE*width),SCREEN):
            deficient.add(p)
    assert len(deficient)==68
    groups={'records':set(RECORDS),
            'all1000..20000':{p for p in primes if 1000<=p<=20000},
            'P/N<.73948':deficient,
            '10000001..10002000':{p for p in primes if 10000001<=p<=10002000},
            '9bn':{BIG}}
    groups['unique union']=set.union(*groups.values())
    assert all(BIG%q for q in primes_to(isqrt(BIG)))
    counts=defaultdict(Counter)
    extreme=defaultdict(dict)
    for p in sorted(set.union(*groups.values())):
        h=1+isqrt(4*p)
        fs=factor_interval(p,h)
        gap=next(k for k,f in enumerate(fs) if len(f)==1)
        for tag,sample in [('full',fs),('interior',fs[:gap])]:
            result=observe(p,sample,verify=(p<=20000 or p in RECORDS or p==10000019 or len(sample)<=150))
            failed=above(*result['E'],LIMIT)
            deletion_failed=above(*result['A'],LIMIT)
            relaxed_failed=above(*result['E'],RELAXED)
            relaxed_deletion=above(*result['A'],RELAXED)
            if deletion_failed!=relaxed_deletion:
                print('deletion result differs between thresholds',p,tag,
                      'A/N² lower',float(result['A'][0]))
            pos=above(*result['E'],F(0))
            assert not failed or deletion_failed
            assert not relaxed_failed or failed and relaxed_deletion
            for name,starts in groups.items():
                if p not in starts:
                    continue
                key=(name,tag)
                counts[key].update(windows=1,fail=failed,positive=pos,deletion_fail=deletion_failed,
                                   relaxed_fail=relaxed_failed,relaxed_deletion=relaxed_deletion,
                                   cross=result['cross'],cross_nontrivial=result['cross_positive'],
                                   direct=result['checked'],no_primes=not result['pi'],
                                   no_A=not result['pairs'],no_M=not result['mixed'],
                                   marked_pairs=result['pairs'],mixed_pairs=result['mixed'])
                for f in ['E','A','M']:
                    item=(result[f][1],p)
                    if f not in extreme[key] or item>extreme[key][f]:
                        extreme[key][f]=item
            if p in RECORDS or p==BIG:
                print('start',p,tag,result['h'],result['pi'],result['marks'],
                      result['pairs'],result['mixed'],
                      *(f'{float(result[f][0]):.9f}' for f in ['A','M','E']),flush=True)
    for key,c in counts.items():
        print(key,dict(c),'upper maxima',tuple((f,round(float(v),9),p) for f,(v,p) in extreme[key].items()))


if __name__=='__main__':
    main()

"""Bound repeated cofactor transitions at exact prime starts. Python 3, no external dependencies."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from heapq import heapify, heappop, heappush
from math import gcd, isqrt, prod

from b1_23_richert_gate import RECORDS, primes_to, root_floor
from b1_25_transfer_gate import factor_interval
from b3_06_large_prime_neighbors import LARGE, log_bounds


def edge_constant(t):
    """Directed lower certificate for the limiting fraction of band edges."""
    b = Q(19, 200)
    m = log_bounds(Q(6, 5))[0] + (
        Q(2, 5)-2*b+(1-2*b)*log_bounds(1/(1-2*b))[0])/(1-b)
    return 2*(m-log_bounds(1+2*t)[1]-2*log_bounds(1/(1-2*t))[1])-1


def graph_for(p, length, fs):
    # t=1/60. At finite heights also require q>H for uniqueness.
    h=1+isqrt(4*p)
    lo=max(h, root_floor(p, 31, 60))
    hi=root_floor(p, 59, 60)
    a=root_floor(p, 1, 60)+1
    b=(p+h)//(lo+1)
    labels=[]
    for i, f in enumerate(fs[:length], 1):
        q=f[-1]
        n=p+i
        cofactor=n//q if lo<q<=hi else 0
        if cofactor:
            assert n==cofactor*q and a<=cofactor<=b
        labels.append(cofactor)
    counts=Counter()
    first={}
    last={}
    gaps=[]
    for i,(j,k) in enumerate(zip(labels, labels[1:])):
        if j and k:
            n=p+1+i
            assert gcd(j,k)==1 and k*((n+1)//k)-j*(n//j)==1
            if (j,k) in first:
                gap=n-last[j,k]
                assert gap>0 and gap%(j*k)==0
                if len(gaps)<1:
                    gaps.append((j,k,last[j,k],n,gap//(j*k)))
            else:
                first[j,k]=n
            last[j,k]=n
            counts[j,k]+=1
    for (j,k), count in counts.items():
        assert count<=1+(length-2)//(j*k)
    return a,b,counts,gaps


def core_stats(edges, cutoffs=(1,2,3)):
    """Peel current minimum distinct-neighbor degree; keep left and right vertices distinct."""
    graph=defaultdict(dict)
    for (j,k),v in edges.items():
        graph[j][-k]=graph[-k][j]=v
    heap=[(len(row),j) for j,row in graph.items()]
    heapify(heap)
    core=0
    erased=0
    sites=sum(edges.values())
    remaining={}
    while heap:
        d,j=heappop(heap)
        if j not in graph or d!=len(graph[j]):
            continue
        for cutoff in cutoffs:
            if d>cutoff and cutoff not in remaining:
                remaining[cutoff]=sites-erased
        core=max(core,d)
        row=graph.pop(j)
        for k,v in row.items():
            del graph[k][j]
            heappush(heap,(len(graph[k]),k))
            erased+=v
    assert erased==sites
    return core, {d:remaining.get(d,0) for d in cutoffs}


def evaluate(p,length,fs,tally,cohort,kind):
    a,b,edges,gaps=graph_for(p,length,fs)
    sites=sum(edges.values())
    diff=Counter()
    for (j,k),v in edges.items():
        diff[k-j]+=v
    span=max(0,b-a+1)
    # Each signed cofactor difference is a partial matching. Cauchy bounds its inverse sums.
    shift_cap=span+Q(max(0,length-2),a-1)
    assert all(v<=shift_cap for v in diff.values())
    core,remaining=core_stats(edges)
    used=[set(x[i] for x in edges) for i in (0,1)]
    # Refined finite certificate, charging the actual distinct vertices on each side.
    # Any neighbor >=a and all outside spacings are exact.
    degree_cap=sum(1+max(0,length-2)//(j*a) for side in used for j in side)
    for d,rem in remaining.items():
        assert sites-rem<=d*degree_cap
    if edges:
        assert sites<=core*degree_cap
    pre=(cohort,kind)
    tally[pre,'tests']+=1
    tally[pre,'positive']+=bool(sites)
    tally[pre,'edges_fail']+=sites*100000<=474*length
    tally[pre,'multigraph']+=any(v>1 for v in edges.values())
    tally[pre,'forest_with_edges']+=core==1
    for d,v in remaining.items():
        tally[pre,'core_fail',d]+=v*100000<=474*length
    high=max(diff.values(),default=0)
    return sites,len(edges),len(diff),high,core,remaining[1],remaining[2],remaining[3],gaps


def certified_cycle():
    # Full factorizations of n-1 and witnesses of order n-1. Small leaves use trial division.
    certificates={
        57109248296357:(2,[2,2,13649,1046033561]),
        1905655379515463:(5,[2,1117,43991,19390873]),
        12009599006321461:(2,[2,2,3,5,857,20183,11572061]),
        72057594037928767:(5,[2,3,12009599006321461]),
        288230376151715069:(2,[2,2,72057594037928767]),
        288230376151715827:(3,[2,3,47,83,219463,56111417]),
        461168601842742047:(5,[2,11,11,1905655379515463]),
        461168601842745323:(2,[2,13623343,16925676827]),
        576460752303427559:(7,[2,7,7,103,57109248296357]),
        576460752303431953:(5,[2,2,2,2,3,3,11,1699,214200849097]),
        768614336404573517:(2,[2,2,11,13,31,13421,3229727503]),
        768614336404575937:(5,[2,2,2,2,2,2,3,11,1699,214200849097]),
        2305843009213693951:(37,[2,3,3,5,5,7,11,13,31,41,61,151,331,1321]),
        2305843009213693967:(5,[2,1723,2447,273451615243]),
    }

    @cache
    def prime(n):
        if n<=10**12:
            assert n>=2 and all(n%d for d in range(2,isqrt(n)+1))
        else:
            g,fs=certificates[n]
            assert prod(fs)==n-1 and pow(g,n-1,n)==1
            for l in set(fs):
                assert prime(l) and pow(g,(n-1)//l,n)!=1
            # g has order n-1 in the unit group, forcing phi(n)>=n-1 and n prime.
        return True

    p=2**61-1
    h=1+isqrt(4*p)
    assert prime(p) and prime(p+16)
    lo=max(h, root_floor(p, 31, 60))
    hi=root_floor(p, 59, 60)
    rows={(3,4):33860,(3,8):26600,(5,4):16284,(5,8):32664}
    graph=Counter()
    for (j,k),shift in rows.items():
        n=p+shift
        q,r=n//j,(n+1)//k
        assert p<n<n+1<=p+h and n==j*q and n+1==k*r
        assert lo<q<=hi and lo<r<=hi and prime(q) and prime(r)
        graph[j,k]+=1
    assert core_stats(graph)[0]==2
    print('certified K2,2 at', p,'H and prime cutoffs',h,lo,hi,
          'and a prime hole at offset 16')


def main():
    certified_cycle()
    assert edge_constant(Q(1,60))>Q('.0047479')
    assert edge_constant(Q('.017057'))>0
    # A star has one popular endpoint, but disappears on degree-one removal.
    star={(100,k):3 for k in (21,23,27,29,31)}
    assert core_stats(star)[0]==1 and core_stats(star)[1][1]==0
    # Four ordered pairs with unit weights can form a genuine degree-two core.
    cycle={(j,k):1 for j in (5,7) for k in (2,4)}
    assert core_stats(cycle)[0]==2 and core_stats(cycle)[1][1]==4
    dense=[p for p in primes_to(20_000) if p>=1000]
    full_factors=factor_interval(0,20_000+1+isqrt(80_000))
    result=Counter()
    for cohort,starts in [('dense',dense),('records+large',(*RECORDS,LARGE))]:
        for p in starts:
            h=1+isqrt(4*p)
            if cohort=='dense':
                fs=full_factors[p:p+h]
            else:
                assert all(p%q for q in primes_to(isqrt(p)))
                fs=factor_interval(p,h)
            inner=next(i for i,f in enumerate(fs) if len(f)==1)
            for kind,length in [('full',h),('interior',inner)]:
                data=evaluate(p,length,fs,result,cohort,kind)
                if cohort=='records+large':
                    print(p,kind,length,*data)
    for tag in ('dense','records+large'):
        for kind in ('full','interior'):
            pre=tag,kind
            print(pre,'tests/positive/repeats/forests:',*(result[pre,k] for k in
                 ('tests','positive','multigraph','forest_with_edges')))
            print('finite failures, raw/D=1,2,3:',result[pre,'edges_fail'],
                  *(result[pre,'core_fail',d] for d in (1,2,3)))


if __name__=='__main__':
    main()

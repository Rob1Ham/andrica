"""B1_38. Finite divisor-circuit and single-hit log mass certificates."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, isqrt, prod

from b1_31_visible_cofactor_rows import LARGE, RECORDS, S, lg, power, primes, segment

BOUND=Q(9,19)
CASES=(
    ('A',Q('.10'),[(Q('.11'),Q('.16')),(Q('.165'),Q('.22'))]),
    ('B',Q('.17'),[(Q('.077'),Q('.103')),(Q('.104'),Q('.127')),(Q('.130'),Q('.160'))]),
    ('C',Q('.252'),[(Q('.069'),Q('.073')),(Q('.083'),Q('.087')),
                    (Q('.103'),Q('.107')),(Q('.111'),Q('.127'))]),
)


def cutoff(p,x):
    return power(p,x.numerator,x.denominator)


def c(size):
    return (size-1)*(-1)**size


def validate_boxes(kappa,boxes):
    assert all(0<lo<hi for lo,hi in boxes)
    assert all(hi<lo for (_,hi),(lo,_) in zip(boxes,boxes[1:]))
    assert sum(lo for lo,hi in boxes[:-1])>kappa
    assert sum(hi for lo,hi in boxes)<BOUND
    n=len(boxes)
    for t in range(n-1):
        assert sum(comb(n-t,s-t)*c(s) for s in range(t,n+1))==0
    # A row fixing all but one divisor does detect the perturbation.
    assert c(n-1)+c(n)!=0


def vertices(qs):
    return {prod(v):len(v) for s in range(len(qs)+1) for v in combinations(qs,s)}


def mass(labels):
    low=sum(lg(r) for r in labels)
    return Q(low,S),Q(low+len(labels),S)


def gate(p,h,fs,tag,kappa,boxes):
    validate_boxes(kappa,boxes)
    K=cutoff(p,kappa)
    choices=[tuple(q for q in primes(cutoff(p,hi)) if q>cutoff(p,lo)) for lo,hi in boxes]
    tuples=list(product(*choices))
    columns=[(qs,vertices(qs)) for qs in tuples]
    wanted={1}
    for qs,V in columns:
        wanted.update(V)
        assert min(prod(qs)//q for q in qs)>K
        for k in range(1,K+1):
            assert sum(c(s) for d,s in V.items() if d%k==0)==0
    bins=defaultdict(list)
    for n,ff in enumerate(fs,p+1):
        for r in set(ff):
            d=n//r
            if d in wanted:
                bins[d].append(r)
    amounts={d:mass(bins[d]) for d in wanted}
    terminal_ok=2*amounts[1][0]>=h
    # Actual labels must occur just once in the entire window. At finite height
    # retain the stronger sufficient criterion r>H to match the paper family.
    bad=set()
    for d in wanted-{1}:
        lower,upper=amounts[d]
        assert 2*d*lower>=h or 2*d*upper<h
        if 2*d*upper<h or any(r<=h for r in bins[d]):
            bad.add(d)
    keep=[(qs,V) for qs,V in columns if terminal_ok and V.keys().isdisjoint(bad)]
    m=len(boxes)-1
    U=prod(max(Q(1),sum((Q(1,q) for q in box),Q(0))) for box in choices)
    alpha=1/(4*m*U)
    delta=Counter()
    for qs,V in keep:
        t=alpha*h/prod(qs)
        for d,s in V.items():
            delta[d]+=c(s)*t
    assert all(sum(v for d,v in delta.items() if d%k==0)==0 for k in range(1,K+1))
    assert all(2*abs(v)<=amounts[d][0] for d,v in delta.items())
    assert all(delta[q]==0 for box in choices for q in box)
    active={r for d,v in delta.items() if v for r in bins[d]}
    assert all(p//r+1==(p+h)//r for r in active)
    assert all(active.isdisjoint(ff) for ff in fs if len(ff)==2)
    # Within d, give each prime the multiplier 1+delta[d]/T_d; its total
    # log change is exactly delta[d] and each label belongs to one active bin.
    loss=-Q(delta[1])
    assert loss==alpha*h*sum((Q(1,prod(qs)) for qs,V in keep),Q(0))
    factor=loss/h
    print(tag,p,'K',K,'candidates passing',len(tuples),len(keep),'terminal>=H/2',terminal_ok,
          'loss/H',factor,'first',keep[0][0] if keep else '-',
          'bad indices',sorted(bad)[:10],flush=True)
    if tag=='C' and keep:
        qs,V=keep[0]
        print(' four-prime example at',p,'bins: (d,c[d],number of actual prime labels,first label)',
              [(d,c(s),len(bins[d]),min(bins[d])) for d,s in sorted(V.items())],flush=True)
    return len(tuples),len(keep),factor


def main():
    totals=Counter()
    for p in (*RECORDS,LARGE):
        fs=segment(p,1+isqrt(4*p))
        assert all(p%q for q in primes(isqrt(p)))
        for tag,kappa,boxes in CASES:
            n,passing,loss=gate(p,len(fs),fs,tag,kappa,boxes)
            for key,val in [('windows',1),('candidates',n),('passing',passing),
                            ('complete windows',bool(passing)),('empty boxes',not n)]:
                totals[tag,key]+=val
    # The large-dimensional test checks binomial coefficients without visiting
    # 2^33 cube vertices and explicitly verifies the absence of finite tuples.
    high=[(Q('.012815')+Q(4*i,10**8),Q('.012815')+Q(4*i+2,10**8)) for i in range(33)]
    validate_boxes(Q('.41'),high)
    assert high[-1][1]<Q(1,50) and LARGE<2**50
    print('symbolic .41: 33 coordinates, 32 allowed subset sizes, 0 finite tuples')
    high_jia=[(Q('.013531')+Q(2*i,10**8),Q('.013531')+Q(2*i+1,10**8)) for i in range(35)]
    validate_boxes(Q('.46'),high_jia)
    assert high_jia[-1][1]<Q(1,50) and LARGE<2**50
    print('symbolic .46: 35 coordinates, 34 allowed subset sizes, 0 finite tuples')
    assert [(totals[t,'candidates'],totals[t,'passing'],totals[t,'complete windows']) for t in 'ABC']==[
        (183,173,6),(15,12,3),(2,2,1)]
    print('totals',dict(totals))


if __name__=='__main__':
    main()

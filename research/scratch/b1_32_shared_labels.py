"""Exact one-shared-prime transfer optima for the nine prescribed starts."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache, cmp_to_key
from math import isqrt, prod
from typing import NamedTuple

from b1_23_richert_gate import RECORDS, SCALE, primes_to, root_floor
from b1_24_rough_gate import WEIGHT_SCALE, log_floor
from b1_25_transfer_gate import factor_interval, marked_weights


class LogMass(NamedTuple):
    labels: tuple
    factor: Q

    def scale(self,c):
        return LogMass(self.labels,self.factor*c)


@cache
def bounds(x):
    s = sum(log_floor(r) for r in x.labels)
    return x.factor*s/SCALE,x.factor*(s+len(x.labels))/SCALE


def compare(a,b):
    """Use unique prime products to resolve any overlapping log enclosures exactly."""
    l,u = bounds(a)
    x,y = bounds(b)
    if u<x:
        return -1
    if y<l:
        return 1
    c,d = (a.factor/b.factor).as_integer_ratio()
    left = prod(a.labels)**c
    right = prod(b.labels)**d
    return (left>right)-(left<right)


def ratio(a,b):
    l,u = bounds(a)
    x,y = bounds(b)
    return l/y,u/x


def show(iv):
    l,u = iv
    return f'[{(l*10**6).__floor__()},{(u*10**6).__ceil__()}]/10^6'


def setup(p,K):
    h = 1+isqrt(4*p)
    y = p+h
    z = root_floor(p,1,5)
    M = p//z
    fs = factor_interval(p,h)
    single = defaultdict(list)
    shared = defaultdict(list)
    for n,row in enumerate(fs,p+1):
        for r in set(row):
            j = n//r
            if j>M:
                continue
            if r>h and j<=K:
                single[j].append(r)
            elif r<=h:
                shared[r].append(j)
    for q,v in single.items():
        assert len(set(v))==len(v) and all(p//r+1==y//r==q for r in v)
    shared = {r:J for r,J in shared.items() if len(J)>=2}
    # A second traversal uses no site factorizations.
    direct = {r:range(p//r+1,min(M,y//r)+1) for r in primes_to(h)}
    assert {r:tuple(J) for r,J in direct.items() if len(J)>=2} == {
        r:tuple(J) for r,J in shared.items()}
    return h,z,M,fs,{j:tuple(v) for j,v in single.items()},shared


def column(J,K):
    a,b = J[0],J[-1]
    C = [0]+[b//k-(a-1)//k for k in range(1,K+1)]
    v = [0]*(K+1)
    for j in range(K,0,-1):
        v[j] = -C[j]-sum(v[2*j::j])
    assert all(C[k]+sum(v[k::k])==0 for k in range(1,K+1))
    return v


class Choice(NamedTuple):
    r: int
    v: tuple
    sign: int
    step: LogMass
    binding: int

    def deleted(self):
        return self.step.scale(abs(self.v[1]))


def choose(r,J,K,single):
    v = tuple(column(J,K))
    if v[1]==0:
        return None,'terminal coefficient zero'
    if any(v[j] and j not in single for j in range(1,K+1)):
        return None,'missing row'
    sign = -1 if v[1]>0 else 1
    choices = [(j,LogMass(single[j],Q(1,-sign*v[j]))) for j in range(1,K+1)
               if sign*v[j]<0]
    if sign<0:
        choices.append((0,LogMass((r,),Q(1))))
    binding,step = min(choices,key=cmp_to_key(lambda a,b: compare(a[1],b[1])))
    return Choice(r,v,sign,step,binding),'positive'


def weight_iv(r,j,c,single):
    if r==c.r:
        k = c.sign
        mass = (r,)
    elif j in single and r in single[j] and c.v[j]:
        k = c.sign*c.v[j]
        mass = single[j]
    else:
        return Q(1),Q(1)
    l,u = ratio(c.step,LogMass(mass,Q(1)))
    if k<0:
        l,u=u,l
    return max(0,1+k*l),max(0,1+k*u)


def marked_check(p,h,fs,c,single,J):
    """Give each occupied single-hit pool its proportional final multiplier."""
    K = len(c.v)-1
    semis = [ff for ff in fs if len(ff)==2]
    w = marked_weights(p,{q for q,r in semis},log_floor(p))
    rows = set(q for q,r in semis if q in w)
    assert all(r>q for q,r in semis if q in w)
    row_changed = [q for q in rows if (q in J)+(c.v[q] if q<=K else 0)!=0]
    partner, sites = 0,0
    lower = upper = symlo = symhi = Q(0)
    for q,r in semis:
        if q not in w:
            continue
        l,u = weight_iv(r,q,c,single)
        a,b = weight_iv(q,r,c,single)
        partner += (l,u)!=(1,1)
        sites += (l,u)!=(1,1) or (a,b)!=(1,1)
        lower += w[q][0]*l
        upper += w[q][1]*u
        symlo += w[q][0]*l*a
        symhi += w[q][1]*u*b
    normalizer = h*WEIGHT_SCALE
    return (len(row_changed),partner,sites,(lower/normalizer,upper/normalizer),
            (symlo/normalizer,symhi/normalizer))


def solve(p,K,tag):
    h,z,M,fs,single,shared = setup(p,K)
    terminal = LogMass(single[1],Q(1))
    counts = Counter()
    best = None
    tied = []
    full_stats = Counter()
    marked_range = []
    both_range = []
    records = []
    for r,J in sorted(shared.items()):
        c,why = choose(r,J,K,single)
        counts[why] += 1
        if not c:
            continue
        deleted = c.deleted()
        fulfilled = compare(deleted,terminal)
        assert fulfilled<=0
        if fulfilled==0:
            full_stats['count']+=1
            row,partner,sites,I,B = marked_check(p,h,fs,c,single,J)
            assert all(l>Q('.48') or u<=Q('.48') for l,u in (I,B))
            for key,ok in [('rows fixed',row==0),('partner fixed',partner==0),
                           ('all labels fixed at sites',sites==0),('partner above .48',I[0]>Q('.48')),
                           ('both above .48',B[0]>Q('.48'))]:
                full_stats[key]+=ok
            marked_range.append(I)
            both_range.append(B)
        rank = compare(deleted,best.deleted()) if best else 1
        if rank>=0:
            if rank>0:
                tied.clear()
                best=c
            tied.append(r)
        records.append(c)
    iv = ratio(best.deleted(),terminal) if best else (Q(0),Q(0))
    if best and compare(best.deleted(),terminal)==0:
        iv=(Q(1),Q(1))
    print(p,tag,'z K M',z,K,M,'labels',len(shared),'v1=0,missing,positive,full',
          counts['terminal coefficient zero'],counts['missing row'],counts['positive'],
          full_stats['count'],'max/terminal',show(iv),'maximizers',tied[:12],
          'total tied',len(tied))
    if marked_range:
        def span(intervals):
            return show((min(x for x,y in intervals),max(y for x,y in intervals)))
        print(' full Richert checks',dict(full_stats),'partner range',span(marked_range),
              'two-label range',span(both_range))
    if best and (0<iv[0]<1 or p in (7,23)):
        print(' optimal column',best.r,'hits',shared[best.r][0],shared[best.r][-1],
              'nonzero v',[(j,x) for j,x in enumerate(best.v) if x][:28],
              'sign',best.sign,'binding',best.binding,'binding labels',
              ((best.r,) if best.binding==0 else single[best.binding])[:16],
              'step',show(bounds(best.step)))
    return counts,full_stats,records


def disjoint_witness(p,labels):
    """Combine three directly observed columns with disjoint nonterminal debts."""
    K = root_floor(p,1,4)
    h,z,M,fs,single,shared = setup(p,K)
    T = LogMass(single[1],Q(1))
    slots = (2,4,6)
    for r,j in zip(labels,slots):
        c,why = choose(r,shared[r],K,single)
        assert why=='positive' and c.sign==1
        assert [(k,v) for k,v in enumerate(c.v) if v]==[(1,-1),(j,-1)]
        assert c.binding==j
    all_sources = tuple(r for j in slots for r in single[j])
    resources = LogMass(all_sources,Q(1))
    assert compare(T,resources)<0
    kl,ku = ratio(T,resources)
    assert 0<kl<ku<1
    multipliers = {}
    for j,r in zip(slots,labels):
        lo,hi = ratio(LogMass(single[j],Q(1)),LogMass((r,),Q(1)))
        multipliers[r] = 1+kl*lo,1+ku*hi
        for q in single[j]:
            multipliers[q] = 1-ku,1-kl
    for q in single[1]:
        multipliers[q] = (Q(0),Q(0))
    # For a larger k the loss columns 1,2,4,6 vanish, while all gains are positive.
    first_exposed = next(k for k in range(K+1,(p+h)//h+1)
                         if any(j%k==0 for r in labels for j in shared[r]))
    semis = [f for f in fs if len(f)==2]
    w = marked_weights(p,{q for q,r in semis},log_floor(p))
    raw = [Q(0)]*4
    changed_q = set()
    for q,r in semis:
        if q not in w:
            continue
        l,u = multipliers.get(r,(Q(1),Q(1)))
        a,b = multipliers.get(q,(Q(1),Q(1)))
        if (l,u)!=(1,1):
            changed_q.add(q)
        for i,v in enumerate((w[q][0]*l,w[q][1]*u,w[q][0]*l*a,w[q][1]*u*b)):
            raw[i] += v/(h*WEIGHT_SCALE)
    assert min(raw[0],raw[2])>Q('.48')
    print('three-label witness',p,'r',labels,'C2+C4+C6/T',show(ratio(resources,T)),
          'fraction of each source used',show((kl,ku)),'K plus first detecting row',K,first_exposed,
          'changed marked cofactor rows',sorted(changed_q),'one-partner W/N',show(raw[:2]),
          'two-factor W/N',show(raw[2:]),'peak multiplier',
          show(tuple(max(v[i] for v in multipliers.values()) for i in (0,1))))


if __name__=='__main__':
    for p in RECORDS:
        h=1+isqrt(4*p)
        assert all(p%q for q in primes_to(isqrt(p)))
        for tag,K in [('quarter',root_floor(p,1,4)),('boundary',(p+h)//h)]:
            solve(p,K,tag)
    disjoint_witness(31397,(163,193,311))
    disjoint_witness(370261,(811,677,1049))

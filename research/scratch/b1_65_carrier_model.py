"""B1_65. Arithmetic-support model for factored rectangular distribution tests.

Run python3 -B research/scratch/b1_65_carrier_model.py [--details]. Separate
weights are constructed at each (p,h); no compatibility of overlapping windows
is assumed. All thresholds, feasible coefficients and row audits use rationals
or outward enclosures for logarithms. Equalities in the model hold by solving
linear equations with the true real coefficients, not numerical rounding.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import isqrt

from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import LARGE, RECORDS, S, lg
from b1_42_reciprocal_sample import mangoldt_sieve
from b1_55_pair_debit import G, add, flip, overlap, site
from b1_62_quarter_divisors import integer_root, low_prime

CLASSES=('marked_semi','unmarked_semi','unmarked_quartet')
ZERO=(F(0),F(0))
COVER=F(255,100)
Z_GOAL=F(26,100)
R_MIN=F(324,100)


def box(a):
    return F(a),F(a)


def sub(a,b):
    return add(a,flip(b))


def mul(a,b):
    vals=[x*y for x in a for y in b]
    return min(vals),max(vals)


def div(a,b):
    assert b[0]*b[1]>0
    return mul(a,(1/b[1],1/b[0]))


def positive(a):
    if a[0]>0:
        return True
    assert a[1]<=0
    return False


def short(a):
    return round(float((a[0]+a[1])/2),9)


def bounds(a, digits=8):
    scale=10**digits
    return (float(F((a[0]*scale).__floor__(),scale)),
            float(F((a[1]*scale).__ceil__(),scale)))


def reservoir(p,h,factors,carriers,mark,top):
    count=Counter()
    z_raw={c:(0,0) for c in CLASSES}
    mark_weight=(0,0)
    dmax=0
    for i,fs in enumerate(factors[:h],1):
        n=p+i
        distinct=set(fs)
        mult=len(distinct&carriers)
        dmax=max(dmax,mult)
        count['dust_units']+=mult
        count['dust_sites']+=int(mult>0)
        rank=len(fs)
        if fs[0]**6<=p or len(distinct)!=rank:
            continue
        assert mult==0
        count['rough']+=1
        c=None
        if rank==2 and fs[0]<=mark:
            c='marked_semi'
            assert fs[1]>top
        elif rank==2:
            c='unmarked_semi'
        elif rank==4 and fs[0]>mark:
            c='unmarked_quartet'
        if c is None:
            continue
        # All monitoring rows have both a prime q in this first band and a
        # prime b in the second band. The two conditions cannot both hold.
        has_q=any(q<=mark for q in fs)
        has_b=any(mark<b<=top for b in fs)
        assert not (has_q and has_b)
        count[c]+=1
        z_raw[c]=add(z_raw[c],site(n,fs,False)[0]['credit_deleted'])
        if c=='marked_semi':
            mark_weight=add(mark_weight,low_prime(fs[0],n))
    average_z={c:tuple(F(x,G*count[c]) for x in z_raw[c]) for c in CLASSES if count[c]}
    average_w=tuple(F(x,G*count[CLASSES[0]]) for x in mark_weight) if count[CLASSES[0]] else None
    return count,average_z,average_w,dmax


def solve(count,z,w,N,target):
    """Unknown masses are normalized by N. Return status and per-site weights."""
    a,b,c=CLASSES
    need=sub(target,box(COVER))
    if need[1]<0:
        return 'target below 2.55',None
    assert need[0]>0
    if not count[a]:
        return 'marked semis absent',None
    x=div(need,w)
    rest=sub(target,x)
    if not positive(rest):
        return 'remaining mass nonpositive',None
    residual=sub(box(Z_GOAL),mul(z[a],x))
    available=[i for i in (b,c) if count[i]]
    if len(available)<2:
        if not available:
            return 'both unmarked classes absent',None
        sole=available[0]
        possible=mul(z[sole],rest)
        assert not overlap(residual,possible),('singular but not ruled out',sole,residual,possible)
        return ('unmarked quartets absent' if sole==b else 'unmarked semis absent'),None
    # Solve y+v=rest and z[b]*y+z[c]*v=residual.
    y=div(sub(residual,mul(z[c],rest)),sub(z[b],z[c]))
    v=sub(rest,y)
    if not positive(y) or not positive(v):
        return 'negative solution',None
    masses=dict(zip(CLASSES,(x,y,v)))
    assert overlap(add(add(x,y),v),target)
    assert overlap(sub(mul(x,w),target),box(-COVER))
    assert overlap(add(add(mul(x,z[a]),mul(y,z[b])),mul(v,z[c])),box(Z_GOAL))
    weights={k:div(mul(N,masses[k]),box(count[k])) for k in CLASSES}
    assert all(iv[0]>0 and iv[1]-iv[0]<F(1,10**12) for iv in weights.values())
    return 'feasible',weights


def masks(q,b,split):
    return {'all':1, 'core':int(b<=split), 'extension':int(b>split),
            'residue':int(q%4==1 and b%3==2),
            'signed':(1 if q%4==1 else -1)*(1 if b%3==1 else -1)}


def holdout_rows(p,h,fac,carriers,mass,flags):
    """Count site incidence independently by enumeration and by CRT floors."""
    z=integer_root(p,6)
    v=integer_root(p**19,100)
    top=integer_root(p**39,100)
    split=integer_root(p**3,8)
    assert integer_root(p,100)==1  # only e=1 is in the p^.01 range here
    qs=[q for q in range(z+1,v+1) if flags[q]]
    bs=[b for b in range(v+1,top+1) if flags[b]]
    observed=Counter()
    raw=Counter()
    expected=Counter()
    dust_floor=Counter()
    row_count=Counter()
    seen=Counter()
    for i,fs in enumerate(fac[:h],1):
        ds=set(fs)
        mult=len(ds&carriers)
        qlabels=[x for x in ds if z<x<=v]
        blabels=[x for x in ds if v<x<=top]
        for q in qlabels:
            for b in blabels:
                n=p+i
                assert n%(q*b)==0
                if flags[n//(q*b)]:
                    seen['prime_c']+=1
                    assert mult==0
                for k,w in masks(q,b,split).items():
                    observed[k]+=w*mult
                    raw[k]+=w
    for q in qs:
        for b in bs:
            d=q*b
            base=F(h,d)
            hits=sum((p+h)//(d*r)-p//(d*r) for r in carriers)
            assert all(d%r for r in carriers)
            for k,w in masks(q,b,split).items():
                row_count[k]+=int(w!=0)
                expected[k]+=w*base
                dust_floor[k]+=w*hits
    assert observed==dust_floor
    row_output={}
    for k in expected:
        dust=F(observed[k])/mass
        err=(dust-expected[k])*F(lg(p),h*S)
        row_output[k]=(row_count[k],raw[k],round(float(dust),8),round(float(expected[k]),8),
                       round(float(err),8))
    print('9bn masks rows, signed raw integer count, dust, sum h/qb, difference/N (rounded)',h,
          row_output,'genuine triples with model mass 0',seen['prime_c'])


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--details',action='store_true')
    show=parser.parse_args().details
    flags,_=mangoldt_sieve(10_000_000)
    sample={flags.find(b'\x01',10**d+9*i*10**d//32) for d in range(3,7) for i in range(32)}
    sample.add(flags.rfind(b'\x01',0,10_000_001))
    groups={'records':set(RECORDS),'distributed':sample,'large':{10_000_019,1_300_000_003,LARGE}}
    groups['all']=set.union(*groups.values())
    assert len(groups['all'])==141
    statuses=defaultdict(Counter)
    missing=defaultdict(Counter)
    maxima=defaultdict(lambda:defaultdict(lambda:(F(0),0)))
    for p in sorted(groups['all']):
        H=1+isqrt(4*p)
        fac=factor_interval(p,H)
        short_h=next(i for i,fs in enumerate(fac) if len(fs)==1)
        mark=integer_root(p**19,100)
        top=integer_root(p**39,100)
        # r<=4 p^(2/125) iff r^125<=4^125 p^2. Both endpoint tests exact.
        upper=min(integer_root(4**125*p*p,125),integer_root(p,6))
        carriers={r for r in range(2,upper+1) if flags[r] and r**250>p**3}
        mass=sum((F(1,r) for r in carriers),F(0))
        for kind,h in [('full',H),('gap',short_h)]:
            N=(F(h*S,lg(p)+1),F(h*S,lg(p)))
            ct,z,w,dmax=reservoir(p,h,fac,carriers,mark,top)
            genuine=div(box(ct['rough']),N)
            raised=tuple(max(x,R_MIN) for x in genuine)
            strict=positive(sub(genuine,box(F(3237,1000))))
            for c in CLASSES:
                missing[kind][c]+=int(not ct[c])
            for scheme,target in [('genuine',genuine),('raised',raised)]:
                status,weights=solve(ct,z,w,N,target) if mass else ('no dust primes',None)
                dust_peak=F(dmax)/mass if mass else F(0)
                for panel,ps in groups.items():
                    if p not in ps:
                        continue
                    key=panel,kind,scheme
                    statuses[key][status]+=1
                    if status=='feasible':
                        statuses[key]['feasible with genuine rough >=3.237']+=int(strict)
                        statuses[key]['feasible with raised scalar >=3.237']+=int(positive(sub(target,box(F(3237,1000)))))
                        for label,hi in [(c,weights[c][1]) for c in CLASSES]+[('dust',dust_peak)]:
                            maxima[key][label]=max(maxima[key][label],(hi,p))
                if show or p in groups['large']|groups['records']:
                    print('case',p,kind,scheme,status,'h',h,'R/N',short(genuine),
                          'target',short(target),'carriers',sorted(carriers),'L',mass,
                          'reservoir counts',[ct[c] for c in CLASSES],'weight intervals',
                          {k:bounds(iv) for k,iv in weights.items()} if weights else {},
                          'dust max',dust_peak,'unrestricted mass/H',
                          short(div(add(box(F(ct['dust_units'])/mass),mul(N,target)),box(h))) if weights else None)
            if p==LARGE:
                holdout_rows(p,h,fac,carriers,mass,flags)
    assert Z_GOAL+COVER==F(281,100) and F(2796,1000)<Z_GOAL+COVER<F(2826,1000)
    for key,counts in sorted(statuses.items()):
        print('summary',key,dict(counts),'feasible site weight upper bounds and locations',
              {c:(F(hi).__ceil__(),round(float(hi),8),p) for c,(hi,p) in maxima[key].items()})
    print('Absent reservoirs (including starts skipped for dust)',dict(missing))
    print('All feasible models: P=W42=T=0, Z/N=.260, low/N=-2.55, J/N=(J+T)/N=2.81.')


if __name__=='__main__':
    main()

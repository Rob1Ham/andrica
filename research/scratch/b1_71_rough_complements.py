"""B1_71. Complementary divisors with and without a small prime factor.

Run python3 -B research/scratch/b1_71_rough_complements.py [--failures].
Smooth here means "divisible by at least one prime <=y"; no condition is
placed on the other factors. The harmonic trials use actual h/log(p), all
genuine prime powers d>D, and j>=2. The j=1 and K terms are separate.
"""
from argparse import ArgumentParser
from collections import Counter,defaultdict
from fractions import Fraction as F
from math import isqrt

from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import LARGE,RECORDS,S,harmonic,lg
from b1_42_reciprocal_sample import mangoldt_sieve
from b1_55_pair_debit import G,add,flip,overlap
from b1_62_quarter_divisors import integer_root
from b1_64_triple_rows import credit_box,norm_logs
from b1_68_partner_powers import LIMIT,actual_weight,at_most,start as previous,times_ratio
from b1_69_complementary_rows import Q,normalize

YS=(2,5,13,31)
CUTOFFS=(2,3,5,7,11,13,17,19,23,29,31)
REGIONS=('wide_D','narrow_D')
ZERO=(0,0)
TINY=F(1,10**6)


def sub(a,b):
    return add(a,flip(b))


def tier(x):
    first=next((l for l in CUTOFFS if x%l==0),32)
    return next((i for i,y in enumerate(YS) if first<=y),len(YS))


def harmonic_table(indices):
    """All four prefix sums at actual endpoints, by least small prime."""
    limits=sorted(indices)
    if not limits:
        return {}
    top=limits[-1]
    labels=bytearray([len(YS)])*(top+1)
    for l in reversed(CUTOFFS):
        if l<=top:
            labels[l::l]=bytes([tier(l)])*(top//l)
    counts=[0]*5
    floors=[0]*5
    table={}
    last=1
    for J in limits:
        for j in range(last+1,J+1):
            i=labels[j]
            floors[i]+=Q//j
            counts[i]+=1
        table[J]=[(sum(floors[:i+1]),sum(floors[:i+1])+sum(counts[:i+1])) for i in range(4)]
        table[J].append((sum(floors),sum(floors)+sum(counts)))
        # Distinct determination by the geometric progressions of even labels.
        H=harmonic(J//2)
        assert overlap(table[J][0],(Q*H[0]/2,Q*H[1]/2))
        assert sum(counts)==J-1
        last=J
    return table


def one_start(p,flags,higher):
    H=1+isqrt(4*p)
    factors=factor_interval(p,H)
    gap=next(i for i,fs in enumerate(factors) if len(fs)==1)
    widths={'full':H,'gap':gap}
    sixth=integer_root(p,6)
    v=integer_root(p**19,100)
    top=integer_root(p**39,100)
    cut=integer_root(p**23,100)
    thin=integer_root(p,50)
    assert integer_root(p,10000)==1
    qs=[q for q in range(sixth+1,v+1) if flags[q]]
    bs=[b for b in range(v+1,top+1) if flags[b]]
    rows=[(q,b,v if b<=cut else thin,'wide_D' if b<=cut else 'narrow_D') for q in qs for b in bs]
    HT=harmonic_table({p//(q*b*D) for q,b,D,_ in rows})
    small={}
    logref={}
    for D in (thin,v):
        small[D]=[(d,d if flags[d] else higher[d]) for d in range(2,D+1) if flags[d] or d in higher]
        logref[D]=(sum(lg(a)//d for d,a in small[D]),sum(-(-(lg(a)+1)//d) for d,a in small[D]))
    raw=defaultdict(lambda:defaultdict(lambda:ZERO))
    counts=defaultdict(Counter)
    individual=defaultdict(list)
    for q,b,D,region in rows:
        row_error=defaultdict(lambda:ZERO)
        qb=q*b
        J=p//(qb*D)
        assert D*H<=p and J>=2
        t,s,C=norm_logs(p,q,b)
        A0=credit_box(t,s)
        ht=HT[J]
        for kind,h in widths.items():
            key=kind,region
            ah=A0[0]*h,A0[1]*h
            denom=(qb*C[0]*Q,qb*C[1]*Q)
            for iy,y in enumerate(YS):
                hr=ht[iy]
                ref=times_ratio(ah,(S*hr[0],S*hr[1]),*denom)
                raw[key]['ref',y]=add(raw[key]['ref',y],ref)
                if p==LARGE:
                    row_error[kind,y]=flip(ref)
            ht_all=ht[-1]
            raw[key]['ref_all']=add(raw[key]['ref_all'],times_ratio(ah,(S*ht_all[0],S*ht_all[1]),*denom))
            # Frozen RHS for 2|j: replacing c by 2u leaves log(c/2) and
            # no unit subtraction because all u>=1 are included.
            rhs=(C[0]-lg(2)-1-logref[D][1], C[1]-lg(2)-logref[D][0])
            even_ref=times_ratio(ah,rhs,2*qb*C[0],2*qb*C[1])
            raw[key]['even_div_ref']=add(raw[key]['even_div_ref'],even_ref)
            counts[key]['rows']+=1
        for c in range(p//qb+1,(p+H)//qb+1):
            if flags[c]:
                continue
            n=qb*c
            fs=factors[n-p-1].copy()
            fs.remove(q)
            fs.remove(b)
            smooth_c=tier(c)
            _,w=actual_weight(n,q,b,c)
            even_labels=Counter()
            kinds=('full','gap') if n<=p+gap else ('full',)
            for a,e in Counter(fs).items():
                d=1
                for exp in range(1,e+1):
                    d*=a
                    if d<=D:
                        continue
                    j=c//d
                    assert j<=J and j*d==c
                    amount=times_ratio(w,(lg(a),lg(a)+1),S,S)
                    if j==1:
                        assert c in higher
                        for kind in kinds:
                            key=kind,region
                            raw[key]['self']=add(raw[key]['self'],amount)
                        continue
                    smooth_j=tier(j)
                    assert smooth_c<=smooth_j
                    if j%2==0:
                        even_labels[a]+=1
                    for kind in kinds:
                        key=kind,region
                        raw[key]['proper']=add(raw[key]['proper'],amount)
                        counts[key]['proper']+=1
                        for iy,y in enumerate(YS):
                            if smooth_j<=iy:
                                raw[key]['actual',y]=add(raw[key]['actual',y],amount)
                                counts[key]['smooth',y]+=1
                                if p==LARGE:
                                    row_error[kind,y]=add(row_error[kind,y],amount)
                            elif smooth_c<=iy:
                                # Replacing the test on j by one on c introduces this
                                # prime-power divisor, whose base must be <=y.
                                assert a<=y and all(j%l for l in CUTOFFS if l<=y)
                                label='shared_prime' if exp==1 else 'shared_power'
                                raw[key][label,y]=add(raw[key][label,y],amount)
                                counts[key][label,y]+=1
            if c%2==0:
                fs.remove(2)
                sm=Counter(a for d,a in small[D] if (c//2)%d==0)
                assert sm+even_labels==Counter(fs)
                for kind in kinds:
                    counts[kind,region]['even_identity']+=1
            else:
                assert not even_labels
        if p==LARGE:
            for (kind,y),(a,bound) in row_error.items():
                absolute=(max(0,a,-bound),max(-a,bound))
                individual[kind,y].append((absolute,q,b))
    older,_,_,_=previous(p,flags,higher)
    results={}
    for kind,h in widths.items():
        raw[kind,'all']=defaultdict(lambda:ZERO)
        for region in REGIONS:
            for k,iv in raw[kind,region].items():
                raw[kind,'all'][k]=add(raw[kind,'all'][k],iv)
        counts[kind,'all']=counts[kind,REGIONS[0]]+counts[kind,REGIONS[1]]
        for region in (*REGIONS,'all'):
            key=kind,region
            old=older[key]
            vals=raw[key]
            u=normalize(add(vals['proper'],vals['self']),p,h)
            assert overlap(u,old['U']) and overlap(normalize(vals['self'],p,h),old['self_power'])
            all_ref=normalize(vals['ref_all'],p,h)
            K=sub(all_ref,old['S0'])
            for y in YS:
                sm=normalize(vals['actual',y],p,h)
                ref=normalize(vals['ref',y],p,h)
                rough=normalize(sub(vals['proper'],vals['actual',y]),p,h)
                rough_ref=sub(all_ref,ref)
                Es,Er=sub(sm,ref),sub(rough,rough_ref)
                self_mass=old['self_power']
                joint=add(add(Es,Er),add(self_mass,K))
                assert overlap(joint,old['upper_error'])
                if y==2:
                    alt=normalize(vals['even_div_ref'],p,h)
                    even_actual_error=sub(sm,alt)
                    even_correction=sub(ref,alt)
                    assert overlap(Es,sub(even_actual_error,even_correction))
                data={'smooth':sm,'smooth_ref':ref,'rough':rough,'rough_ref':rough_ref,
                      'smooth_error':Es,'rough_error':Er,'K':K,'self':self_mass,'joint':joint,
                      'remaining':add(Er,add(K,self_mass)),
                      'shared_prime':normalize(vals['shared_prime',y],p,h),
                      'shared_power':normalize(vals['shared_power',y],p,h)}
                if y==2:
                    data.update(even_div_error=even_actual_error,even_harmonic_correction=even_correction)
                assert all(b-a<F(1,10**15) for a,b in data.values())
                results[kind,region,y]=data
    if p==LARGE:
        for (kind,y),observed in individual.items():
            peak,q,b=max(observed,key=lambda x:x[0][0])
            assert all((r,s)==(q,b) or v[1]<peak[0] for v,r,s in observed)
            total=(sum(v[0] for v,_,_ in observed),sum(v[1] for v,_,_ in observed))
            print('holdout absolute row errors',kind,y,'peak (q,b)',(q,b),
                  'max/N',round(float(normalize(peak,p,widths[kind])[1]),10),
                  'sum/N',round(float(normalize(total,p,widths[kind])[1]),10))
    return results,counts,widths


def absolute_pass(v,t):
    return at_most(v,t) and at_most(flip(v),t)


def main():
    opts=ArgumentParser(description=__doc__)
    opts.add_argument('--failures',action='store_true')
    show=opts.parse_args().failures
    flags,higher=mangoldt_sieve(10_000_000)
    sample={flags.find(b'\x01',10**d+9*i*10**d//32) for d in range(3,7) for i in range(32)}
    sample.add(flags.rfind(b'\x01',0,10_000_001))
    groups={'records':set(RECORDS),'distributed':sample,'large':{10_000_019,1_300_000_003,LARGE}}
    groups['all']=set.union(*groups.values())
    assert len(groups['all'])==141
    totals=defaultdict(Counter)
    means=defaultdict(lambda:defaultdict(lambda:ZERO))
    bad=defaultdict(list)
    for p in sorted(groups['all']):
        results,counts,widths=one_start(p,flags,higher)
        for (kind,region,y),v in results.items():
            c=counts[kind,region]
            trials={'joint':at_most(v['joint'],LIMIT),'smooth_upper':at_most(v['smooth_error'],LIMIT),
                    'smooth_abs':absolute_pass(v['smooth_error'],LIMIT),
                    'smooth_tiny_upper':at_most(v['smooth_error'],TINY),
                    'smooth_tiny_abs':absolute_pass(v['smooth_error'],TINY),
                    'rough_upper':at_most(v['rough_error'],LIMIT),
                    'remaining':at_most(v['remaining'],LIMIT)}
            if y==2:
                trials['even_div_abs']=absolute_pass(v['even_div_error'],LIMIT)
                trials['even_div_tiny_abs']=absolute_pass(v['even_div_error'],TINY)
            for panel,ps in groups.items():
                if p not in ps:
                    continue
                key=panel,kind,region,y
                ct=totals[key]
                ct.update(windows=1,rows=c['rows'],rowless=int(not c['rows']),proper=c['proper'],
                          even_checks=c['even_identity'],smooth_count=c['smooth',y],
                          shared_prime_count=c['shared_prime',y],shared_power_count=c['shared_power',y])
                ct.update({'pass_'+k:int(ok) for k,ok in trials.items()})
                for name,iv in v.items():
                    means[key][name]=add(means[key][name],iv)
            if show and region=='all':
                for name,ok in trials.items():
                    if not ok:
                        bad[kind,y,name].append(p)
            if (p==LARGE or p in RECORDS) and (region=='all' or p==LARGE):
                print('case',p,kind,region,y,'h',widths[kind],
                      {name:round(float((a+b)/2),10) for name,(a,b) in v.items()})
    for key,ct in sorted(totals.items()):
        if key[0]!='all' and key[2]!='all':
            continue
        print('summary',key,dict(ct),'means',{n:round(float((a+b)/(2*ct['windows'])),10)
                                               for n,(a,b) in means[key].items()})
    if show:
        for key,ps in sorted(bad.items()):
            print('failed',key,ps)
    print('Counts exact; all normalized enclosures narrower than 1e-15. floor(p^.0001)=1 throughout.')


if __name__=='__main__':
    main()

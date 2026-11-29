"""B1_69. Complementary indices j=c/d for the B1_68 composite sum.

Run python3 -B research/scratch/b1_69_complementary_rows.py [--failures].
Rows include every genuine prime-power divisor d>D of a composite partner.
The conditional references use exactly j<=floor(p/(qbD)). A distinct signed
term K reconciles their sum with S0; j=1 is composite prime powers only.
All inequality decisions use outward rational enclosures.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import isqrt

from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import LARGE,RECORDS,S,lg
from b1_42_reciprocal_sample import mangoldt_sieve
from b1_55_pair_debit import G,add,flip,overlap
from b1_62_quarter_divisors import integer_root
from b1_64_triple_rows import ceildiv,credit_box,norm_logs
from b1_68_partner_powers import (LIMIT,actual_weight,at_most,start as reference,times_ratio)

ZERO=(0,0)
Q=10**27
BANDS=('2','3..7','8..31','32+')
LOW=(2,3,8,32)
HIGH=(2,7,31,None)
COMPONENTS=(*BANDS,'self','K')


def harmonic_lookup(indices):
    """H_n on selected endpoints. Accumulate floor(Q/j), keeping its error."""
    indices=set(indices)|{0,1,2,7,31}
    table={}
    total=previous=0
    for n in sorted(indices):
        total+=sum(Q//j for j in range(previous+1,n+1))
        if n<=31:
            exact=sum((F(1,j) for j in range(1,n+1)),F(0))*Q
            table[n]=exact.__floor__(),exact.__ceil__()
        else:
            table[n]=total,total+n
        previous=n
    return table


def sub(x,y):
    return add(x,flip(y))


def band(j):
    if j==1:
        return 'self'
    if j==2:
        return '2'
    if j<=7:
        return '3..7'
    if j<=31:
        return '8..31'
    return '32+'


def normalize(iv,p,h):
    vals=[x*y for x in iv for y in (lg(p),lg(p)+1)]
    return F(min(vals),h*G*S),F(max(vals),h*G*S)


def one_start(p,flags,higher):
    H=1+isqrt(4*p)
    fs=factor_interval(p,H)
    gap=next(i for i,f in enumerate(fs) if len(f)==1)
    widths={'full':H,'gap':gap}
    z=integer_root(p,6)
    v=integer_root(p**19,100)
    top=integer_root(p**39,100)
    split=integer_root(p**23,100)
    thin=integer_root(p,50)
    qs=[q for q in range(z+1,v+1) if flags[q]]
    bs=[b for b in range(v+1,top+1) if flags[b]]
    rows=[(q,b,v if b<=split else thin) for q in qs for b in bs]
    endpoints={p//(q*b*D) for q,b,D in rows}
    endpoints.update((p+h)//(q*b*(D+1)) for q,b,D in rows for h in widths.values())
    harmonic=harmonic_lookup(endpoints)
    mangoldt={}
    for D in {v,thin}:
        bases=[(a,a if flags[a] else higher[a]) for a in range(2,D+1) if flags[a] or a in higher]
        mangoldt[D]=(sum(lg(r)//a for a,r in bases),sum(ceildiv(lg(r)+1,a) for a,r in bases))
    counts=defaultdict(Counter)
    sums=defaultdict(lambda:defaultdict(lambda:ZERO))
    for q,b,D in rows:
        qb=q*b
        J=p//(qb*D)
        assert D*H<=p and p%qb!=0
        assert J>=2
        t,s,C=norm_logs(p,q,b)
        A0=credit_box(t,s)
        lookup=harmonic[J]
        for kind,h in widths.items():
            counts[kind]['rows']+=1
            ah=(A0[0]*h,A0[1]*h)
            denom=(qb*C[0]*Q,qb*C[1]*Q)
            refparts=ZERO
            for name,a,bmax in zip(BANDS,LOW,HIGH):
                end=J if bmax is None else min(bmax,J)
                R=ZERO
                if end>=a:
                    hr=sub(harmonic[end],harmonic[a-1])
                    R=times_ratio(ah,(S*hr[0],S*hr[1]),*denom)
                sums[kind]['ref_'+name]=add(sums[kind]['ref_'+name],R)
                refparts=add(refparts,R)
            direct=times_ratio(ah,(S*(lookup[0]-Q),S*(lookup[1]-Q)),*denom)
            assert overlap(refparts,direct)
            # Positive reference placed on j beyond the largest integer it can
            # attain, because the first permissible divisor satisfies d>=D+1.
            last_possible=(p+h)//(qb*(D+1))
            assert 1<=last_possible<=J
            if last_possible<J:
                unused=sub(lookup,harmonic[last_possible])
                qtail=times_ratio(ah,(S*unused[0],S*unused[1]),*denom)
                sums[kind]['empty_tail']=add(sums[kind]['empty_tail'],qtail)
            # K = h/(qb)*w0*[H_J-C+sum_{a<=D} Lambda(a)/a].
            bracket=(S*lookup[0]-Q*C[1]+Q*mangoldt[D][0],
                     S*lookup[1]-Q*C[0]+Q*mangoldt[D][1])
            kval=times_ratio(ah,bracket,*denom)
            sums[kind]['K_direct']=add(sums[kind]['K_direct'],kval)
        for c in range(p//qb+1,(p+H)//qb+1):
            if flags[c]:
                continue
            n=qb*c
            factors=fs[n-p-1].copy()
            factors.remove(q)
            factors.remove(b)
            _,w=actual_weight(n,q,b,c)
            for a,multiplicity in Counter(factors).items():
                d=1
                for e in range(1,multiplicity+1):
                    d*=a
                    if d<D:
                        continue
                    value=times_ratio(w,(lg(a),lg(a)+1),S,S)
                    if d==D:
                        name='excluded_equal_D'
                    else:
                        j=c//d
                        assert c==d*j and 1<=j<=J
                        name=band(j)
                        assert name!='self' or (c in higher and higher[c]==a)
                    for kind in (('full','gap') if n<=p+gap else ('full',)):
                        counts[kind][name]+=1
                        sums[kind][name]=add(sums[kind][name],value)
                        if e>1 and d>D:
                            counts[kind]['higher_'+name]+=1
                            sums[kind]['higher_'+name]=add(sums[kind]['higher_'+name],value)
    # Reconcile every interval with the separate direct divisor implementation.
    previous,_,_,_=reference(p,flags,higher)
    output={}
    for kind,h in widths.items():
        old=previous[kind,'all']
        actual={k:normalize(sums[kind][k],p,h) for k in ('self',*BANDS)}
        refs={k:normalize(sums[kind]['ref_'+k],p,h) for k in BANDS}
        excess={k:sub(actual[k],refs[k]) for k in BANDS}
        excess['self']=actual['self']
        assert overlap(actual['self'],old['self_power'])
        U=total_ref=ZERO
        for name,val in actual.items():
            U=add(U,val)
            if name!='self':
                total_ref=add(total_ref,refs[name])
        assert overlap(U,old['U'])
        excess['K']=sub(total_ref,old['S0'])
        assert overlap(excess['K'],normalize(sums[kind]['K_direct'],p,h))
        joint=ZERO
        for key in COMPONENTS:
            joint=add(joint,excess[key])
        assert overlap(joint,old['upper_error'])
        obs={'excess':excess,'actual':actual,'ref':refs,'joint':joint,'harmonic_ref':total_ref,
             'S0':old['S0'],'U':U,'equal_D':normalize(sums[kind]['excluded_equal_D'],p,h),
             'empty_tail':normalize(sums[kind]['empty_tail'],p,h)}
        assert all(b-a<F(1,10**15) for a,b in [joint,*excess.values(),*actual.values(),*refs.values()])
        output[kind]=h,counts[kind],obs
    return output


def positive(iv):
    if iv[0]>0:
        return True
    assert iv[1]<=0
    return False


def largest(excess,names):
    if all(not positive(excess[k]) for k in names):
        return 'none_positive'
    winners=[k for k in names if all(r==k or excess[k][0]>excess[r][1] for r in names)]
    assert len(winners)==1,(names,excess)
    return winners[0]


def display(iv):
    return round(float((iv[0]+iv[1])/2),10)


def main():
    opt=ArgumentParser(description=__doc__)
    opt.add_argument('--failures',action='store_true')
    show=opt.parse_args().failures
    flags,higher=mangoldt_sieve(10_000_000)
    sample={flags.find(b'\x01',10**d+9*i*10**d//32) for d in range(3,7) for i in range(32)}
    sample.add(flags.rfind(b'\x01',0,10_000_001))
    groups={'records':set(RECORDS),'distributed':sample,'large':{10_000_019,1_300_000_003,LARGE}}
    groups['all']=set.union(*groups.values())
    assert len(groups['all'])==141
    ct=defaultdict(Counter)
    winners=defaultdict(Counter)
    sums=defaultdict(lambda:defaultdict(lambda:ZERO))
    for p in sorted(groups['all']):
        for kind,(h,counts,o) in one_start(p,flags,higher).items():
            ex=o['excess']
            failed=not at_most(o['joint'],LIMIT)
            if failed:
                band_winner=largest(ex,BANDS)
                combined_winner=largest(ex,COMPONENTS)
            for panel,starts in groups.items():
                if p not in starts:
                    continue
                key=panel,kind
                ct[key].update(counts)
                ct[key].update(windows=1,failed=int(failed),rowless=int(not counts['rows']))
                if failed:
                    winners[key,'largest proper band'][band_winner]+=1
                    winners[key,'largest including K and self'][combined_winner]+=1
                for k,v in ex.items():
                    ct[key]['pass_'+k]+=int(at_most(v,LIMIT))
                    sums[key,'all'][k]=add(sums[key,'all'][k],v)
                    if failed:
                        sums[key,'failed'][k]=add(sums[key,'failed'][k],v)
                        ct[key]['positive_at_fail_'+k]+=int(positive(v))
                        ct[key]['sufficient_if_centered_'+k]+=int(at_most(sub(o['joint'],v),LIMIT))
            if p in groups['records']|groups['large'] or (show and failed):
                print('case',p,kind,'h',h,'failed',failed,'counts',dict(counts),
                      'band_actual',{k:display(v) for k,v in o['actual'].items()},
                      'band_refs',{k:display(v) for k,v in o['ref'].items()},
                      'excess',{k:display(v) for k,v in ex.items()},
                      'joint',display(o['joint']),'S0',display(o['S0']),'Sharm',display(o['harmonic_ref']),
                      'excluded d=D weight',display(o['equal_D']),
                      'reference beyond maximum possible j',display(o['empty_tail']))
    for key,total in sorted(ct.items()):
        print('summary',key,dict(total))
        if total['failed']:
            print('failure attribution',key,dict(winners[key,'largest proper band']),
                  dict(winners[key,'largest including K and self']),
                  'mean signed contributions',{k:display((a/total['failed'],b/total['failed']))
                                               for k,(a,b) in sums[key,'failed'].items()})
    assert ct['all','full']['failed']==47 and ct['all','gap']['failed']==40
    print('282 B1_68 comparisons. Counts exact; normalized directed enclosure widths <1e-15.')


if __name__=='__main__':
    main()

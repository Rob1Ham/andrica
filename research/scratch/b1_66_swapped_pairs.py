"""B1_66. Two finite measurements outside the original rectangular input.

Run python3 -B research/scratch/b1_66_swapped_pairs.py [--details]. Count
unordered pairs of DISTINCT prime divisors in (p^.19,p^.271] with multiplicity
one per pair at a site. On original q,b rows also use each planted dust prime r
as the tested extra divisor e=r. The latter includes a diagonal with the dust
label itself. Compare actual unit weights, dust, and both feasible B1_65 fits.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import comb, isqrt

from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import LARGE,RECORDS,S,lg
from b1_42_reciprocal_sample import mangoldt_sieve
from b1_62_quarter_divisors import integer_root
from b1_65_carrier_model import (CLASSES,R_MIN,add,bounds,box,div,mul,reservoir,short,solve,sub)

THRESHOLD=F(1,10)


def reciprocal(primes):
    return sum((F(1,q) for q in primes),F(0))


def prime_bands(p,flags):
    sixth=integer_root(p,6)
    v=integer_root(p**19,100)
    u=integer_root(p**271,1000)
    beta=integer_root(p**39,100)
    rmax=min(integer_root(4**125*p*p,125),sixth)
    carriers=[r for r in range(2,rmax+1) if flags[r] and r**250>p**3]
    qs=[q for q in range(sixth+1,v+1) if flags[q]]
    bs=[b for b in range(v+1,beta+1) if flags[b]]
    swapped=[b for b in bs if b<=u]
    return carriers,qs,bs,swapped,v,u,beta


def measurements(p,h,factors,carriers,qs,bs,swapped,v,u,beta):
    """Enumerate distinct labels on each site and independently by CRT divisors."""
    carriers_set=set(carriers)
    total=Counter()
    hist=Counter()
    for i,fs in enumerate(factors[:h],1):
        n=p+i
        ds=set(fs)
        num_tags=len(ds&carriers_set)
        count=sum(v<q<=u for q in ds)
        pairs=comb(count,2)
        q_count=sum(q<=v and q**6>p for q in ds)
        b_count=sum(v<b<=beta for b in ds)
        original=q_count*b_count
        total['pair_raw']+=pairs
        total['pair_dust_units']+=pairs*num_tags
        total['tag_raw']+=original*num_tags
        total['tag_offdiagonal_units']+=original*num_tags*(num_tags-1)
        if len(fs)!=len(ds) or fs[0]**6<=p:
            continue
        if len(fs)==2:
            # No product of two primes each at most p^.271 can be >p.
            assert not pairs
        if len(fs)==4 and fs[0]>v:
            assert not original
            total['quartets']+=1
            total['quartet_pairs']+=pairs
            hist[pairs]+=1
            assert all(q**100>p**19 for q in fs)
            if pairs==0:
                # If the second factor exceeds p^.271, the product is >p^1.003.
                assert fs[1]**1000>p**271 and n**1000>p**1003
    def hits(d):
        return (p+h)//d-p//d
    pair_products=[a*b for a,b in combinations(swapped,2)]
    original_products=[q*b for q in qs for b in bs]
    assert total['pair_raw']==sum(hits(d) for d in pair_products)
    assert total['pair_dust_units']==sum(hits(d*r) for d in pair_products for r in carriers)
    assert total['tag_raw']==sum(hits(d*r) for d in original_products for r in carriers)
    assert total['tag_offdiagonal_units']==2*sum(hits(d*r*s) for d in original_products
                                                for r,s in combinations(carriers,2))
    paired=reciprocal(swapped)**2-sum((F(1,b*b) for b in swapped),F(0))
    original=reciprocal(qs)*reciprocal(bs)
    total['pair_rows']=len(pair_products)
    total['original_rows']=len(original_products)
    return total,hist,h*paired/2,h*original


def above(iv,limit):
    if iv[0]>limit:
        return True
    assert iv[1]<=limit
    return False


def observe(p,flags):
    carriers,qs,bs,swapped,v,u,beta=prime_bands(p,flags)
    H=1+isqrt(4*p)
    fs=factor_interval(p,H)
    gap=next(i for i,f in enumerate(fs) if len(f)==1)
    mass=reciprocal(carriers)
    result={}
    for kind,h in [('full',H),('gap',gap)]:
        N=(F(h*S,lg(p)+1),F(h*S,lg(p)))
        ct,hist,expected,original=measurements(p,h,fs,carriers,qs,bs,swapped,v,u,beta)
        cert=(p+h)**1000<=p**1003
        assert not cert or not hist[0]
        vals={'raw':box(ct['pair_raw']),'reference':box(expected)}
        vals['raw_error']=div(sub(vals['raw'],vals['reference']),N)
        if mass:
            vals['dust']=box(F(ct['pair_dust_units'])/mass)
            vals['dust_error']=div(sub(vals['dust'],vals['reference']),N)
            vals['tag_raw']=box(ct['tag_raw'])
            vals['tag_diagonal']=box(F(ct['tag_raw'])/mass)
            vals['tag_offdiag']=box(F(ct['tag_offdiagonal_units'])/mass)
            vals['tag_dust']=add(vals['tag_diagonal'],vals['tag_offdiag'])
            vals['tag_ref']=box(original*mass)
            squaremass=sum((F(1,r*r) for r in carriers),F(0))
            diag_gain=original*(1-squaremass/mass)
            vals['tag_dust_ref']=box(original*mass+diag_gain)
            vals['tag_actual_gain']=div(sub(vals['tag_dust'],vals['tag_raw']),N)
            vals['tag_ref_gain']=div(box(diag_gain),N)
            vals['tag_rounding']=div(sub(vals['tag_dust'],vals['tag_dust_ref']),N)
        rc,z,w,_=reservoir(p,h,fs,set(carriers),v,beta)
        assert rc['unmarked_quartet']==ct['quartets']
        genuine=div(box(rc['rough']),N)
        for scheme,R in [('genuine',genuine),('raised',tuple(max(x,R_MIN) for x in genuine))]:
            status,weights=solve(rc,z,w,N,R) if mass else ('no dust primes',None)
            if weights:
                assert status=='feasible'
                # Other rough reservoirs are semiprimes with at most one swapped label.
                increment=mul(box(ct['quartet_pairs']),weights[CLASSES[2]])
                model=add(vals['dust'],increment)
                vals[scheme]=model
                vals[scheme+'_increment']=div(increment,N)
                vals[scheme+'_quartets_minus_raw']=div(sub(increment,vals['raw']),N)
                vals[scheme+'_minus_raw']=div(sub(model,vals['raw']),N)
                vals[scheme+'_error']=div(sub(model,vals['reference']),N)
                # Reservoirs exclude the original q,b rectangle, so the tagged
                # original measurement equals dust for each model as well.
                assert model[1]-model[0]<F(1,10**10)
        result[kind]=h,ct,hist,cert,vals
    return result


def main():
    opts=ArgumentParser(description=__doc__)
    opts.add_argument('--details',action='store_true')
    verbose=opts.parse_args().details
    flags,_=mangoldt_sieve(10_000_000)
    grid={flags.find(b'\x01',10**d+9*i*10**d//32) for d in range(3,7) for i in range(32)}
    grid.add(flags.rfind(b'\x01',0,10_000_001))
    groups={'records':set(RECORDS),'distributed':grid,'large':{10_000_019,1_300_000_003,LARGE}}
    groups['all']=set.union(*groups.values())
    assert len(groups['all'])==141
    stats=defaultdict(Counter)
    failures=defaultdict(list)
    for p in sorted(groups['all']):
        for kind,(h,ct,hist,cert,vals) in observe(p,flags).items():
            tests={'all_quartets_captured':hist[0]==0,'exponent_certificate':cert}
            for k in ('raw_error','dust_error'):
                if k in vals:
                    tests[k+'_within_0.1N']=not (above(vals[k],THRESHOLD) or
                                                  above((-vals[k][1],-vals[k][0]),THRESHOLD))
            for scheme in ('genuine','raised'):
                if scheme in vals:
                    for col in ('_error','_minus_raw','_increment','_quartets_minus_raw'):
                        tests[scheme+col+'>0.1N']=above(vals[scheme+col],THRESHOLD)
            if 'dust' in vals:
                tests['tag_nonempty']=ct['tag_raw']>0
                if ct['tag_raw']:
                    tests['tag_gain_positive']=above(vals['tag_actual_gain'],0)
                    tests['tag_gain>0.1N']=above(vals['tag_actual_gain'],THRESHOLD)
            for panel,starts in groups.items():
                if p not in starts:
                    continue
                a=stats[panel,kind]
                a.update(windows=1,with_quartets=int(ct['quartets']>0),dust_cases=int('dust' in vals),
                         genuine_fits=int('genuine' in vals),raised_fits=int('raised' in vals))
                a.update(ct)
                a.update({f'quartets_with_{num}_pairs':val for num,val in hist.items()})
                a.update({k:int(ok) for k,ok in tests.items()})
            for k,ok in tests.items():
                if not ok:
                    failures[kind,k].append(p)
            if verbose or p in groups['records']|groups['large']:
                print('case',p,kind,'h',h,'counts',dict(ct),'quartet pair histogram',dict(hist),
                      'exponent certificate',cert,'values',{k:short(iv) for k,iv in vals.items()})
    for key,val in sorted(stats.items()):
        print('summary',key,dict(val))
    for k,ps in sorted(failures.items()):
        if verbose or len(ps)<10:
            print('failed',k,ps)
    print('Counts and reciprocal sums exact. Log-normalized comparisons use directed rational enclosures.')


if __name__=='__main__':
    main()

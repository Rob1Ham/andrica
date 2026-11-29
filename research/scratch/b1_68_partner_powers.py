"""B1_68. Large von Mangoldt divisor contributions on composite partners.

Run python3 -B research/scratch/b1_68_partner_powers.py [--failures].
The weight on every candidate c, including composites, is the smooth B1_64
triple-credit formula at the actual log(q),log(b),log(c) proportions, divided
by log c. All counts and log coefficients are exact; real comparisons use
outward rational enclosures. The shorter controls end strictly before the
following prime. Multiplicities are over distinct labelled q,b rows.
"""
from argparse import ArgumentParser
from collections import Counter,defaultdict
from fractions import Fraction as F
from math import isqrt,prod

from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import LARGE,RECORDS,S,lg
from b1_42_reciprocal_sample import mangoldt_sieve
from b1_55_pair_debit import G,add,flip,overlap
from b1_62_quarter_divisors import integer_root
from b1_63_marked_composites import classify
from b1_64_triple_rows import ceildiv,credit_box,norm_logs,scaled

ZERO=(0,0)
LIMIT=F(122,100000)
BANDS=('wide_D','narrow_D')
COLS=('U','S0','delta','rhs','self_power','proper_higher')


def times_ratio(x,y,den_lo,den_hi):
    """Integer interval enclosing x*y/den, including possibly signed y."""
    assert x[0]>=0 and den_lo>0
    raw=[a*b for a in x for b in y]
    lo,hi=min(raw),max(raw)
    return lo//(den_lo if lo<0 else den_hi),ceildiv(hi,den_lo if hi>0 else den_hi)


def log_sum(labels):
    lo=sum(lg(prime)*count for prime,count in labels.items())
    return lo,lo+sum(labels.values())


def actual_weight(n,q,b,c):
    t,s,_=norm_logs(n,q,b)
    A=credit_box(t,s)
    L=lg(c)
    return A,scaled(A,S,L,L+1)


def smooth_prime_divisors(c,fs,D,flags,higher,small_powers):
    """Verify coefficients in the log identity by two independent enumerations."""
    powers=Counter(fs)
    assert prod(fs)==c and all(flags[a] for a in fs)
    by_size=[Counter(),Counter()]
    extras=Counter()
    for a,count in powers.items():
        d=1
        for j in range(1,count+1):
            d*=a
            (by_size[0] if d<=D else by_size[1])[a]+=1
            if d>D and j>1 and d<c:
                extras[a]+=1
    # Recover the small side by integer divisibility, independently of factor labels.
    small=Counter(a for d,a in small_powers if c%d==0)
    assert small==by_size[0]
    assert small+by_size[1]==powers and prod(a**e for a,e in powers.items())==c
    assert c>D
    is_composite=not flags[c]
    if is_composite:
        # If c is a prime power its own divisor must also carry log(base).
        self_a=higher.get(c)
        assert (self_a is not None)==(len(powers)==1)
        if self_a is not None:
            assert self_a==fs[0] and by_size[1][self_a]>=1
    else:
        self_a=None
        assert not small and by_size[1]==Counter({c:1})
    return is_composite,log_sum(small),log_sum(by_size[1]),self_a,log_sum(extras)


def start(p,flags,higher):
    H=1+isqrt(4*p)
    factor=factor_interval(p,H)
    gap=next(i for i,f in enumerate(factor) if len(f)==1)
    widths={'full':H,'gap':gap}
    sixth=integer_root(p,6)
    v=integer_root(p**19,100)
    beta=integer_root(p**39,100)
    split=integer_root(p**23,100)
    small_D=integer_root(p,50)
    qs=[q for q in range(sixth+1,v+1) if flags[q]]
    bs=[b for b in range(v+1,beta+1) if flags[b]]
    limits={k:(v if k=='wide_D' else small_D) for k in BANDS}
    powers={k:[(d,d if flags[d] else higher[d]) for d in range(2,D+1) if flags[d] or d in higher]
            for k,D in limits.items()}
    harmonics={}
    for k,row in powers.items():
        lo=sum(lg(a)//d for d,a in row)
        hi=sum(ceildiv(lg(a)+1,d) for d,a in row)
        harmonics[k]=lo,hi
    data={(kind,band):dict.fromkeys(COLS,ZERO) for kind in widths for band in BANDS}
    counts=defaultdict(Counter)
    for q in qs:
        for b in bs:
            band='wide_D' if b<=split else 'narrow_D'
            D=limits[band]
            d=q*b
            first=p//d+1
            assert q*b*b<p and first>b and first>D
            t,s,C=norm_logs(p,q,b)
            A0=credit_box(t,s)
            frozen=(C[0]-S-harmonics[band][1],C[1]-S-harmonics[band][0])
            for kind,h in widths.items():
                where=kind,band
                counts[where]['rows']+=1
                val=times_ratio((A0[0]*h,A0[1]*h),frozen,d*C[0],d*C[1])
                data[where]['S0']=add(data[where]['S0'],val)
            for c in range(first,(p+H)//d+1):
                n=d*c
                fs=factor[n-p-1].copy()
                fs.remove(q)
                fs.remove(b)
                comp,low,high,self_a,extra=smooth_prime_divisors(c,fs,D,flags,higher,powers[band])
                A,w=actual_weight(n,q,b,c)
                if comp:
                    delta=flip(w)
                    U=times_ratio(w,high,S,S)
                else:
                    assert overlap(A,flip(classify(n,[q,b,c],[q])))
                    delta=add(A,flip(w))
                    U=ZERO
                self_value=ZERO if self_a is None else times_ratio(w,(lg(self_a),lg(self_a)+1),S,S)
                proper=times_ratio(w,extra,S,S)
                L=lg(c)
                right=times_ratio(w,(L-S-low[1],L+1-S-low[0]),S,S)
                assert overlap(add(U,delta),right)
                # All coefficients in log c match exactly before any rounding:
                # prime c contributes log c via delta, composite c via small+large.
                assert overlap(add(low,high),(L,L+1))
                if self_a is not None:
                    assert self_value[0]>0 and U[0]>0
                fields={'U':U,'delta':delta,'rhs':right,'self_power':self_value,'proper_higher':proper}
                for kind in (('full','gap') if n<=p+gap else ('full',)):
                    where=kind,band
                    ct=counts[where]
                    ct.update(candidates=1,primes=int(not comp),composites=int(comp),
                              composite_powers=int(self_a is not None),small_active=int(low[1]>0),
                              proper_higher_active=int(extra[1]>0))
                    for name,iv in fields.items():
                        data[where][name]=add(data[where][name],iv)
    for kind,h in widths.items():
        data[kind,'all']={name:add(data[kind,BANDS[0]][name],data[kind,BANDS[1]][name]) for name in COLS}
        counts[kind,'all']=counts[kind,BANDS[0]]+counts[kind,BANDS[1]]
        for band in (*BANDS,'all'):
            raw=data[kind,band]
            assert overlap(add(raw['U'],raw['delta']),raw['rhs'])
            raw['upper_error']=add(raw['U'],flip(raw['S0']))
            raw['residual']=add(raw['delta'],raw['upper_error'])
            raw['omit_self_error']=add(raw['upper_error'],flip(raw['self_power']))
            raw['omit_higher_error']=add(raw['omit_self_error'],flip(raw['proper_higher']))
            for name,(a,b) in raw.items():
                vals=[x*y for x in (a,b) for y in (lg(p),lg(p)+1)]
                raw[name]=F(min(vals),h*G*S),F(max(vals),h*G*S)
                assert raw[name][1]-raw[name][0]<F(1,10**15)
    return data,counts,widths,limits


def at_most(iv,threshold):
    if iv[1]<=threshold:
        return True
    assert iv[0]>threshold
    return False


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--failures',action='store_true')
    show=parser.parse_args().failures
    flags,higher=mangoldt_sieve(10_000_000)
    sample={flags.find(b'\x01',10**d+9*i*10**d//32) for d in range(3,7) for i in range(32)}
    sample.add(flags.rfind(b'\x01',0,10_000_001))
    groups={'records':set(RECORDS),'distributed':sample,'large':{10_000_019,1_300_000_003,LARGE}}
    groups['all']=set.union(*groups.values())
    assert len(groups['all'])==141
    totals=defaultdict(Counter)
    bad=defaultdict(list)
    means=defaultdict(lambda:defaultdict(lambda:ZERO))
    for p in sorted(groups['all']):
        data,counts,widths,limits=start(p,flags,higher)
        for (kind,band),v in data.items():
            tests={'upper':at_most(v['upper_error'],LIMIT),'delta':at_most(flip(v['delta']),LIMIT),
                   'abs_residual':at_most(v['residual'],LIMIT) and at_most(flip(v['residual']),LIMIT),
                   'omit_self':at_most(v['omit_self_error'],LIMIT),
                   'omit_all_higher':at_most(v['omit_higher_error'],LIMIT)}
            for name,ok in tests.items():
                if not ok:
                    bad[kind,band,name].append(p)
            for panel,ps in groups.items():
                if p not in ps:
                    continue
                key=panel,kind,band
                totals[key].update(windows=1)
                totals[key].update(counts[kind,band])
                totals[key].update({'pass_'+k:int(ok) for k,ok in tests.items()})
                for k,iv in v.items():
                    means[key][k]=add(means[key][k],iv)
            if p in groups['records']|groups['large']:
                print('case',p,kind,band,'h',widths[kind],'D',limits,'counts',dict(counts[kind,band]),
                      'normalized',{name:round(float((a+b)/2),10) for name,(a,b) in v.items()})
    for key,ct in sorted(totals.items()):
        print('summary',key,dict(ct),'means',
              {k:round(float((a+b)/(2*ct['windows'])),10) for k,(a,b) in means[key].items()})
    if show:
        for key,ps in sorted(bad.items()):
            print('failed',key,ps)
    print('Exact prime-power coefficients verified for each c. Every normalized enclosure has width <1e-15.')


if __name__=='__main__':
    main()

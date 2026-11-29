"""B1_64. Triple-prime row errors at genuine full windows and shorter interiors.

Run python3 -B research/scratch/b1_64_triple_rows.py [--failures]. The five
successive normalized values are the continuum, the discrete q,b row with
continuous length, the integer c count divided by log(p/qb), the prime c count
at fixed row weight, and the true triple credit. Increments mean later minus
earlier values. The one-sided headroom test is increment >= -0.001.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt

from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import LARGE, RECORDS, S, lg
from b1_42_reciprocal_sample import mangoldt_sieve
from b1_55_pair_debit import G, add, flip, overlap
from b1_62_quarter_divisors import integer_root
from b1_63_marked_composites import classify

M = 42
ZERO = (0, 0)
CUTS = ('core', 'extension')
COLS = ('discrete', 'integers', 'primes', 'actual')
NAMES = ('continuum',) + COLS
INCREMENTS = ('labels', 'floors', 'supply', 'weights')
HEAD = F(1, 1000)
SCORE = F(3, 100)


def ceildiv(a, b):
    return -(-a//b)


def continuum(s0, s1, mesh=512):
    """Tensor midpoint quadrature with an explicit second-derivative bound."""
    C = 1200*mesh
    z, v = 100, 114  # units of 1/600
    dt, ds = v-z, s1-s0
    den = C**(M+1)
    @lru_cache(None)
    def e(x):
        return x*(C-x)**M - (C-x)*x**M
    raw = 0
    for i in range(mesh):
        t = 2*z*mesh + (2*i+1)*dt
        for j in range(mesh):
            s = 2*s0*mesh + (2*j+1)*ds
            r = C-t-s
            # A=t-e(t)-2e(s)-2e(r) in genuine normalized coordinates.
            credit = t*(den//C)-e(t)-2*e(s)-2*e(r)
            assert credit>0
            raw += G*4*dt*ds*C*credit//(den*t*s*r)
    # On this rectangle all t,s,r are in [1/6,5/6]. e,e',e'' have magnitudes
    # <=.001,.05,3. Each pure first and second derivative of A is <=2,15,
    # and |A|<=1. For B=1/(t*s*r), B<=216, |log(B)'|<=6,
    # |log(B)''|<=72, hence |B''|<=216*108. This bounds |(AB)''| by 32000
    # along either coordinate. Two one-dimensional midpoint estimates add.
    u = F(5,6)
    assert 2*u**M<F(1,1000) and 2*u**M+2*M*u**(M-1)<F(5,100)
    assert 4*M*u**(M-1)+2*M*(M-1)*u**(M-2)<3
    assert 216*(15+2*2*6+108)<32000
    width_t, width_s = F(dt,600), F(ds,600)
    err = width_t*width_s*32000*(width_t**2+width_s**2)/(24*mesh**2)
    return F(raw,G)-err, F(raw+mesh**2,G)+err


def norm_logs(p,q,b):
    logs = [lg(v) for v in (p,q,b)]
    L,Q,B = logs
    assert L-Q-B-2>0
    def ratio(a):
        return S*a//(L+1), ceildiv(S*(a+1),L)
    return ratio(Q),ratio(B),(L-Q-B-2,L+1-Q-B)


def e_box(a,b):
    den = S**(M+1)
    return (G*(a*(S-b)**M-(S-a)*b**M)//den,
            ceildiv(G*(b*(S-a)**M-(S-b)*a**M), den))


def credit_box(t,s):
    r = S-t[1]-s[1], S-t[0]-s[0]
    e1,e2,e3 = (e_box(*x) for x in (t,s,r))
    low = t[0]*G//S-e1[1]-2*e2[1]-2*e3[1]
    high = ceildiv(t[1]*G,S)-e1[0]-2*e2[0]-2*e3[0]
    assert 0<low<=high
    return low,high


def scaled(iv,mul,lowden,highden):
    return iv[0]*mul//highden,ceildiv(iv[1]*mul,lowden)


def by_start(p,flags):
    H = 1+isqrt(4*p)
    fs = factor_interval(p,H)
    gap = next(i for i,f in enumerate(fs) if len(f)==1)
    widths = {'full':H, 'gap':gap}
    cut = integer_root(p**19,100)
    middle = integer_root(p**3,8)
    top = integer_root(p**39,100)
    qs = [q for q in range(integer_root(p,6)+1,cut+1) if flags[q]]
    bs = [b for b in range(cut+1,top+1) if flags[b]]
    data = {(kind,band):dict.fromkeys(COLS,ZERO) for kind in widths for band in CUTS}
    stats = defaultdict(Counter)
    rows = {kind:set() for kind in widths}
    for q in qs:
        for b in bs:
            d = q*b
            assert q<b and q*b*b<p and not p%d==0
            band = 'core' if b<=middle else 'extension'
            t,u,logc = norm_logs(p,q,b)
            cost = credit_box(t,u)
            first = p//d+1
            assert first>b
            assert (p+H)//d<len(flags)
            for kind,h in widths.items():
                last = (p+h)//d
                candidates = last-first+1
                primes = flags.count(1, first, last+1)
                v = data[kind,band]
                ct = stats[kind,band]
                ct.update(rows=1,empty_floor=int(not candidates),empty_prime=int(not primes),
                          candidates=candidates,hits=primes)
                v['discrete'] = add(v['discrete'],scaled(cost,h*S,d*logc[0],d*logc[1]))
                v['integers'] = add(v['integers'],scaled(cost,candidates*S,*logc))
                v['primes'] = add(v['primes'],(primes*cost[0],primes*cost[1]))
                for c in range(first,last+1):
                    if not flags[c]:
                        continue
                    n = d*c
                    assert n not in rows[kind] and p<n<=p+h
                    rows[kind].add(n)
                    triple = flip(classify(n,[q,b,c],[q]))
                    # Independent e(t) expression at the actual product.
                    x,y,_ = norm_logs(n,q,b)
                    assert overlap(triple,credit_box(x,y))
                    v['actual'] = add(v['actual'],triple)
    for kind,h in widths.items():
        facsites = {p+i for i,f in enumerate(fs[:h],1) if len(f)==3 and
                    f[0]**6>p and f[0]<=cut<f[1]<=top and f[1]<f[2]}
        assert facsites==rows[kind]
        for band in CUTS:
            for name,(a,b) in data[kind,band].items():
                data[kind,band][name] = F(a*lg(p),h*S*G),F(b*(lg(p)+1),h*S*G)
                lo,hi = data[kind,band][name]
                assert hi-lo<F(1,10**15)
        data[kind,'all'] = {k:add(data[kind,'core'][k],data[kind,'extension'][k]) for k in COLS}
        stats[kind,'all'] = stats[kind,'core'] + stats[kind,'extension']
    return data,stats,widths


def decision(iv, target):
    if iv[0]>=target:
        return True
    if iv[1]<target:
        return False
    return None


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--failures',action='store_true')
    args=parser.parse_args()
    integrals = {'core':continuum(114,225),'extension':continuum(225,234)}
    integrals['all'] = add(integrals['core'],integrals['extension'])
    print('Continuum integral enclosures',{k:tuple(float(x) for x in iv) for k,iv in integrals.items()})
    flags,_ = mangoldt_sieve(10_000_000)
    sample = {flags.find(b'\x01',10**d+9*i*10**d//32) for d in range(3,7) for i in range(32)}
    sample.add(flags.rfind(b'\x01',0,10_000_001))
    groups = {'records':set(RECORDS),'distributed':sample,'large':{10_000_019,1_300_000_003,LARGE}}
    groups['all'] = set.union(*groups.values())
    assert len(groups['all'])==141
    passed=defaultdict(Counter)
    means=defaultdict(lambda:defaultdict(lambda:ZERO))
    bad=defaultdict(list)
    for p in sorted(groups['all']):
        data,stats,widths=by_start(p,flags)
        for (kind,band),v in data.items():
            v['continuum']=integrals[band]
            v.update({k:add(v[b],flip(v[a])) for k,a,b in zip(INCREMENTS,NAMES,NAMES[1:])})
            v['row_error']=add(v['actual'],flip(v['discrete']))
            v['total_error']=add(v['actual'],flip(v['continuum']))
            assert overlap(v['total_error'],add(add(v['labels'],v['floors']),add(v['supply'],v['weights'])))
            tests={k:decision(v[k],-HEAD) for k in (*INCREMENTS,'row_error','total_error')}
            tests['actual']=decision(v['actual'],SCORE)
            tests['abs_row_error']=decision((min(v['row_error'][0],-v['row_error'][1]),
                                              min(v['row_error'][1],-v['row_error'][0])),-HEAD)
            tests['abs_total_error']=decision((min(v['total_error'][0],-v['total_error'][1]),
                                                min(v['total_error'][1],-v['total_error'][0])),-HEAD)
            assert all(ok is not None for ok in tests.values()),(p,kind,band,tests)
            for name,ok in tests.items():
                if not ok:
                    bad[kind,band,name].append(p)
            for panel,ps in groups.items():
                if p not in ps:
                    continue
                key=panel,kind,band
                passed[key].update(stats[kind,band])
                passed[key].update(windows=1)
                passed[key].update({'pass_'+k:int(ok) for k,ok in tests.items()})
                for k,iv in v.items():
                    means[key][k]=add(means[key][k],iv)
            if p in groups['records']|groups['large']:
                print('case',p,kind,band,'h',widths[kind],dict(stats[kind,band]),'data',
                      {k:round(float((a+b)/2),9) for k,(a,b) in v.items()})
    for key,ct in sorted(passed.items()):
        print('summary',key,dict(ct),'means',
              {k:round(float((a+b)/(2*ct['windows'])),9) for k,(a,b) in means[key].items()})
    assert passed['all','full','all']['pass_actual']==34 and passed['all','gap','all']['pass_actual']==15
    assert passed['all','full','core']['pass_actual']==30 and passed['all','gap','core']['pass_actual']==14
    if args.failures:
        for key,ps in sorted(bad.items()):
            print('failed',key,ps)
    print('Finite arithmetic widths below 1e-15; continuum included separately. Row prime hits independently factored.')


if __name__=='__main__':
    main()

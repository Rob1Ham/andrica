"""Genuine prime incidences in Baker–Harman prime-factor and reciprocal cofactor shells.
Run python3 -B research/scratch/b1_43_boundary_cofactors.py from the repository root.
"""
from bisect import bisect_right
from collections import Counter, defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt

from b1_23_richert_gate import RECORDS, SCALE, primes_to
from b1_24_rough_gate import log_floor
from b1_25_transfer_gate import factor_interval, marked_weights

BETAS = (60000, 60001, 60005, 60010)  # denominator 100000
LARGE = (10_000_019, 1_300_000_003, 9_000_000_001)
WIDTHS = ('e', '2')


@lru_cache(None)
def floor_cut(p, exponent, shift, shell):
    """floor(p^(exponent/100000) * shell^shift), shift in {-1,0,1}.

    Decimal exp/ln are correctly rounded in round-half-even. This finite envelope
    size dominates all rounding errors in the exponent for 2 <= p < 10^11.
    Check the two outward exp endpoints give the same floor.
    """
    assert 2 <= p < 10**11 and 0 < exponent < 100000 and abs(shift) <= 1
    with localcontext() as ctx:
        ctx.prec = 72
        logc = Decimal(1) if shell == 'e' else Decimal(2).ln()
        s = Decimal(p).ln() * Decimal(exponent) / 100000 + shift * logc
        eps = Decimal('1e-65')
        lo = (s-eps).exp().next_minus()
        hi = (s+eps).exp().next_plus()
        assert int(lo) == int(hi)
        return int(lo)


def regions(p, factors):
    h = len(factors)
    fp = next(i for i, f in enumerate(factors, 1) if len(f) == 1)
    out = [('BH', [(0, isqrt(p))]), ('full', [(0, h)]), ('empty', [(0, fp-1)])]
    marks = marked_weights(p, {f[0] for f in factors if len(f) == 2}, log_floor(p))
    positions = [i for i, f in enumerate(factors, 1) if len(f) == 2 and f[0] in marks]
    for i in sorted({positions[k] for k in (0, len(positions)//2, -1)} if positions else []):
        lo, hi = h//4+1, (3*h-1)//4
        intervals = []
        for a, b in ((i-hi, i-lo), (i+lo, i+hi)):
            a, b = max(1, a), min(h, b)
            if a <= b:
                intervals.append((a-1, b))
        assert sum(b-a for a,b in intervals) == hi-lo+1
        out.append(('wrap' if len(intervals)==2 else 'arc', intervals))
    return out


def log_ratio(total, hits, length, shell):
    """Directed normalized bounds from 10^-18 log floors of the prime labels."""
    z = SCALE if shell == 'e' else log_floor(2)
    return (F(total, length*(z + (shell == '2'))),
            F(total+hits, length*z))


def status(interval, tolerance):
    lo,hi = interval
    if hi < 1-tolerance or lo > 1+tolerance:
        return 'fail'
    assert lo >= 1-tolerance and hi <= 1+tolerance, (interval,tolerance)
    return 'pass'


def arithmetic_gate():
    for delta in (F(0), F(1,100000), F(1,20000), F(1,10000)):
        beta = F(3,5)+delta
        assert beta < F(73,120)
        ranges = [(F(1,10)-4*delta, F(1,10)+delta),
                  (F(1,5)-3*delta, F(1,5)+2*delta),
                  (F(3,10)-2*delta, F(3,10)+delta/2)]
        assert max(b for _,b in ranges)+F(14,100)<F(1,2)
        assert F(7,100)<min(a for a,_ in ranges)
        # log(B/A) <= (B-A)/A, uniformly up to the maximum allowed delta.
        cap = 5/F('.099')+5/F('.199')+F(5,2)/F('.299')
        assert sum((b-a)/a for a,b in ranges) <= cap*delta
        assert cap < 85 and beta*2*cap/F('.14') < 750


def gate(p, group, stats, records):
    assert all(p % q for q in primes_to(isqrt(p)))
    h = 1+isqrt(4*p)
    fs = factor_interval(p, h)
    reg = regions(p,fs)
    cuts = {(code,c): (floor_cut(p,code,0,c),floor_cut(p,code,1,c),
                       floor_cut(p,100000-code,-1,c),floor_cut(p,100000-code,0,c))
            for code in BETAS for c in WIDTHS}
    first_j = min(v[2]+1 for v in cuts.values())
    primes = primes_to((p+h)//first_j)
    for (code,c), (d0,d1,j0,j1) in cuts.items():
        # Independent enumerations: actual prime labels of each n and the primes
        # in each arithmetic cofactor row. Retain labelled pairs to audit fringes.
        near = {i:[(q,(p+i)//q) for q in set(f) if d0 < q <= d1 or
                   j0 < (p+i)//q <= j1] for i,f in enumerate(fs,1)}
        link = []
        for j in range(j0+1,j1+1):
            for q in primes[bisect_right(primes,p//j):bisect_right(primes,(p+h)//j)]:
                link.append((q*j-p,q,j))
        incidence = {(i,q,j) for i,row in near.items() for q,j in row if j0<j<=j1}
        assert len(link)==len(incidence) and set(link)==incidence
        qlinks = {(i,q,j) for i,row in near.items() for q,j in row if d0<q<=d1}
        # A q-shell-only hit crosses the upper j endpoint; a j-shell-only hit
        # crosses the upper q endpoint. Equality is retained by the actual cuts.
        assert all(j>j1 for i,q,j in qlinks-incidence)
        assert all(q>d1 for i,q,j in incidence-qlinks)
        for name, intervals in reg:
            length = sum(b-a for a,b in intervals)
            assert length > 0
            in_region = lambda item: any(a < item[0] <= b for a,b in intervals)
            subr = set(filter(in_region, incidence))
            subq = set(filter(in_region, qlinks))
            fringe = len(subr^subq)
            for mode, samples in (('j',subr),('q',subq)):
                out = stats[group,name,code,c,mode]
                hits = len(samples)
                logs = sum(log_floor(q) for i,q,j in samples)
                interval = log_ratio(logs, hits, length, c)
                assert interval[1]-interval[0] < F(1,10**15)
                out['total']+=1
                out['hits']+=hits
                out['empty']+=not hits
                out['fringe']+=fringe
                out['maxerr'] = max(out['maxerr'], abs(interval[0]-1), abs(interval[1]-1))
                if code>60000:
                    constant = 2250 if name=='wrap' else 750
                    out[status(interval,F(constant*(code-60000),100000))]+=1
                if group=='records' and (code,c,mode,name)==(60001,'e','j','full'):
                    records.append((p,j0,j1,hits,fringe,float(interval[0])))
                if group=='large' and mode=='j' and name=='full' and c=='e':
                    print('large', p,code,j0,j1,hits,fringe,round(float(interval[0]),8))
                    if code==60001:
                        occupied = {j for _,_,j in samples}
                        missing = set(range(j0+1,j1+1))-occupied
                        grid = 10**24
                        reciprocal = sum(grid//j for j in missing)
                        print('missed j rows',p,len(missing),j1-j0,
                              float(F(reciprocal,grid)),float(F(reciprocal+len(missing),grid)))
                        prime_j = set(primes_to(j1)).intersection(range(j0+1,j1+1))
                        if prime_j:
                            selected = [q for _,q,j in samples if j in prime_j]
                            a = sum(log_floor(q) for q in selected)
                            b = sum(grid//j for j in prime_j)
                            ratio = (F(a*grid,SCALE*length*(b+len(prime_j))),
                                     F((a+len(selected))*grid,SCALE*length*b))
                            assert ratio[1]-ratio[0]<F(1,10**15)
                            print('prime j subset',p,len(prime_j),len(selected),float(ratio[0]))
                            if p==9_000_000_001:
                                assert status(interval,F(75,10000))=='pass'
                                assert status(ratio,F(75,10000))=='fail'


def main():
    arithmetic_gate()
    data = defaultdict(Counter)
    records = []
    panels = dict(records=RECORDS, dense=[q for q in primes_to(10500) if q>=10000], large=LARGE)
    for group,panel in panels.items():
        for p in panel:
            gate(p,group,data,records)
    print('records (p,j lower floor,j upper floor,hits,fringe,ratio)',records)
    for group in panels:
        for name in ('BH','full','empty','arc','wrap'):
            for code in BETAS[1:]:
                cols = [data[group,name,code,c,kind] for c in WIDTHS for kind in ('j','q')]
                if not cols[0]['total']:
                    continue
                print(group,name,code,'cases',cols[0]['total'],
                      'pass (ej,eq,2j,2q)', *(x['pass'] for x in cols),
                      'zeros(ej,2j)',cols[0]['empty'],cols[2]['empty'],
                      'fringes(e,2)',cols[0]['fringe'],cols[2]['fringe'])
    for group in panels:
        for name in ('BH','full'):
            d=data[group,name,60000,'e','j']
            print('closed-boundary finite max relative error',group,name,d['total'],float(d['maxerr']))


if __name__=='__main__':
    main()

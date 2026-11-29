"""B1_45: sum of genuine prime cofactor row suprema in actual prime windows.

Run python3 -B research/scratch/b1_45_exceptional_rows.py. Full windows and
prime-free gap interiors use their own integer length h and normalize by h.
All endpoint, threshold, incidence and interval comparisons use integers.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import isqrt

from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import LARGE, RECORDS, S, lg, power
from b1_42_reciprocal_sample import mangoldt_sieve
from b1_44_cofactor_bands import cuts, partner_weights, weighted_mass

GRID = 10**30
LIMIT = GRID//4


def round_interval(low, high, denominator):
    return low*GRID//denominator, -(-high*GRID//denominator)


def absolute(lo, hi):
    return (0 if lo<=0<=hi else min(abs(lo),abs(hi)), max(abs(lo),abs(hi)))


def accepted(bounds, threshold=LIMIT):
    lo,hi = absolute(*bounds)
    if hi <= threshold:
        return True
    assert lo > threshold, (F(lo,GRID),F(hi,GRID),F(threshold,GRID))
    return False


def primes_in_row(left, right, flags, base_primes):
    """All primes in the closed interval, independently of factoring the sites."""
    if right<len(flags):
        return (q for q in range(left,right+1) if flags[q])
    live = bytearray([1])*(right-left+1)
    for q in base_primes:
        if q*q > right:
            break
        first = max(q*q,(-(-left//q))*q)
        if first<=right:
            live[first-left::q] = bytes((right-first)//q+1)
    return (left+i for i,b in enumerate(live) if b and left+i>=2)


def hit_rows(p, factors, J, flags, base):
    h = len(factors)
    rows = [[] for _ in range(J+1)]
    for i,f in enumerate(factors,1):
        n = p+i
        for q in set(f):
            j = n//q
            if 2<=j<=J:
                rows[j].append((i,q))
    for j in range(2,J+1):
        expected = [(j*q-p,q) for q in primes_in_row(p//j+1,(p+h)//j,flags,base)]
        assert rows[j] == expected
    return rows


def brute_range(h, j, logs):
    # Exhaust every a<b without an extremum argument, using the exact
    # comparison process that replaces each log by its certified lower grid point.
    increments = [-S]*(h+1)
    for i,value in logs:
        increments[i] += j*value
    largest = 0
    for a in range(h):
        total = 0
        for b in range(a+1,h+1):
            total += increments[b]
            largest = max(largest,abs(total))
    return largest


def signed_delta(left,right,logscale,rate):
    # Subtract common logarithmic prefixes first. An extremal interval with
    # no hit has exact error equal to its negative reference length.
    t,x,n = left
    u,y,m = right
    dl,du = (x-y)*logscale,(x-y+n-m)*logscale
    dt = t-u
    a,b = dt*rate[0],dt*rate[1]
    return min(dl,du)-max(a,b),max(dl,du)-min(a,b)


def extrema(point,best,worst,logscale,rate):
    lo,hi = signed_delta(point,best,logscale,rate)
    if lo>0:
        best = point
    else:
        assert hi<=0
    lo,hi = signed_delta(point,worst,logscale,rate)
    if hi<0:
        worst = point
    else:
        assert lo>=0
    return best,worst


def row_statistics(h, j, logs, brute):
    # j*S times cumulative discrepancy. Between successive hits the process
    # decreases linearly, so extrema lie at 0,h or just before/at a hit.
    best = worst = (0,0,0)
    weight = hits = 0
    for i,value in logs:
        best,worst = extrema((i-1,weight,hits),best,worst,j,(S,S))
        hits += 1
        weight += value
        best,worst = extrema((i,weight,hits),best,worst,j,(S,S))
    best,worst = extrema((h,weight,hits),best,worst,j,(S,S))
    a,b = signed_delta(best,worst,j,(S,S))
    if brute:
        value = lambda state: j*state[1]-state[0]*S
        assert value(best)-value(worst) == brute_range(h,j,logs)
    den = j*S*h
    row = round_interval(a,b,den)
    end = j*weight-h*S
    full = round_interval(end,end+j*hits,den)
    unsigned = round_interval(*absolute(end,end+j*hits),den)
    assert row[1] >= unsigned[0]
    return row,full,unsigned


def pooled_supremum(h, floors, counts, reciprocal):
    assert GRID%S==0
    best = worst = (0,0,0)
    weight = hits = 0
    for t in range(1,h+1):
        weight += floors[t]
        hits += counts[t]
        best,worst = extrema((t,weight,hits),best,worst,GRID//S,reciprocal)
    lo,hi = signed_delta(best,worst,GRID//S,reciprocal)
    return lo//h,-(-hi//h)


def gate(p, factors, rows):
    h = len(factors)
    J = len(rows)-1
    K,cut_j,_ = cuts(p)
    totals = defaultdict(lambda:[0,0])
    counters = Counter()
    floors,counts = [0]*(h+1),[0]*(h+1)
    band_links = []
    for j in range(2,J+1):
        items = [(i,q) for i,q in rows[j] if i<=h]
        logs = [(i,lg(q)) for i,q in items]
        brute = h<=80 and (J<=30 or j in (2,3,J//2,J))
        row,full,unsigned = row_statistics(h,j,logs,brute)
        counters.update(rows=1,hits=len(logs),empty=int(not logs),brute=int(brute),
                        subintervals=h*(h+1)//2)
        for i,value in logs:
            floors[i] += value
            counts[i] += 1
        har = (GRID//j,(GRID+j-1)//j)
        terms = {'D':row,'signed':full,'unsigned':unsigned,'harmonic':har}
        if not logs:
            terms['empty_D'] = row
        if 2*j>J:
            terms['upper_half_D'] = row
        if cut_j[-1]<j<=cut_j[0]:
            terms.update(band_D=row,band_signed=full,band_unsigned=unsigned,band_harmonic=har)
            counters.update(band_rows=1,band_hits=len(logs))
            band_links.extend((i,q,j) for i,q in items)
        for tag,v in terms.items():
            totals[tag][0] += v[0]
            totals[tag][1] += v[1]
    totals['pooled_subinterval'] = pooled_supremum(h,floors,counts,totals['harmonic'])
    assert totals['pooled_subinterval'][0] <= totals['D'][1]
    assert absolute(*totals['signed'])[0] <= totals['unsigned'][1]
    assert totals['unsigned'][0] <= totals['D'][1]
    assert totals['band_D'][0] <= totals['D'][1]
    assert totals['band_unsigned'][0] <= totals['band_D'][1]
    W,degree,extent = partner_weights(p,factors)
    if W[0]:
        Mlo,Mhi = weighted_mass(band_links,degree,W,h)
        hh = totals['band_harmonic']
        wlo,whi = (Mlo*GRID).__floor__(), (Mhi*GRID).__ceil__()
        totals['marked_band_half'] = (wlo-(hh[1]+1)//2,whi-hh[0]//2)
        totals['marked_band_arc'] = (wlo-((hh[1]*extent+h-1)//h),whi-hh[0]*extent//h)
        # A physical partner region has at most two disjoint integer intervals.
        assert absolute(*totals['marked_band_arc'])[1] <= 2*totals['band_D'][0]
    for v in totals.values():
        assert 0 <= v[1]-v[0] < GRID//10**14
    return totals,counters,K


def model_gate():
    h = 120
    rates = {2:[F(5,6)]*(h//2)+[F(1,6)]*(h//2),
             3:[F(0)]*(h//2)+[F(2,3)]*(h//2)}
    assert all(x>=0 for row in rates.values() for x in row)
    assert all(sum(r)==F(h,j) for j,r in rates.items())
    assert all(rates[2][i]+rates[3][i]==F(5,6) for i in range(h))
    actual = sum(max(abs(sum(xs[a:b])-F(b-a,j)) for a in range(h) for b in range(a+1,h+1))
                 for j,xs in rates.items())/h
    assert actual == F(1,3) > F(1,4)
    # One bad start per dyadic shell, pooled rows still honest in this abstract
    # model. Its exceptional count 1 is o(X^eta) for every eta>0.
    for k in range(4,20):
        X = 2**k
        assert sum(n==X+1 for n in range(X,2*X)) == 1


def main():
    model_gate()
    flags,_ = mangoldt_sieve(10_000_000)
    base = [q for q in range(2,isqrt(LARGE+1+isqrt(4*LARGE))+1) if flags[q]]
    distributed = {flags.find(b'\x01',10**d+9*i*10**d//32) for d in range(3,7) for i in range(32)}
    distributed.add(flags.rfind(b'\x01',0,10_000_001))
    assert len(distributed)==129
    panels = {'records':set(RECORDS),'distributed':distributed,'holdout':{LARGE}}
    panels['all'] = set.union(*panels.values())
    counts = defaultdict(Counter)
    ranges = defaultdict(dict)
    for p in sorted(panels['all']):
        assert all(p%q for q in base if q*q<=p)
        factors = factor_interval(p,1+isqrt(4*p))
        J = power(p,41,100)
        assert J**100<=p**41<(J+1)**100
        rows = hit_rows(p,factors,J,flags,base)
        gap = next(i for i,f in enumerate(factors) if len(f)==1)
        for name,fs in [('full',factors),('interior',factors[:gap])]:
            sums,scope,K = gate(p,fs,rows)
            for group,starts in panels.items():
                if p not in starts:
                    continue
                c = counts[group,name]
                c.update(scope)
                c.update(windows=1,K0=int(not K))
                for tag in ('D','signed','unsigned','pooled_subinterval','band_D','band_signed','band_unsigned',
                            'marked_band_arc','marked_band_half'):
                    if tag not in sums:
                        if tag.startswith('marked'):
                            continue
                        sums[tag]=[0,0]
                    iv=sums[tag]
                    c[tag+'_tested']+=1
                    try:
                        c[tag]+=accepted(iv,GRID//20 if tag.startswith('marked') else LIMIT)
                    except AssertionError as err:
                        raise AssertionError((p,name,tag,iv)) from err
                    old = ranges[group,name].get(tag)
                    lo,hi = iv
                    ranges[group,name][tag]=((lo,p) if old is None else min(old[0],(lo,p)),
                                             (hi,p) if old is None else max(old[1],(hi,p)))
            if p in RECORDS or p==LARGE:
                print('window',p,name,'h',len(fs),'J',J,'K',K,dict(scope),
                      {tag:round(float(F(v[0],GRID)),8) for tag,v in sums.items()},flush=True)
    for key,c in counts.items():
        print('summary',key,dict(c))
        for tag,((lo,p),(hi,q)) in ranges[key].items():
            print('range',key,tag,round(float(F(lo,GRID)),8),p,round(float(F(hi,GRID)),8),q)
    print('All comparisons certified; statistic enclosure widths <1e-14.')


if __name__=='__main__':
    main()

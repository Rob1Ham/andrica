"""Exact separated-semiprime pair and even-lag diagnostics. Python 3 stdlib."""
from bisect import bisect_left
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import accumulate
from math import gcd, isqrt

from b1_23_richert_gate import RECORDS, SCALE, primes_to
from b1_24_rough_gate import WEIGHT_SCALE, log_floor
from b1_25_candidate_gate import select_deficient
from b1_25_transfer_gate import factor_interval, marked_weights

SEPARATION = 512
FAILURE = F(5579, 100000)
RICH = F(1, 20)
CAP = F(1, 4)
SCREEN = F(73948, 100000)
BIG = 9_000_000_001


def above(low, high, limit):
    if high <= limit:
        return False
    assert low > limit, (low, high, limit)
    return True


@lru_cache(None)
def singular(h):
    """Exact product over odd prime divisors."""
    result = F(1)
    while h % 2 == 0:
        h //= 2
    d = 3
    while d*d <= h:
        if h % d == 0:
            result *= F(d-1, d-2)
            while h % d == 0:
                h //= d
        d += 2
    if h > 1:
        result *= F(h-1, h-2)
    return result


def ranked(p, sites, weights, width):
    freq = Counter(q for _,q,_ in sites)
    labels = sorted(freq)
    powers = [q**SEPARATION for q in labels]
    targets = [bisect_left(powers,p*u) for u in powers]
    cut = {q:labels[j] if j<len(labels) else p for q,j in zip(labels,targets)}
    # A true equality q2^512=p*q1^512 is impossible for prime p.
    assert all(j==len(labels) or powers[j]>p*u for u,j in zip(powers,targets))
    values = []
    for field in ('low','high','count'):
        units = [freq[q]*(1 if field=='count' else weights[q][field=='high']) for q in labels]
        sums = [0,*accumulate(units)]
        total = sums[-1]
        largest = max((sums[j]-sums[i] for i,j in enumerate(targets)),default=0)
        sep = 2*sum(a*(total-sums[j]) for a,j in zip(units,targets))
        assert sep >= (total-largest)**2
        if field=='count':
            values.append(sep)
        else:
            denom = width*WEIGHT_SCALE
            values.append((F(total,denom),F(largest,denom),F(sep,denom**2)))
    return cut,values[0],values[1],values[2]


def block_test(p, sites, weights, cut, width):
    """Crossing fixed blocks [1/8,3/8], [5/8,7/8] of a full test interval."""
    unit = width//8
    if unit==0:
        return None
    groups = [Counter(q for i,q,_ in sites if a*unit<i<=b*unit)
              for a,b in [(1,3),(5,7)]]
    lab = sorted(weights)
    fields = []
    for side in (0,1):
        # Work with the two integer approximating measures separately.
        mass = [[g[q]*weights[q][side] for q in lab] for g in groups]
        sums = [[0,*accumulate(x)] for x in mass]
        targets = [bisect_left(lab,cut[q]) for q in lab]
        high = [max((s[j]-s[i] for i,j in enumerate(targets)),default=0) for s in sums]
        far = sum(mass[0][i]*(sums[1][-1]-sums[1][j])+
                  mass[1][i]*(sums[0][-1]-sums[0][j]) for i,j in enumerate(targets))
        assert 4*far >= (sums[0][-1]-high[0])*(sums[1][-1]-high[1])
        fields.append(F(far,(2*unit*WEIGHT_SCALE)**2))
    assert fields[1]-fields[0]<F(1,10**15)
    return above(*fields,F(118,1000)**2)


def counted(p, fs, sampled=False):
    h = len(fs)
    lp = log_floor(p)
    w = marked_weights(p,{f[0] for f in fs if len(f)==2},lp)
    sites = [(i,f[0],f[1]) for i,f in enumerate(fs,1) if len(f)==2 and f[0] in w]
    assert all(q*q < p < r*r and p+i==q*r for i,q,r in sites)
    cut,low,high,ordered = ranked(p,sites,w,h)
    assert max(b-a for a,b in zip(low,high)) < F(1,10**15)
    height = (p+h)**SEPARATION < p**(SEPARATION+1)
    primes = sum(len(f)==1 for f in fs)
    stats = Counter(windows=1, sites=len(sites), ordered=ordered, empty=not primes,
                    height=height, cap_exceeded=above(low[1],high[1],CAP),
                    weighted_pass=above(low[2],high[2],FAILURE),
                    masses_pass=above(low[0],high[0],F(48621,100000)))
    n2 = F(lp**2,h*h*SCALE*SCALE),F((lp+1)**2,h*h*SCALE*SCALE)
    stats['raw_pass'] = above(ordered*n2[0],ordered*n2[1],FAILURE)
    cross = block_test(p,sites,w,cut,h)
    if cross is not None:
        stats.update(blocks=1,blocks_pass=cross)
    # The asymptotic statement only uses even lags; isolate finite exceptions.
    if sampled:
        shifts = sorted(set(range(2,257,2)) |
                        {2*((h-1)*j//256) for j in range(1,129)})
        shifts = [s for s in shifts if 0<s<h]
        lookup = {i:(q,r) for i,q,r in sites}
        pairs = Counter()
        for s in shifts:
            for i,q,r in sites:
                other = lookup.get(i+s)
                if other is not None:
                    q2,r2 = other
                    if max(q,q2) >= cut[min(q,q2)]:
                        assert r!=r2 and gcd(p+i,p+i+s)==1 and height
                        pairs[s] += 1
        # Global exact coprimality from height, independent of the sampled lags.
        coprime = ordered
        stats['sampled_lags'] = len(shifts)
    else:
        pairs = Counter()
        same = odd = 0
        weighted_check = [0,0]
        for j,(i,q,r) in enumerate(sites):
            for k in range(j):
                ii,qq,rr = sites[k]
                if (q>=cut[qq] if q>=qq else qq>=cut[q]):
                    if p in RECORDS:
                        assert gcd(p+i,p+ii)==(r if r==rr else 1)
                        assert max(q,qq)**SEPARATION > p*min(q,qq)**SEPARATION
                        for idx in (0,1):
                            weighted_check[idx] += 2*w[q][idx]*w[qq][idx]
                    if rr==r:
                        same += 1
                    else:
                        pairs[i-ii] += 1
                        odd += (i-ii)%2
        assert ordered == 2*(sum(pairs.values())+same)
        if p in RECORDS:
            assert [F(v,(h*WEIGHT_SCALE)**2) for v in weighted_check]==[low[2],high[2]]
        assert not height or not same
        coprime = ordered-2*same
        stats.update(shared_r=same,odd_pairs=odd)
        shifts = range(2,h,2)
    stats['coprime_pass'] = above(coprime*n2[0],coprime*n2[1],FAILURE)
    if not sampled:
        assert sum(pairs[s] for s in shifts)*2 + 2*stats['odd_pairs']==coprime
    rough = sum(1<<i for i,f in enumerate(fs) if f[0]**6>p)
    best_num,best_den = 0,1
    rich = 0
    for s in shifts:
        rough_count = (rough & (rough>>s)).bit_count()
        assert rough_count >= pairs[s]
        g = singular(s)
        a,b = rough_count*g.denominator,g.numerator
        if a*best_den>best_num*b:
            best_num,best_den=a,b
        rich += above(F(pairs[s]*lp*lp,SCALE*SCALE*h),
                      F(pairs[s]*(lp+1)**2,SCALE*SCALE*h),RICH)
    if not sampled:
        stats['even_lags'] = len(shifts)
        stats['occupied_even_lags'] = sum(pairs[s]>0 for s in shifts)
    stats['rich_even_lags'] = rich
    stats['has_rich_lag'] = bool(rich)
    upper_ratio = F(best_num*(lp+1)**2,best_den*h*SCALE**2)
    return stats, (primes,len(sites),ordered,coprime,low[2],low[1],rich,upper_ratio)


def main():
    assert (F(48621,100000)-CAP)**2>FAILURE
    assert (F(52633,100000)-CAP)**2>F(7635,100000)
    assert (F(2895,10**6)/1153)**2/4>F(1,10**12)
    assert (F(7,10000)/1153)**2/5>F(1,10**14)
    # Round each nonnegative singular-square term upwards by < 10^-12.
    upper = 0
    endpoint = 1+isqrt(4*BIG)
    for i in range(1,endpoint+1):
        term = singular(i)**2*10**12
        upper += -(-term.numerator//term.denominator)
        assert upper < 4*i*10**12
    print('singular square prefix bounds',endpoint,'final upper mean',float(F(upper,endpoint*10**12)))
    primes = primes_to(11_010_000)
    low_candidates, _ = select_deficient(primes)
    deficient = set()
    for p in low_candidates:
        h = 1+isqrt(4*p)
        idx = bisect_left(primes,p)
        pi = bisect_left(primes,p+h+1)-idx-1
        lp=log_floor(p)
        if not above(F(pi*lp,h*SCALE),F(pi*(lp+1),h*SCALE),SCREEN):
            deficient.add(p)
    assert len(deficient)==68
    groups={'nine':set(RECORDS), 'all1000..20000':{p for p in primes if 1000<=p<=20000},
            'P/N<.73948':deficient}
    totals = {(k,v):Counter() for k in groups for v in ('full','interior')}
    maximum = {key:(F(0),0) for key in totals}
    for p in sorted(set.union(*groups.values(),{BIG})):
        assert p==BIG or p in primes[bisect_left(primes,p):bisect_left(primes,p)+1]
        if p==BIG:
            assert all(p%q for q in primes_to(isqrt(p)))
        h = isqrt(4*p)+1
        fs = factor_interval(p,h)
        gap = next(k for k,f in enumerate(fs) if len(f)==1)
        for tag,part in [('full',fs),('interior',fs[:gap])]:
            stats,row = counted(p,part,sampled=(p==BIG and tag=='full'))
            for name,starts in groups.items():
                if p in starts:
                    totals[name,tag].update(stats)
                    maximum[name,tag]=max(maximum[name,tag],(row[-1],p))
            if p in RECORDS or p==BIG:
                print(p,tag,len(part),*row[:4],*[f'{float(x):.7f}' for x in row[4:6]],
                      row[6],f'{float(row[7]):.6f}', 'sampled',stats['sampled_lags'])
    for key,c in totals.items():
        v,p=maximum[key]
        print(key,dict(c),'max rough normalized by singular',float(v),'at',p)


if __name__=='__main__':
    main()

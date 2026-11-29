"""B1_44. Weighted genuine cofactor rows in the first floor(log log p) unit-log bands.

Run python3 -B research/scratch/b1_44_cofactor_bands.py. Raw cofactor labels j
are all integers; the separate prime-index experiment has its own reciprocal
reference. A gap interior uses the strict antipodal arcs for its own length.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import accumulate
from math import exp, isqrt

from b1_23_richert_gate import RECORDS, SCALE
from b1_24_rough_gate import log_floor
from b1_25_transfer_gate import factor_interval, marked_weights
from b1_41_prime_divisor_cutoff import arcs
from b1_42_reciprocal_sample import mangoldt_sieve

LARGE = 9_000_000_001
GRID = 10**27
LIMIT = F(1, 20)


@lru_cache(None)
def exp_interval(k):
    """Rational Taylor enclosure. For the remainder the successive ratios are <1/2."""
    assert 0 <= k < 50
    term = total = F(1)
    for i in range(1,101):
        term *= F(k,i)
        total += term
    return total, total + 2*term*k/101


def endpoint(p, numerator, k, invert):
    """floor(p^(numerator/5)*exp(±k)), proved by fifth-power inequalities."""
    lo,hi = exp_interval(5*k)
    m = int(p**(numerator/5)*exp(-k if invert else k))
    if invert:
        assert m**5*hi <= p**numerator < (m+1)**5*lo
    else:
        assert m**5 <= p**numerator*lo <= p**numerator*hi < (m+1)**5
    return m


@lru_cache(None)
def cuts(p, rule="loglog"):
    logp = log_floor(p)
    K = 0
    if rule == "loglog":
        while exp_interval(K+1)[1]*SCALE <= logp:
            K += 1
        assert exp_interval(K)[1]*SCALE <= logp < logp+1 < exp_interval(K+1)[0]*SCALE
    elif rule == "power":
        while (K+1)**100 * SCALE**49 <= logp**49:
            K += 1
        assert K**100*SCALE**49 <= logp**49 < (logp+1)**49 < (K+1)**100*SCALE**49
    else:
        raise ValueError(rule)
    js = [endpoint(p,2,k,True) for k in range(K+1)]
    qs = [endpoint(p,3,k,False) for k in range(K+1)]
    return K,js,qs


def centered_pass(value, ref):
    low, high = value[0]-ref[1], value[1]-ref[0]
    assert high-low < F(1,10**14)
    if low >= -LIMIT and high <= LIMIT:
        return True,(low,high)
    assert low > LIMIT or high < -LIMIT
    return False,(low,high)


def partner_weights(p, factors):
    h = len(factors)
    qs = {f[0] for f in factors if len(f) == 2}
    entries = marked_weights(p,qs,log_floor(p))
    marks = [(i,entries[f[0]]) for i,f in enumerate(factors,1) if len(f)==2 and f[0] in entries]
    # Scaled positive weights all have the same factor, which cancels against W.
    W = [sum(w[s] for i,w in marks) for s in (0,1)]
    degrees = [[0]*(h+2) for _ in (0,1)]
    weights = [[0]*(h+1) for _ in (0,1)]
    extent = (3*h-1)//4-h//4
    for i,w in marks:
        aa = arcs(i,h)
        assert sum(b-a+1 for a,b in aa) == extent
        # The continuous arcs clipped to [0,h] have exact length h/2.
        length4 = sum(max(0,min(4*h,b)-max(0,a)) for a,b in
                      [(4*i-3*h,4*i-h),(4*i+h,4*i+3*h)])
        assert length4 == 2*h
        for s in (0,1):
            weights[s][i] = w[s]
            for a,b in aa:
                degrees[s][a] += w[s]
                degrees[s][b+1] -= w[s]
    for s in (0,1):
        prefix = list(accumulate(weights[s]))
        degrees[s] = list(accumulate(degrees[s]))
        # Independent query with integer distances 4|i-j| in (h,3h).
        for i in range(1,h+1):
            d0,d1 = h//4+1,(3*h-1)//4
            left_lo,left_hi = max(1,i-d1),min(h,i-d0)
            right_lo,right_hi = max(1,i+d0),min(h,i+d1)
            val = 0
            for a,b in [(left_lo,left_hi),(right_lo,right_hi)]:
                if b >= a:
                    val += prefix[b]-prefix[a-1]
            assert val == degrees[s][i]
        assert sum(degrees[s]) == extent*W[s]
    return W,degrees,extent


def weighted_mass(incidence, degree, W, h):
    low = high = 0
    for i,q,j in incidence:
        w = log_floor(q)
        low += degree[0][i]*w
        high += degree[1][i]*(w+1)
    return (F(low, h*W[1]*SCALE), F(high,h*W[0]*SCALE))


def harmonic(js):
    low = high = 0
    for j in js:
        low += GRID//j
        high += (GRID+j-1)//j
    return F(low,GRID), F(high,GRID)


def gate(p, factors, prime, rule="loglog"):
    h = len(factors)
    K,js,qs = cuts(p, rule)
    W,degree,extent = partner_weights(p,factors)
    if not W[0]:
        assert not W[1]
        return None
    all_links = set()
    shells = set()
    for i,f in enumerate(factors,1):
        for q in set(f):
            j = (p+i)//q
            if js[-1]<j<=js[0]:
                all_links.add((i,q,j))
            if qs[0]<q<=qs[-1]:
                shells.add((i,q,j))
    assert all(j>js[0] for i,q,j in shells-all_links)
    assert all(q>qs[-1] for i,q,j in all_links-shells)

    sublinks = set()
    band_values = []
    j_prime = [j for j in range(js[-1]+1,js[0]+1) if prime[j]]
    for k in range(K):
        band = set()
        for j in range(js[k+1]+1,js[k]+1):
            for q in range(p//j+1,(p+h)//j+1):
                if prime[q]:
                    band.add((j*q-p,q,j))
        # The factor scan and the row scan agree separately on each entire band.
        assert band == {u for u in all_links if js[k+1]<u[2]<=js[k]}
        assert sublinks.isdisjoint(band)
        sublinks.update(band)
        band_values.append(weighted_mass(band,degree,W,h))
    assert sublinks == all_links
    assert all(prime[q] and p<q*j<=p+h for i,q,j in all_links)
    mass = weighted_mass(all_links,degree,W,h)
    assert tuple(sum((v[s] for v in band_values),F(0)) for s in (0,1)) == mass
    prime_links = {u for u in all_links if prime[u[2]]}
    primemass = weighted_mass(prime_links,degree,W,h)
    shellmass = weighted_mass(shells,degree,W,h)
    har = harmonic(range(js[-1]+1,js[0]+1))
    phar = harmonic(j_prime)
    def ref(interval,scale):
        return tuple(v*scale for v in interval)
    half = F(1,2)
    arc = F(extent,h)
    abs_lower = abs_upper = F(0)
    for k, (mass_lo, mass_hi) in enumerate(band_values):
        ref_lo, ref_hi = harmonic(range(js[k+1]+1, js[k]+1))
        lo, hi = mass_lo - arc*ref_hi, mass_hi - arc*ref_lo
        abs_lower += max(F(0), lo, -hi)
        abs_upper += max(abs(lo), abs(hi))
    tests = {
        'absolute_band_sum':((abs_lower, abs_upper), (F(0), F(0))),
        'all_harm':(mass,ref(har,half)), 'all_arc':(mass,ref(har,arc)),
        'all_log':(mass,(K*half,)*2), 'all_log_arc':(mass,(K*arc,)*2),
        'prime_harm':(primemass,ref(phar,half)), 'prime_arc':(primemass,ref(phar,arc)),
        'factor_log':(shellmass,(K*half,)*2),
    }
    result = {k:centered_pass(v,r) for k,(v,r) in tests.items()}
    return result, dict(h=h,extent=extent,K=K,js=(js[-1],js[0]),rows=js[0]-js[-1],
                        prime_rows=len(j_prime),links=len(all_links),prime_links=len(prime_links),
                        fringe=len(shells^all_links),mass=float(mass[0]),half_harm=float(har[0]/2))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--bands', choices=('loglog', 'power'), default='loglog',
                        help='floor(log log p) or floor((log p)^(49/100))')
    rule = parser.parse_args().bands
    print('band rule', rule)
    # Abstract nonnegative shell masses, with no claim of actual prime incidences.
    # Every fixed band's error tends to zero, but the first K errors sum to one.
    for K in range(1,501):
        observed,reference = F(1,2)+F(1,K),F(1,2)
        assert K*(observed-reference) == 1
    _,cuts_j,_ = cuts(LARGE, rule)
    upper_q = (LARGE+isqrt(4*LARGE)+1)//(cuts_j[-1]+1)
    prime,_ = mangoldt_sieve(max(10_000_000,upper_q))
    sample = set()
    # Four decades, 32 equally spaced anchors in each. Take the least prime
    # >= each anchor. The last prime <= 10^7 supplies an upper endpoint.
    for d in range(3,7):
        for i in range(32):
            anchor = 10**d + 9*i*10**d//32
            p = prime.find(b'\x01',anchor)
            assert p>=anchor and p<10**(d+1)
            sample.add(p)
    sample.add(prime.rfind(b'\x01',0,10_000_001))
    assert len(sample)==129
    panels = {'records':set(RECORDS),'distributed':sample,'holdout':{LARGE}}
    unique = set.union(*panels.values())
    panels['unique'] = unique
    table = defaultdict(Counter)
    extremes = defaultdict(dict)
    for p in sorted(unique):
        assert all(p%q for q in range(2,isqrt(p)+1))
        fs = factor_interval(p,1+isqrt(4*p))
        gap = next(i for i,f in enumerate(fs) if len(f)==1)
        for name,factors in [('full',fs),('interior',fs[:gap])]:
            assert factors
            out = gate(p,factors,prime,rule)
            for panel,starts in panels.items():
                if p not in starts:
                    continue
                c = table[panel,name]
                c['attempts'] += 1
                if out is None:
                    c['W0'] += 1
                    continue
                tests, info = out
                c.update(eligible=1, K0=int(info['K']==0), arc0=int(info['extent']==0),
                         Jprime0=int(not info['prime_rows']),links=info['links'],
                         prime_links=info['prime_links'],fringe=info['fringe'])
                for test,(passed,iv) in tests.items():
                    c[test] += int(passed)
                    if info['K']:
                        c[test+'_Kpos'] += int(passed)
                    lo,hi = iv
                    old = extremes[panel,name].get(test)
                    extremes[panel,name][test] = ((lo,p) if old is None else min(old[0],(lo,p)),
                                                   (hi,p) if old is None else max(old[1],(hi,p)))
            if p in RECORDS or p==LARGE:
                if out is None:
                    print('start',p,name,'W=0')
                else:
                    tests,info = out
                    print('start',p,name,info,'errors', {k:round(float(iv[0]),8) for k,(ok,iv) in tests.items()})
    print('samples',sorted(sample))
    for key,c in table.items():
        print(key,dict(c))
        for test in ['all_harm','prime_harm']:
            if test in extremes[key]:
                lo,hi=extremes[key][test]
                print('range',key,test,round(float(lo[0]),8),lo[1],round(float(hi[0]),8),hi[1])
    print('All directed intervals compared exactly; error enclosure widths < 1e-14.')


if __name__=='__main__':
    main()

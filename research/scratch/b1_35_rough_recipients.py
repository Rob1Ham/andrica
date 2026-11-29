"""B1_35 exact recipient, divisor-row and common-label tests on ten prime starts."""
from collections import Counter
from fractions import Fraction as Q
from math import ceil, floor, isqrt

from b1_31_visible_cofactor_rows import LARGE, RECORDS, S, lg, power, primes, segment

# (name, gamma, kappa, first prime box, second prime box), exponents as fractions.
CASES = (
    ('A', Q(1,3), Q(1,6), (Q(17,100), Q(20,100)), (Q(21,100), Q(24,100))),
    ('B', Q(1,3), Q(1,4), (Q(26,100), Q(29,100)), (Q(32,100), Q(35,100))),
    ('C', Q(1,12), Q(41,100), (Q(414,1000), Q(430,1000)), (Q(438,1000), Q(46,100))),
)


def cutoff(p, x):
    return power(p, x.numerator, x.denominator)


def mass(counts):
    """Outward log-mass enclosure for a nonnegative multiplicity of each prime."""
    lower = sum(count*lg(r) for r, count in counts.items())
    return Q(lower, S), Q(lower + sum(counts.values()), S)


def decimal_interval(bounds, places=5):
    scale = 10**places
    return f'[{floor(scale*bounds[0])},{ceil(scale*bounds[1])}]/{scale}'


def transfer(p, h, M, K, box, terminal, selected):
    """Verify color-specific transfer as a formal identity in genuine prime logs."""
    if not selected:
        return None
    scale_lo, scale_hi = mass(terminal)
    source = Counter(r for q, s, r in selected)
    cap_lo, cap_hi = mass(source)
    factor = 1 + scale_lo/cap_hi, 1 + scale_hi/cap_lo
    assert cap_lo > 0 and factor[0] > 1
    assert factor[1] - factor[0] < Q(1, 10**12)
    # Every changing proper incidence has a composite cofactor; no semiprime
    # site or proper prime-index T_q can change. Confirm all truncated divisors.
    assert all(q != s and min(q, s) > K and q*s <= M and r not in (q,s)
               and p < q*s*r <= p+h for q,s,r in selected)
    assert all(d>K for q,s,r in selected for d in (q,s,q*s))
    for k in range(2, K+1):
        assert not any(q*s % k == 0 for q,s,r in selected)
    # In row 1 the gain (theta/cap)*sum(log r) equals theta symbolically.
    row_one = Counter(r for q,s,r in selected if 1 <= q*s <= M)
    assert row_one == source
    # What happens if all occurrences of each selected label receive the same
    # multiplier? Count extra and even incidences, before scaling by theta/cap.
    extra = Counter()
    even = Counter()
    singleton = Counter()
    for r, count in source.items():
        lo, top = p//r+1, (p+h)//r
        hi = min(M, top)
        assert hi >= lo and top-lo+1 >= count
        extra[r] = hi-lo+1-count
        assert extra[r] >= 0
        if top == lo:
            singleton[r] = count
        even[r] = hi//2 - (lo-1)//2
    if K>=2:
        assert all(even[r] <= extra[r] for r in source)
    if box in ('B', 'C') and p>=16:
        assert not singleton
        # Compact boxes place all hits of every changed label below M here.
        assert all((p+h)//r<=M and 2*even[r]>=source[r] for r in source)
    # Weighted lower coupling, even gain >= theta/2 iff cap<=2*unscaled even
    # mass. The per-label integer check above is stronger, with no log rounding.
    return (len(selected), len(source), sum(singleton.values()), sum(extra.values()),
            sum(even.values()), factor, (cap_lo/h,cap_hi/h), selected[0])


def whole_site_check(p, h, M, K, kappa, selected, terminal):
    """Each changed site now multiplies every prime divisor incidence there."""
    if not selected:
        return None
    site_factors = {q*s*r: tuple(sorted((q,s,r))) for q,s,r in selected}
    if kappa < Q(1,3):
        assert all(min(ff)>K for ff in site_factors.values())
        all_partners = Counter(r for n,ff in site_factors.items() for r in ff if n//r<=M)
        # Every alternative cofactor is a product of two primes above K.
        assert all(all((n//r) % k for k in range(2,K+1))
                   for n,ff in site_factors.items() for r in ff if n//r<=M)
        low,high = mass(all_partners)
        theta_l,theta_u = mass(terminal)
        return 1+theta_l/high, 1+theta_u/low
    assert len(site_factors) == len(selected)
    for q,s,r in selected:
        assert 2<=r<=K<q<s and s*r<=M and q*r<=M
        assert s*q >= r*r  # log q + log s >= 2 log r in row k=r
    return None


def actual(p):
    assert all(p%r for r in primes(isqrt(p)))
    h = 1+isqrt(4*p)
    fs = segment(p,h)
    Y = p+h
    terminal = Counter(p+i for i,row in enumerate(fs,1) if len(row)==1)
    assert terminal and all(r>h for r in terminal)
    # Test the endpoint theorem against every eligible prime factor, including
    # prime squares in the cofactor and any hit with H/2 < r <= H.
    quarter = cutoff(p,Q(1,4))
    rough_partners = 0
    possible = []
    triples = []
    for i,row in enumerate(fs,1):
        n = p+i
        if len(row)==3 and len(set(row))==3:
            for pos,r in enumerate(row):
                q,s = row[:pos]+row[pos+1:]
                triples.append((q,s,r))
        if len(row)<3:
            continue
        for r in set(row):
            cofactor = list(row)
            cofactor.remove(r)
            if min(cofactor) <= quarter:
                continue
            rough_partners += 1
            if Y//r == p//r + 1:
                possible.append((n,r,n//r))
    if p>=16:
        assert not possible
    result = []
    for tag,gamma,kappa,first,second in CASES:
        assert kappa < first[0] < first[1] < second[0] < second[1]
        assert first[1]+second[1] < 1-gamma
        K,M = cutoff(p,kappa),p//cutoff(p,gamma)
        lo,hi = (cutoff(p,e) for e in first)
        a,b = (cutoff(p,e) for e in second)
        selected = [(q,s,r) for q,s,r in triples if lo<q<=hi and a<s<=b and q*s<=M]
        assert len(set(selected))==len(selected)
        baseline = transfer(p,h,M,K,tag,terminal,selected)
        singles = [(q,s,r) for q,s,r in selected if Y//r == p//r+1]
        fixed = transfer(p,h,M,K,tag,terminal,singles)
        if fixed:
            assert fixed[2]==fixed[0] and fixed[3]==0
        whole = whole_site_check(p,h,M,K,kappa,selected,terminal)
        if baseline:
            n,labels,single,extra,even,factor,cap,example = baseline
            # Upper endpoints for the two positive log ratios give an exact
            # comparator for C/4, where C is the fixed box reciprocal mass.
            one, two = first[1]/first[0], second[1]/second[0]
            log_upper = lambda x: Q(lg(x.numerator)+1-lg(x.denominator), S)
            assert cap[0] > log_upper(one)*log_upper(two)/4
            assert 2*mass(terminal)[0] > h and mass(terminal)[1] < 2*h
            print('box',tag,'p',p,'K M',K,M,'hits labels singleton extra even',
                  n,labels,single,extra,even,'mult',decimal_interval(factor),
                  'capacity/H',decimal_interval(cap),'triple',example,
                  'singleton mult',decimal_interval(fixed[5]) if fixed else '-',
                  'whole-site mult',decimal_interval(whole) if whole else 'positive lift violates rows')
        else:
            print('box',tag,'p',p,'K M',K,M,'no recipient')
        result.append((len(selected),len(singles)))
    print('full',p,'width',h,'primes',len(terminal),'quarter-rough composite incidences',
          rough_partners,'singleton exceptions',possible,flush=True)
    return result,rough_partners,len(possible)


if __name__ == '__main__':
    total = Counter()
    for p in (*RECORDS,LARGE):
        choices,rough,exceptions = actual(p)
        for (tag,*_), (n,s) in zip(CASES,choices):
            for key,value in [('incidences',n),('single hits',s),('occupied',n>0),('can use singles',s>0)]:
                total[tag,key] += value
        if p>=16:
            total['endpoint', 'sites with partner counted by incidence'] += rough
            total['endpoint','counterexamples'] += exceptions
    assert [total[t,'occupied'] for t in 'ABC'] == [5,5,4]
    assert [total[t,'incidences'] for t in 'ABC'] == [272,204,96]
    assert [total[t,'single hits'] for t in 'ABC'] == [272,0,0]
    assert total['endpoint', 'sites with partner counted by incidence'] == 23239
    assert total['endpoint','counterexamples'] == 0
    print('totals',dict(total))

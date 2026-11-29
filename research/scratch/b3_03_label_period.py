"""Exact proper-prime covers and finite rough counts for B3_03.

Run with python3 -B research/scratch/b3_03_label_period.py.
The full-window product uses the least prime of each rough composite.
Gap-interior products minimize the integer product of all distinct labels.
"""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import factorial, isqrt, prod

RECORDS = (7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733)
CASES = ((F(1, 5), F(162186, 100000)), (F(1, 4), F(108022, 100000)),
         (F(117, 400), F(16467, 100000)), (F(299, 1000), F(2119, 100000)))
SCALE = 10**18


@lru_cache(None)
def log_bounds(n):
    with localcontext() as ctx:
        ctx.prec = 60
        x = Decimal(n).ln()
        floor = (F(x.next_minus())*SCALE).__floor__()
        if n == 1:
            return 0, 0
        assert (F(x.next_plus())*SCALE).__floor__() == floor
        return floor, floor+1


def log_ratio(r):
    lo, hi = log_bounds(r.numerator)
    dlo, dhi = log_bounds(r.denominator)
    return F(lo-dhi, SCALE), F(hi-dlo, SCALE)


def coefficient_gates():
    # Convexity bounds the midpoint and trapezoidal errors for integral(1/x).
    n = 10000
    harmonic_lo = F(sum(SCALE//i for i in range(1,n+1)), SCALE)
    harmonic_hi = harmonic_lo + F(n, SCALE)
    gamma_lo = harmonic_lo-log_ratio(F(n))[1]-F(1,2*n)
    gamma_hi = harmonic_hi-log_ratio(F(2*n+1,2))[0]
    assert 0 < gamma_lo < gamma_hi < 1
    exp_lo = sum((-gamma_hi)**i/factorial(i) for i in range(20))
    exp_hi = sum((-gamma_lo)**i/factorial(i) for i in range(21))
    canon = (F(20,3)*exp_lo-4*log_ratio(F(683,351))[1],
             F(20,3)*exp_hi-4*log_ratio(F(683,351))[0])
    ordinary = (4*log_ratio(F(3,2))[0]-F(2,3),
                4*log_ratio(F(3,2))[1]-F(2,3))

    def residual(base, v):
        xlo, xhi = log_ratio(v/(F(1,2)-v))
        return base[0]-F(8,3)*xhi, base[1]-F(8,3)*xlo

    for base, left, right in [(ordinary, F(29430203,10**8), F(29430204,10**8)),
                              (canon, F(29995447,10**8), F(29995448,10**8))]:
        assert residual(base,left)[0] > 0 > residual(base,right)[1]
    assert 4*log_ratio(F(3,2))[0] > CASES[0][1]
    for v,c in CASES[1:]:
        assert residual(canon, v)[0] > c
    assert residual(ordinary,F(117,400))[0] > F(39638,10**6)
    # Check where the canonical box numerator M log(s-1)-Delta changes sign.
    for v, positive in [(F(29064,100000),True),(F(29066,100000),False)]:
        a,b = log_ratio(F(117,200)/v - 1)
        if positive:
            assert F(359139,100000)*a > F(4556,100000)
        else:
            assert F(359140,100000)*b < F(4554,100000)


@lru_cache(None)
def labels(n):
    rest = n
    fs = []
    k = 2
    while k*k <= rest:
        if rest%k == 0:
            fs.append(k)
            while rest%k == 0:
                rest //= k
        k = k+1 if k==2 else k+2
    if rest>1:
        fs.append(rest)
    return tuple(fs) if fs != [n] else ()


def cutoff_floor(p, v):
    guess = int(p**float(v))
    # The float only chooses a starting probe. Exact integers fix/verify it.
    power = p**v.numerator
    while guess**v.denominator > power:
        guess -= 1
    while (guess+1)**v.denominator <= power:
        guess += 1
    return guess


def power_bounds(p, v):
    lo, hi = log_bounds(p)
    with localcontext() as ctx:
        ctx.prec = 60
        multiplier = Decimal(v.numerator)/Decimal(v.denominator*SCALE)
        a = (Decimal(lo)*multiplier).exp().next_minus()
        b = (Decimal(hi)*multiplier).exp().next_plus()
    return F(a),F(b)


def min_product(sites, brute=False):
    """Price of a label q is its integer factor q in the objective product."""
    hits = {}
    for i,n in enumerate(sites):
        for q in labels(n):
            hits[q] = hits.get(q,0) | (1<<i)
    keep = {}
    for q,mask in sorted(hits.items()):
        if not any(mask & other == mask for other in keep.values()):
            keep[q] = mask
    cols = [tuple(q for q,mask in keep.items() if mask>>i&1) for i in range(len(sites))]
    full = (1<<len(sites))-1

    @lru_cache(None)
    def solve(mask):
        if not mask:
            return 1
        cand = min((col for i,col in enumerate(cols) if mask>>i&1),key=len)
        return min(q*solve(mask & ~keep[q]) for q in cand)

    ans = solve(full)
    chosen = tuple(q for q in keep if ans%q==0)
    assert ans == prod(chosen) and all(any(n%q==0 for q in chosen) for n in sites)
    checked = False
    if brute and len(hits)<=12:
        # Enumerate *all* surviving and dominated labels independently of DP.
        alt = min(prod(sub) for k in range(len(hits)+1) for sub in combinations(hits,k)
                  if all(any(n%q==0 for q in sub) for n in sites))
        assert alt == ans
        checked = True
    return ans, chosen, checked


def adversarial_checks():
    # An actual prime hole contributes to rough mass but buys no proper label.
    assert not labels(3) and cutoff_floor(2,F(1,5))==1
    assert min_product([])[0]==1
    # The prime-free interior of the 47--53 gap has five sites. Its square
    # 49 has one label, 7, although floor(5/7)=0.
    interior = list(range(48,53))
    assert all(labels(n) for n in interior) and labels(49)==(7,)
    assert min_product([49])[0]==7 and len(interior)//7==0


def run(starts, name):
    stats = {}
    for p in starts:
        H = isqrt(4*p)+1
        ns = list(range(p+1,p+H+1))
        assert not labels(p)
        gap = next(n-p for n in ns if not labels(n))
        all_gap, selected_gap, checked = min_product(ns[:gap-1],True)
        for v,c in CASES:
            z = cutoff_floor(p,v)
            zl,zh = power_bounds(p,v)
            for width,L in [('full',H),('gap',gap-1)]:
                count = stats.setdefault((v,width),Counter())
                sites = ns[:L]
                holes = sum(not labels(n) for n in sites)
                hard = [n for n in sites if labels(n) and labels(n)[0]>z]
                rough = holes+len(hard)
                if width=='gap':
                    cost,qs,cross = min_product(hard,True)
                    assert holes==0 and cost<=all_gap
                    count['brute optimum'] += cross
                    count['brute all gap'] += checked
                else:
                    qs = tuple(sorted({labels(n)[0] for n in hard}))
                    cost = prod(qs)
                cap = 1+(L-1)//(z+1)
                freq = Counter(q for n in hard for q in labels(n))
                observed_cap = max(freq.values(),default=0)
                assert observed_cap<=cap and all(q>z for q in qs)
                assert not hard or ((len(qs)*observed_cap>=len(hard)) and
                       cost>=(z+1)**((len(hard)+cap-1)//cap))
                assert all(any(n%q==0 for q in qs) for n in hard)
                if width=='gap':
                    large_cost = prod(q for q in selected_gap if q>z)
                    assert large_cost>=cost
                pl,ph = log_bounds(p)
                ml,mh = log_bounds(cost)
                # Direct comparison with a downward rounded eventual rough
                # coefficient. For the period burden add back actual prime holes.
                for key,lo,hi in [('rough',F(rough*pl,L*SCALE),F(rough*ph,L*SCALE)),
                        ('period', (holes*pl+cap*ml/v)/(L*SCALE),
                                   (holes*ph+cap*mh/v)/(L*SCALE))]:
                    assert hi-lo < F(1,10**14) and (hi<c or lo>=c)
                    count[key+' fails'] += hi<c
                sieve_cap = 2/(F(1,2)-v)
                lower = observed_cap*zl*pl/(L*SCALE)
                upper = observed_cap*zh*ph/(L*SCALE)
                assert upper-lower < F(1,10**12) and (upper<=sieve_cap or lower>sieve_cap)
                count['sieved per-label cap fails'] += lower>sieve_cap
                lower = F(holes*pl,L*SCALE) + sieve_cap*ml/(v*zh*ph)
                upper = F(holes*ph,L*SCALE) + sieve_cap*mh/(v*zl*pl)
                assert upper-lower < F(1,10**12) and (upper<c or lower>=c)
                count['sieved period fails'] += upper<c
                count['cases'] += 1
                count['positive residual'] += bool(hard)
                count['holes present'] += holes>0
                if name=='records' and v==F(117,400):
                    print(width,p,L,z,rough,holes,len(qs),observed_cap,cap,cost.bit_length(),
                          'all-gap-min' if width=='gap' else 'selected', all_gap if width=='gap' else '-')
    for (v,width),row in stats.items():
        print(name,str(v),width,dict(row))


if __name__=='__main__':
    coefficient_gates()
    adversarial_checks()
    print('width p length floor-cutoff rough holes rough-labels max-hits cap rough-product-bits product-all')
    run(RECORDS,'records')
    run([p for p in range(1000,20001) if not labels(p)],'dense')

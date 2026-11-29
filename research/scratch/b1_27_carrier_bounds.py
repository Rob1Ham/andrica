"""B1_27. Certify semiprime cofactor caps and test the same-start complement.

Run python3 -Bu research/scratch/b1_27_carrier_bounds.py from the repository
root. All window predicates and numerical comparisons use rational enclosures.
"""
from bisect import bisect_right
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, comb, factorial, gcd, isqrt, prod

from b1_23_richert_bounds import A, log_bounds
from b1_23_richert_gate import RECORDS, SCALE, primes_to, root_floor
from b1_24_rough_gate import HOLDOUT, log_floor
from b1_25_candidate_gate import select_deficient
from b1_25_transfer_gate import BIG_START, factor_interval, marked_weights
from b1_26_cofactor_gate import MEAN, add, scale, subtract
from b1_26_richert_gate import PAIR_WITNESS


WEDGES = tuple(map(F, ('.4', '.41', '.46', '.477')))
BOX = 'box'
HARM = 10**26
BUDGET = subtract((F('3.23'), F('3.23')), MEAN)


def multiplier(v):
    # A=1/2-2v/3, then A=1-2v. Expression is 2(1-v)/A-1.
    return 2+3/(3-4*v) if v <= F(3, 8) else 1/(1-2*v)


@lru_cache(None)
def integrand(v, raw):
    logs = log_bounds(6*v-1)
    return scale(logs, (multiplier(v)+int(raw))/v)


def fourth_derivative_bound(raw):
    # f(v)=m(v) log(6v-1)/v, separately on each piece in [1/3,.48].
    # Reciprocal derivative bounds follow directly by differentiating 1/x.
    # For m=1/(1-2v) its denominator is >=1/25. For m=2+3/(3-4v)
    # the denominator is >=3/2, giving smaller bounds for orders 0..4.
    log_d = [1]+[factorial(i-1)*6**i for i in range(1,5)]
    inverse_d = [factorial(i)*3**(i+1) for i in range(5)]
    m_d = [factorial(i)*2**i*25**(i+1) for i in range(5)]
    m_d[0] += int(raw)
    h_d = [sum(comb(i,j)*log_d[j]*inverse_d[i-j] for j in range(i+1))
           for i in range(5)]
    return sum(comb(4,j)*m_d[j]*h_d[4-j] for j in range(5))


def integral_segment(lo, hi, raw):
    assert F(1,3) <= lo < hi <= F('.48') and not lo < F(3,8) < hi
    # Composite Simpson on an even number of equal rational subintervals.
    n = 2*ceil(5000*(hi-lo))
    step = (hi-lo)/n
    lower = upper = 0
    for i in range(n+1):
        weight = 1 if i in (0,n) else 2 if i%2 == 0 else 4
        a,b = integrand(lo+i*step,raw)
        lower += weight*(a*HARM).__floor__()
        upper += weight*ceil(b*HARM)
    error = (hi-lo)*step**4*fourth_derivative_bound(raw)/180
    return lower*step/(3*HARM)-error, upper*step/(3*HARM)+error


def certify():
    cuts = sorted(set(WEDGES) | {F(3,8), A, F('.4131591'), F('.4131592'),
                                 F('.4734510'), F('.4734511'),
                                 F('.4776485'), F('.4776486')})
    caps, raw_caps = {}, {}
    bound, raw_bound, left = (F(0),F(0)), (F(0),F(0)), F(1,3)
    for u in cuts:
        bound = add(bound, integral_segment(left,u,False))
        raw_bound = add(raw_bound, integral_segment(left,u,True))
        caps[u] = bound
        raw_caps[u] = raw_bound
        print('u', str(u), 'signed / raw cap enclosures',
              *(f'{float(x):.11f}' for x in (*bound,*raw_bound)))
        left = u
    for target, lo, hi in ((F('.197'),F('.4131591'),F('.4131592')),
                           (F(1),F('.4776485'),F('.4776486'))):
        assert caps[lo][1] < target < caps[hi][0]
    assert raw_caps[F('.4734510')][1] < 1 < raw_caps[F('.4734511')][0]
    assert raw_caps[F('.46')][1] < F('.724518')
    logs = log_bounds(F(18,17))
    caps[BOX] = scale((logs[0]**2,logs[1]**2), F(51,26))
    assert caps[BOX][1] < F('.006408512') and caps[F('.46')][1] < F('.629804')
    assert caps[F('.4')][1] < F('.133748') and caps[F('.41')][1] < F('.180292')
    return caps


def rough_cut(p):
    lp = log_floor(p)
    bound = lp//(4*SCALE)
    assert (lp+1)//(4*SCALE) == bound
    return prod(primes_to(bound))


def rough_references(starts):
    # For each finite rough cutoff accumulate the reciprocal reference once.
    groups = defaultdict(list)
    for p in starts:
        groups[rough_cut(p)].append((p//root_floor(p,1,3),p))
    refs = {}
    for modulus, rows in groups.items():
        last, total, count = 1, 0, 0
        for m,p in sorted(rows):
            for j in range(last+1,m+1):
                if gcd(j,modulus) == 1:
                    total += HARM//j
                    count += 1
            refs[p] = F(total,HARM), F(total+count,HARM)
            last = m
    return refs


def cofactor_families(p, wedges=WEDGES):
    # The unordered product is a unique index. No diagonal squares are in
    # the tested family. Its two factors both exceed p^(1/6).
    floors = {u: root_floor(p,u.numerator,u.denominator) for u in wedges}
    low = root_floor(p,1,6)
    top = max(floors.values())
    box_bottom,box_top = root_floor(p,17,100),root_floor(p,9,50)
    primes = primes_to(top//(low+1))
    sets = {name:set() for name in (BOX,*wedges)}
    for i,s in enumerate(primes):
        if s*s >= top:
            break
        if s <= low:
            continue
        for t in primes[i+1:bisect_right(primes,top//s)]:
            j = s*t
            assert j not in sets[wedges[-1]]
            for u in wedges:
                if j <= floors[u]:
                    sets[u].add(j)
            if box_bottom < s and t <= box_top:
                sets[BOX].add(j)
    return sets


def q_reference(indices):
    total = sum(HARM//j for j in indices)
    return F(total,HARM), F(total+len(indices),HARM)


def normalized(log_sum, hits, h):
    return F(log_sum,h*SCALE),F(log_sum+hits,h*SCALE)


def observe(p, h, rough_ref, wedges=WEDGES, factored=None, families=None):
    modulus = rough_cut(p)
    z = root_floor(p,1,3)
    m_max = p//z
    lp = log_floor(p)
    weights = marked_weights(p,primes_to(isqrt(p)),lp)
    coeff = {}
    for q,(lo,hi) in weights.items():
        lq = log_floor(q)
        assert gcd(q,modulus) == 1 and q <= m_max
        coeff[q] = (lo*SCALE//(15093*(lp+1-lq)),
                    -(-hi*SCALE//(15093*(lp-lq-1))))
    marked_ref = (F(sum(lo//q for q,(lo,_) in coeff.items()),SCALE),
                  F(sum(-(-hi//q) for q,(_,hi) in coeff.items()),SCALE))
    if families is None:
        families = cofactor_families(p,wedges)
    if factored is None:
        factored = factor_interval(p,h)
    assert len(factored) == h
    hits = defaultdict(list)
    rough_log = rough_count = marked_lo = marked_hi = prime_count = 0
    for fs in factored:
        prime_count += len(fs) == 1
        n = prod(fs)
        for r in set(fs):
            j = n//r
            if not 2 <= j <= m_max or gcd(j,modulus) != 1:
                continue
            lr = log_floor(r)
            rough_log += lr
            rough_count += 1
            if j in coeff:
                clo,chi = coeff[j]
                marked_lo += clo*lr
                marked_hi += chi*(lr+1)
            if j in families[wedges[-1]]:
                assert len(fs) == 3 and fs[0] < fs[1] and fs[-1] == r and r*r > p
                hits[j].append(r)
    rough = subtract(normalized(rough_log,rough_count,h),rough_ref)
    marked = subtract((F(marked_lo,h*SCALE**2), F(marked_hi,h*SCALE**2)),marked_ref)
    joint = add(scale(rough,3),marked)
    result = {}
    for name,indices in families.items():
        partners = [r for j in indices for r in hits[j]]
        if p in RECORDS and indices:
            # Independent prime-interval check of all eligible divisor rows.
            primes = primes_to((p+h)//min(indices))
            expected = [r for j in indices for r in
                        primes[bisect_right(primes,p//j):bisect_right(primes,(p+h)//j)]]
            assert sorted(expected) == sorted(partners)
        wedge = subtract(normalized(sum(map(log_floor,partners)),len(partners),h),
                         q_reference(indices))
        result[name] = len(indices),len(partners),wedge,subtract(joint,scale(wedge,3))
    return prime_count,result


def failed(bounds, cutoff):
    if bounds[1] <= cutoff[0]:
        return False
    assert bounds[0] > cutoff[1], (bounds,cutoff)
    return True


def report(label, starts, rows, caps):
    print(label,'starts',len(starts),'empty',sum(rows[p][0]==0 for p in starts))
    for name in (BOX,*WEDGES):
        budget = subtract(BUDGET,scale(caps[name],3))
        values = [rows[p][1][name] for p in starts]
        carrier_fail = [p for p,(_,_,w,_) in zip(starts,values) if failed(w,caps[name])]
        comp_fail = [p for p,(_,_,_,c) in zip(starts,values) if failed(c,budget)]
        joint_fail = [p for p,(_,_,w,c) in zip(starts,values)
                      if failed(add(scale(w,3),c),BUDGET)]
        maximum = max((w[1],p) for p,(_,_,w,_) in zip(starts,values))
        width = max(max(w[1]-w[0],c[1]-c[0]) for _,_,w,c in values)
        assert width < F(1,10**13)
        print(' ',name,'windows with rows / hits',sum(n>0 for n,_,_,_ in values),
              sum(k>0 for _,k,_,_ in values),'cap / complement failures',
              len(carrier_fail),len(comp_fail),'actual joint failures',len(joint_fail),
              'rows / hits summed over starts',sum(n for n,_,_,_ in values),
              sum(k for _,k,_,_ in values),'max and p',f'{float(maximum[0]):.9f}',maximum[1],
              'complement cutoff',f'{float(budget[0]):.9f}',flush=True)


def main():
    caps = certify()
    primes = primes_to(11_000_001+isqrt(4*11_000_000))
    deficient,population = select_deficient(primes)
    primary = sorted(set(RECORDS)|set(primes[bisect_right(primes,999):bisect_right(primes,10000)]))
    holdout = primes[bisect_right(primes,HOLDOUT[0]-1):bisect_right(primes,HOLDOUT[1])]
    groups = [('low full',deficient),('records full',RECORDS),('primary full',primary),
              ('holdout full',holdout),('large 1',[BIG_START]),('large 2',[PAIR_WITNESS])]
    starts = sorted({p for _,ps in groups for p in ps})
    for p in (BIG_START,PAIR_WITNESS):
        assert all(p%q for q in primes_to(isqrt(p)))
    refs = rough_references(starts)
    print('density screen',population,'selected',len(deficient),flush=True)
    full = {p: observe(p,1+isqrt(4*p),refs[p]) for p in starts}
    for label,ps in groups:
        report(label,ps,full,caps)
    for label,ps in [('primary gap interiors',primary),('holdout gap interiors',holdout)]:
        gaps = {p:observe(p,primes[bisect_right(primes,p)]-p-1,refs[p]) for p in ps}
        assert all(row[0] == 0 for row in gaps.values())
        report(label,ps,gaps,caps)


if __name__ == '__main__':
    main()

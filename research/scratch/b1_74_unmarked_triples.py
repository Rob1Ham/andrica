"""B1_74. Replace prime mass on actual unmarked triple sites, with a finite cap.

Run with --details for every start and width. The cap is 300 extra units per
recipient. Each disjoint window comparison uses its own weights. Calculations
are exact integers or outward log enclosures from B1_55 and B1_63.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import isqrt

from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import LARGE, RECORDS, S, lg
from b1_42_reciprocal_sample import mangoldt_sieve
from b1_55_pair_debit import G, add, flip, site
from b1_62_quarter_divisors import integer_root
from b1_63_marked_composites import classify

CAP = 300


def scale(interval, factor):
    return interval[0]*factor, interval[1]*factor


def normalized(interval, p, h):
    products = [x*y for x in interval for y in (lg(p), lg(p)+1)]
    return F(min(products), h*S*G), F(max(products), h*S*G)


def above(interval, limit):
    if interval[0] > limit:
        return True
    assert interval[1] <= limit
    return False


def gate(p, h, factorizations):
    sixth = integer_root(p, 6)
    marked = integer_root(p**19, 100)
    middle = integer_root(p**271, 1000)
    a_low, a_high = integer_root(p**57, 200), integer_root(p**3, 10)
    b_low, b_high = integer_root(p**31, 100), integer_root(p**8, 25)
    first_edge = integer_root(p**29, 100)
    second_edge = integer_root(p**157, 500)
    small_power = integer_root(p**23, 50)
    recipients = []
    primes = []
    J, T, Z = (0, 0), (0, 0), (0, 0)
    for i, fs in enumerate(factorizations[:h]):
        n = p+i+1
        if len(fs) == 1:
            primes.append(n)
        if fs[0] <= sixth or len(set(fs)) != len(fs):
            continue
        marks = [x for x in fs if x <= marked]
        j = classify(n, fs, marks)
        J = add(J, j)
        if len(fs) == 3 and len(marks) == 1:
            T = add(T, flip(j))
        if len(fs) in (2, 4):
            Z = add(Z, site(n, fs, False)[0]['credit_deleted'])
        if len(fs) == 3 and a_low < fs[0] <= a_high and b_low < fs[1] <= b_high:
            assert fs[0] > middle and not marks and j[0] >= G
            assert sum(a_low < a <= a_high for a in fs) == 1
            recipients.append((n, fs, j))

    moved = min(len(primes), CAP*len(recipients))
    weight = F(moved, len(recipients)) if recipients else F(0)
    increase = (0, 0)
    pair_increase = 0
    small_log_gain = (0, 0)
    for n, fs, j in recipients:
        increase = add(increase, scale(j, weight))
        pair_increase += weight * int(fs[0] <= first_edge and fs[1] <= second_edge)
        included = [a for a in fs if a <= small_power]
        small_log_gain = add(small_log_gain, scale((sum(map(lg,included)),
                                                    sum(map(lg,included))+len(included)), weight))
    assert weight*len(recipients) == moved and 0 <= weight <= CAP
    assert all(n > small_power and n > b_high for n in primes)
    assert increase[0] >= G*moved and 0 <= pair_increase <= moved
    P = len(primes)-moved
    post = add(J, increase)
    values = dict(J=J, model_J=post, upper=add(J,T), model_upper=add(post,T),
                  model_P_plus_Z=add((P*G, P*G),Z), gain=increase)
    scores = {key:normalized(iv,p,h) for key,iv in values.items()}
    assert all(hi-lo < F(1,10**14) for lo,hi in scores.values())
    check_j, check_upper = F(2796,1000), F(2826,1000)
    # Move at most floor(.06N) units for the second calibration. Certify its
    # integer cutoff from both directed logarithm endpoints.
    small_cap = int(F(3*h*S, 50*(lg(p)+1)))
    assert small_cap == int(F(3*h*S, 50*lg(p)))
    partial = min(moved, small_cap)
    partial_gain = scale(increase, F(partial, moved)) if moved else (0, 0)
    partial_j = normalized(add(J, partial_gain), p, h)
    partial_upper = normalized(add(add(J, T), partial_gain), p, h)
    stats = Counter(windows=1, primes=len(primes), recipients=len(recipients), moved=moved,
                    active=int(moved>0), partial_moved=partial, partial_active=int(partial>0),
                    partial_J_fail=int(above(partial_j, check_j)),
                    partial_upper_fail=int(above(partial_upper, check_upper)), fully_deleted=int(bool(primes) and P==0),
                    upper_genuine_fail=int(above(scores['upper'],check_upper)),
                    upper_model_fail=int(above(scores['model_upper'],check_upper)),
                    J_genuine_fail=int(above(scores['J'],check_j)),
                    J_model_fail=int(above(scores['model_J'],check_j)),
                    new_upper_fail=int(not above(scores['upper'],check_upper)
                                       and above(scores['model_upper'],check_upper)),
                    lower_pass=int(above(scores['model_P_plus_Z'],F(255,1000))))
    stats['joint_witness'] = int(P==0 and moved>0 and stats['lower_pass'] and stats['new_upper_fail'])
    scores.update(partial_J=partial_j, partial_upper=partial_upper)
    means = {k:round(float((x+y)/2),8) for k,(x,y) in scores.items()}
    return stats, means, (float(weight), float(pair_increase),
                          round(float(sum(small_log_gain)/(2*h*S)),8))


def continuum_checks():
    lower = F(15,1000)*F(1,100)/(F(3,10)*F(32,100)*F(405,1000))
    additions = [F(6,100)*w/(lower*a*b) for w,a,b in [
        (F(1,100),F(31,100),F(38,100)), (F(15,1000),F(285,1000),F(38,100)),
        (F(1,100),F(285,1000),F(31,100))]]
    levels = [F(625,1000)-F(285,1000), F(625,1000)-F(31,100), 1-2*F(38,100)]
    assert all(F(342,100)+d < 2/L for d,L in zip(additions,levels))
    top = F(39,100)
    def level(t):
        return F(5,8)-t if t<=F(3,8) else 1-2*t
    cost = F(0)
    for n in range(271,390):
        a,b = F(n,1000),F(n+1,1000)
        cost += ((top-a)**2-(top-b)**2)/min(a*level(a), b*level(b))
    cost /= 3*top-1
    assert cost < F(861,1000)
    print('limiting normalized recipient density at least', float(lower),
          'added rough-slab density times exponent at most', [float(d) for d in additions],
          'balanced triple upper coefficient below', float(cost)+1e-14)


def main():
    continuum_checks()
    options = ArgumentParser(description=__doc__)
    options.add_argument('--details', action='store_true')
    details = options.parse_args().details
    flags, _ = mangoldt_sieve(10_000_000)
    sample={flags.find(b'\x01',10**d+9*i*10**d//32) for d in range(3,7) for i in range(32)}
    starts = sample | set(RECORDS) | {flags.rfind(b'\x01',0,10_000_001),10_000_019,1_300_000_003,LARGE}
    assert len(starts)==141
    totals=defaultdict(Counter)
    for p in sorted(starts):
        h=1+isqrt(4*p)
        fs=factor_interval(p,h)
        interior=next(i for i,f in enumerate(fs) if len(f)==1)
        for kind,width in [('full',h),('gap',interior)]:
            stats,values,diagnostics=gate(p,width,fs)
            totals[kind].update(stats)
            if details or p in set(RECORDS) | {LARGE}:
                print('case',p,kind,width,dict(stats),values,
                      'extra weight, narrow pair gain, small log gain/H',diagnostics)
    for k,stats in totals.items():
        print('total',k,dict(stats))


if __name__ == '__main__':
    main()

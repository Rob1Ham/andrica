"""Check the B1_76 balanced semiprime site transfer at the 141 B1_64 starts."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import isqrt

from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import LARGE, RECORDS
from b1_42_reciprocal_sample import mangoldt_sieve
from b1_55_pair_debit import G, add, flip, overlap, site
from b1_62_quarter_divisors import integer_root
from b1_63_marked_composites import classify
from b1_74_unmarked_triples import above, normalized, scale

CAP = 19
ZERO = (0,0)
J_LIMIT = F(2796,1000)
UPPER_LIMIT = F(2826,1000)
LOWER_LIMIT = F(255,1000)


def gate(p, h, factorizations, labels):
    sixth = integer_root(p,6)
    marked = integer_root(p**19,100)
    small = integer_root(p**23,50)
    nprime = raw = 0
    J = T = Z = ZERO
    contributions = []
    for index, fs in enumerate(factorizations[:h]):
        n = p+index+1
        nprime += len(fs) == 1
        raw += len(set(fs) & labels)
        if fs[0] <= sixth or len(set(fs)) != len(fs):
            continue
        marks = [r for r in fs if r<=marked]
        j = classify(n,fs,marks)
        J = add(J,j)
        if len(fs)==3 and len(marks)==1:
            T = add(T,flip(j))
        if len(fs) not in (2,4):
            continue
        z = site(n,fs,False)[0]['credit_deleted']
        Z = add(Z,z)
        if len(fs)==2 and fs[0] in labels:
            assert fs[1] not in labels and fs[0]>small and not marks
            assert overlap(j, add((G,G),z))
            contributions.append(z)
    # Count the unmarked raw prime-divisor incidences a second way.
    assert raw == sum((p+h)//q-p//q for q in labels)
    nrec = len(contributions)
    moved = min(nprime, CAP*nrec)
    extra = F(moved,nrec) if nrec else F(0)
    assert nrec*extra==moved and 0<=extra<=CAP
    Z_gain = scale(tuple(map(sum, zip(*contributions))) if nrec else ZERO,extra)
    J_gain = add((moved*G,moved*G),Z_gain)
    model_J, model_Z = add(J,J_gain),add(Z,Z_gain)
    left = nprime-moved
    raw_gain = sum((extra for _ in contributions), F(0))
    assert raw_gain==moved
    # Each floor discrepancy has absolute value <1 for nonempty prime ranges.
    # Bound the reciprocal reference with outward fixed-point arithmetic.
    unit = 10**26
    ref_low = sum(h*unit//q for q in labels)
    ref_high = ref_low+len(labels)
    raw_error = (F(raw)-F(ref_high,unit),F(raw)-F(ref_low,unit))
    assert max(map(abs,raw_error))<=len(labels)
    model_raw_error = add(raw_error,(raw_gain,raw_gain))
    raw_violation = above(model_raw_error, len(labels)) or above(flip(model_raw_error),len(labels))
    scores = {k:normalized(val,p,h) for k,val in {
        'J':J, 'model_J':model_J, 'J+T':add(J,T), 'model_J+T':add(model_J,T),
        'P+Z':add((nprime*G,nprime*G),Z),
        'model_P+Z':add((left*G,left*G),model_Z),'Z_gain':Z_gain,
        'raw_gain':(moved*G,moved*G)}.items()}
    assert all(hi-lo<F(1,10**14) for lo,hi in scores.values())
    old_j, new_j = above(scores['J'],J_LIMIT), above(scores['model_J'],J_LIMIT)
    old_upper = above(scores['J+T'],UPPER_LIMIT)
    new_upper = above(scores['model_J+T'],UPPER_LIMIT)
    lower = above(scores['model_P+Z'],LOWER_LIMIT)
    stats = Counter(windows=1,primes=nprime,sites=nrec,moved=moved,
                    active=int(moved>0),fully_deleted=int(nprime>0 and left==0),
                    genuine_J_fail=int(old_j),model_J_fail=int(new_j),
                    new_J_fail=int(new_j and not old_j),genuine_upper_fail=int(old_upper),
                    model_upper_fail=int(new_upper),new_upper_fail=int(new_upper and not old_upper),
                    lower_pass=int(lower),active_lower_pass=int(moved>0 and lower),
                    joint_zero_prime_witness=int(nprime>0 and left==0 and new_upper and lower),
                    raw_floor_bound_violations=int(raw_violation))
    return stats,scores,(len(labels),raw,raw+moved,extra)


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--details',action='store_true')
    options=parser.parse_args()
    primes,_=mangoldt_sieve(10_000_000)
    sample={primes.find(b'\x01',10**s+9*i*10**s//32) for s in range(3,7) for i in range(32)}
    sample.add(primes.rfind(b'\x01',0,10_000_001))
    starts=sample|set(RECORDS)|{10_000_019,1_300_000_003,LARGE}
    assert len(starts)==141
    totals=defaultdict(Counter)
    for p in sorted(starts):
        H=1+isqrt(4*p)
        factorizations=factor_interval(p,H)
        gap=next(i for i,fs in enumerate(factorizations) if len(fs)==1)
        low,high=integer_root(p**12,25),integer_root(p**247,500)
        labels={q for q in range(low+1,high+1) if primes[q]}
        for kind,h in (('full',H),('gap',gap)):
            stats,scores,details=gate(p,h,factorizations,labels)
            totals[kind].update(stats)
            if p in RECORDS or p==LARGE or options.details:
                print(p,kind,'h',h,'stats',dict(stats),'normalized',
                      {k:round(float((a+b)/2),10) for k,(a,b) in scores.items()},
                      'labels,raw before/after,extra weight',details)
    for kind,stats in totals.items():
        print('total',kind,dict(stats))
    print('All raw divisor counts agree by factorization and floor enumeration; score widths <1e-14.')


if __name__=='__main__':
    main()

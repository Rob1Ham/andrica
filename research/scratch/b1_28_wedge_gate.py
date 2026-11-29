"""Gate 0 on the full semiprime wedge j<=sqrt(p), with the same-start remainder.

One exact factorization per distinct start supplies full and gap measurements.
Run python3 -Bu research/scratch/b1_28_wedge_gate.py from the repository root.
"""
from bisect import bisect_right
from fractions import Fraction as F
from math import isqrt

from b1_23_richert_bounds import log_bounds
from b1_23_richert_gate import RECORDS, primes_to, root_floor
from b1_24_rough_gate import HOLDOUT, log_floor
from b1_25_candidate_gate import select_deficient
from b1_25_transfer_gate import BIG_START, factor_interval
from b1_26_cofactor_gate import add, scale, subtract
from b1_26_richert_gate import PAIR_WITNESS
from b1_27_carrier_bounds import (BOX, BUDGET, cofactor_families, failed, normalized,
                                  observe, q_reference, rough_references)
from b1_28_packed_rectangles import certify


LIMIT = F(1,2)
SIGNED_CAP, RAW_CAP = F('.834'), F('.982')
REMAINDER_CAP = subtract(BUDGET,(3*SIGNED_CAP,3*SIGNED_CAP))


def check_widening(base_raw):
    eta = F(1,100_000)
    a = F(1,6)-eta
    top = LIMIT-2*a
    assert 4*a > LIMIT and a < F(1,6) < top < F(1,4)
    # One factor in [a,1/6] distinguishes the semiprime strip. For three
    # factors bounded below by a, each lies in [a,top]. At exponent x in
    # either distinguished range, (1+x)/2 <= 3/4-x/2 and v<=1/2, giving
    # level (1+x)/2-v >= a/2. Thus 2(1-v)/level <= 4/a.
    assert (1+top)/2 <= F(3,4)-top/2 and (1+a)/2-LIMIT == a/2
    strip_mass = eta*(LIMIT-2*a)/a**2
    triple_mass = log_bounds(top/a)[1]**3
    strip,triples = (4/a)*strip_mass,(4/a)*triple_mass
    assert strip < F('.001440432063') and triples < F('.000000000140')
    assert base_raw+strip+triples < F('.982630')
    print('eta=1e-5: strip, triples, total added and full raw upper (rounded)',
          *(f'{float(q):.14f}' for q in (strip,triples,strip+triples,base_raw+strip+triples)))


def check_old_model(factored, families, result):
    p,h = PAIR_WITNESS,len(factored)
    count,(distinct,inclusive) = result
    indices = families[BOX]
    assert indices == {53*59,53*61,59*61} and indices <= families[LIMIT]
    hits = [(f[0]*f[1],f[2]) for f in factored if len(f)==3 and f[0]*f[1] in indices]
    assert {j for j,_ in hits} == indices
    recipients = [r for _,r in hits]
    assert len(recipients) == len(set(recipients)) == 8 and min(recipients) > h
    assert count == 8287
    # Each recipient has exactly one incidence. A common increment
    # P log(p) / sum(log r) adds exactly the removed model mass to these rows.
    original = normalized(sum(map(log_floor,recipients)),len(recipients),h)
    shift = normalized(count*log_floor(p),count,h)
    incr = shift[0]/original[1],shift[1]/original[0]
    assert 1607 < 1+incr[0] <= 1+incr[1] < 1608
    for name,row in (('distinct',distinct),('with squares',inclusive)):
        raw = row[2]
        reweighted = add(raw,shift)
        assert raw[1] < RAW_CAP < reweighted[0] and reweighted[1]-reweighted[0] < F(1,10**13)
        print('old model',p,name,'P, H',count,h,'raw / added / new raw (rounded)',
              *(f'{float(x[0]):.12f}' for x in (raw,shift,reweighted)),flush=True)


def measure(p, factored, rough_ref, families, square_set):
    h = len(factored)
    pi, parts = observe(p,h,rough_ref,(LIMIT,),factored,families)
    nrows,nhits,wedge,complement = parts[LIMIT]
    raw = add(wedge,q_reference(families[LIMIT]))
    joint = add(scale(wedge,3),complement)
    # The square-index rows have the same cofactor upper sieve and total
    # reciprocal mass tending to zero. Include their finite mass explicitly.
    hits = [f[2] for f in factored if len(f)==3 and f[0]==f[1] and f[0]**2 in square_set]
    observed_squares = normalized(sum(map(log_floor,hits)),len(hits),h)
    squares = subtract(observed_squares,q_reference(square_set))
    inclusive = (nrows+len(square_set), nhits+len(hits), add(raw,observed_squares),
                 add(wedge,squares),subtract(complement,scale(squares,3)),joint)
    distinct = nrows,nhits,raw,wedge,complement,joint
    return pi, (distinct,inclusive)


def report(name,starts,results):
    print(name,'starts / empty',len(starts),sum(results[p][0]==0 for p in starts))
    for which,tag in enumerate(('distinct','with squares')):
        rows = [results[p][1][which] for p in starts]
        print(' ',tag,'nonempty rows / hits',sum(n>0 for n,*_ in rows),
              sum(k>0 for _,k,*_ in rows),'row and hit totals',
              sum(r[0] for r in rows),sum(r[1] for r in rows))
        thresholds = [(RAW_CAP,RAW_CAP),(SIGNED_CAP,SIGNED_CAP),REMAINDER_CAP,BUDGET]
        counts = [sum(failed(r[col],cut) for r in rows) for col,cut in enumerate(thresholds,2)]
        widths = [hi-lo for r in rows for lo,hi in r[2:]]
        assert max(widths) < F(1,10**13)
        print('  failures raw / signed / fixed remainder / actual joint',*counts)
        for col,label in ((2,'raw'),(3,'signed'),(4,'remainder'),(5,'joint')):
            low,pmin = min((r[col][0],p) for r,p in zip(rows,starts))
            high,pmax = max((r[col][1],p) for r,p in zip(rows,starts))
            print('  ',label,'extrema (rounded) / starts',
                  f'{float(low):.9f}',pmin,f'{float(high):.9f}',pmax)


def main():
    signed,reference = certify(LIMIT,512)
    assert signed[1] < SIGNED_CAP and signed[1]+reference[1] < RAW_CAP
    check_widening(signed[1]+reference[1])
    print('raw, signed, fixed remainder, joint thresholds',
          float(RAW_CAP),float(SIGNED_CAP),float(REMAINDER_CAP[0]),float(BUDGET[0]),flush=True)
    primes = primes_to(11_000_001+isqrt(4*11_000_000))
    low,populations = select_deficient(primes)
    primary = sorted(set(RECORDS)|set(primes[bisect_right(primes,999):bisect_right(primes,10000)]))
    holdout = primes[bisect_right(primes,HOLDOUT[0]-1):bisect_right(primes,HOLDOUT[1])]
    groups = [('low',low),('records',RECORDS),('primary',primary),('holdout',holdout),
              ('extra 1',[BIG_START]),('extra 2',[PAIR_WITNESS])]
    starts = sorted({p for _,group in groups for p in group})
    refs = rough_references(starts)
    print('screen',populations,'selected',len(low),'deduplicated audit',len(starts),flush=True)
    full,interiors = {},{}
    for p in starts:
        h = 1+isqrt(4*p)
        factored = factor_interval(p,h)
        families = cofactor_families(p,(LIMIT,))
        square_set = {s*s for s in primes_to(root_floor(p,1,4)) if s**6>p}
        assert families[LIMIT].isdisjoint(square_set)
        full[p] = measure(p,factored,refs[p],families,square_set)
        if p == PAIR_WITNESS:
            check_old_model(factored,families,full[p])
        width = next(i for i,f in enumerate(factored) if len(f)==1)
        assert width > 0
        interiors[p] = measure(p,factored[:width],refs[p],families,square_set)
        assert interiors[p][0] == 0
    for name,group in groups:
        report(name+' full',group,full)
        report(name+' gap interiors',group,interiors)


if __name__ == '__main__':
    main()

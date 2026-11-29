"""Certify the clipped Richert and two-prime credits, then test actual windows."""

from bisect import bisect_right
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import comb, isqrt, prod

from b1_23_richert_bounds import A, B, D, LAMBDA, RIGHT, log_bounds
from b1_23_richert_gate import RECORDS, SCALE, primes_to, root_floor
from b1_24_rough_gate import HOLDOUT, log_floor, signed_mass
from b1_25_candidate_gate import select_deficient
from b1_25_transfer_gate import BIG_START, factor_interval, marked_weights


PAIR_TOP = F(3, 20)
PAIR_WITNESS = 9_000_000_001
TEST_BOUND = F('.24338')


def certificate():
    # Partial fractions for the clipping credit. Both log coefficients are positive.
    clip = 4/(A-B)*(B*log_bounds(B/D)[0] + (1-B)*log_bounds((1-B)/(1-D))[0])
    assert clip > F('.00164051517')
    pair_level = F(3, 10)
    for t in (2*D, 2*PAIR_TOP):
        assert F(1, 4) <= t <= F(3, 10)
        assert F(3, 4) - 3*t/2 >= pair_level
    assert PAIR_TOP < B and 7*D > 1 and 2 < pair_level/D < 3
    pair = log_bounds(PAIR_TOP/D)[0]**2 * log_bounds(pair_level/D-1)[0]/(3*pair_level)
    assert pair > F('.00003561805')
    # Conservative previously certified B1_24 component bounds.
    base = F('3.74296961') - F('2.25037148')/LAMBDA - F('.01218945') - 128*(F(1,2)-RIGHT)
    assert base+clip+pair > F('.24338026') > TEST_BOUND
    print('certified lower coefficients (rounded display):',
          *(f'{float(v):.12f}' for v in (base,clip,pair,base+clip+pair)))


@lru_cache(None)
def exact_power(q, exponent):
    return q**exponent


def check_prime_reweighting(p, h, factored, prime_count, middle_lower):
    """Find all prime partners of the semiprime indices in the finite model."""
    recipients = set()
    pairs = set()
    max_index = p//root_floor(p, 1, 3)
    for offset, fs in enumerate(factored, 1):
        if len(fs) != 3:
            continue
        s, t, r = fs
        if s < t and s**100 > p**17 and t**50 <= p**9:
            assert prod(fs) == p+offset and s**6 > p
            assert r > h and s*t <= max_index and r not in recipients
            recipients.add(r)
            pairs.add((s,t))
    assert len(recipients) == 8 and len(pairs) == 3
    assert not any(r in recipients for fs in factored if len(fs) == 2 for r in fs)
    assert middle_lower > F('.9')
    log_mass = sum(log_floor(r) for r in recipients)
    lp = log_floor(p)
    # A common increment P log(p)/T on these locations adds exactly P log(p).
    incr_lo = F(prime_count*lp, log_mass+len(recipients))
    incr_hi = F(prime_count*(lp+1), log_mass)
    assert 1607 < 1+incr_lo <= 1+incr_hi < 1608
    print('common prime weights:', len(recipients), 'prime locations with indices',
          sorted(pairs), 'new weight between 1607 and 1608; genuine middle mass/N',
          f'{float(middle_lower):.9f}')


def observe(p):
    h = 1+isqrt(4*p)
    lp = log_floor(p)
    z = 1
    p117 = p**117
    while (z+1)**800 <= p117:
        z += 1

    # To avoid raising a prime to the 54800th power, resolve the boundary
    # in the small rational log enclosures. No ambiguous comparison is accepted.
    @lru_cache(None)
    def charge(q):
        if q*q >= p or exact_power(q,274) >= p117:
            return 0, 0
        lq = log_floor(q)
        if 54800*(lq+1) <= 8307*lp:
            return 1, 0
        assert 54800*lq > 8307*(lp+1)
        # Charge times 15093 log p equals 23400 log p - 54800 log q.
        return 2, lq

    pair_primes = {q for q in primes_to(isqrt(p+h)) if q**20 <= p**3 and q**800 > p117}
    semis = Counter()
    stats = Counter()
    factored = factor_interval(p,h)
    for fs in factored:
        stats['entries'] += 1
        if len(fs) == 1:
            stats['primes'] += 1
        if len(fs) == 2:
            semis[fs[0]] += 1
        if fs[0] < z:
            continue
        distinct = set(fs)
        k = len(distinct & pair_primes)
        pairs = comb(k,2)
        stats['rough pair sites'] += pairs > 0
        stats['rough pair incidences'] += pairs
        assert k <= 6 and (k < 2 or pairs <= 3*(k-1))
        # For primes and semiprimes the modified score is exactly the clipped
        # support weight: the larger factor has zero charge and k <= 1.
        if len(fs) <= 2:
            assert pairs == 0 and charge(fs[-1])[0] == 0
            continue
        square_exception = any(q == r and charge(q)[0] != 0 for q,r in zip(fs,fs[1:]))
        stats['square exception sites (three or more factors)'] += square_exception
        # 3*15093*log(p) times the signed score plus pair credit.
        cp = (3+pairs)*15093
        log_lo = log_hi = 0
        for q in distinct:
            region, lq = charge(q)
            if region == 1:
                cp -= 3*15093
            elif region == 2:
                cp -= 3*23400
                log_lo += 3*54800*lq
                log_hi += 3*54800*(lq+1)
        lo = cp*(lp + int(cp < 0)) + log_lo
        hi = cp*(lp + int(cp > 0)) + log_hi
        if hi > 0:
            assert lo > 0
            stats['positive scores on composites with three or more factors'] += 1
            stats['positive scores outside square exceptions'] += not square_exception
            # On a discarded square-divisor site the score is always at most one.
            assert hi <= 3*15093*lp or (cp == 3*15093 and not log_hi)

    w = marked_weights(p,semis,lp)
    marked = Counter({q:semis[q] for q in w})
    lower, upper = signed_mass(marked,0,w,lp,h)
    if p == PAIR_WITNESS:
        check_prime_reweighting(p, h, factored, stats['primes'], lower)
    lower += F(stats['primes']*lp,SCALE*h)
    upper += F(stats['primes']*(lp+1),SCALE*h)
    assert upper-lower < F(1,10**17)
    assert lower > TEST_BOUND or upper <= TEST_BOUND
    stats['lower coefficient failures'] = int(upper <= TEST_BOUND)
    stats['empty windows'] = int(stats['primes'] == 0)
    stats['windows'] = 1
    return stats, lower


def report(label,starts):
    total = Counter()
    least = None
    for p in starts:
        stats, lower = observe(p)
        total.update(stats)
        if least is None or lower < least[0]:
            least = (lower,p)
    print(label, dict(total), 'lowest normalized P+W_m (rounded), start',
          f'{float(least[0]):.9f}',least[1], flush=True)


if __name__ == '__main__':
    certificate()
    primes = primes_to(11_000_001+isqrt(4*11_000_000))
    selected, population = select_deficient(primes)
    print('screened',population,'selected',len(selected))
    report('all low-density starts',selected)
    report('nine records',RECORDS)
    report('ordinary holdout',primes[bisect_right(primes,HOLDOUT[0]-1):bisect_right(primes,HOLDOUT[1])])
    for p in (BIG_START,PAIR_WITNESS):
        assert all(p % q for q in primes_to(isqrt(p)))
        report(f'single prime {p}',[p])
    p = PAIR_WITNESS
    r = 10_011_163
    assert all(r % q for q in primes_to(isqrt(r)))
    assert 29**800 > p**117 and 31**20 <= p**3
    offset = 29*31*r-p
    assert offset == 35_536 and 0 < offset <= 1+isqrt(4*p)
    print('explicit rough triple', p, '+', offset, '= 29 * 31 *',r)

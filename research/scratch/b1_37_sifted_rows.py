"""Finite gates for sifted cofactor rows. Run from the repo root with Python 3."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt

from b1_31_visible_cofactor_rows import LARGE, RECORDS, S, lg, power, primes, segment

QS = (1, 3, 15, 105, 1155)
PAIRS = ((1, 3, 1, 4), (1, 12, 41, 100))


def divisor_signs(q):
    terms = {1: 1}
    for r in primes(q):
        if q % r == 0:
            terms.update({d*r: -s for d, s in terms.items()})
    return terms


@lru_cache(None)
def marker(q, b=1):
    period = (2**b)*q
    scale = 2**(b-1)
    coeff = Counter()
    for d, s in divisor_signs(q).items():
        coeff[d] += s
        coeff[2*d] -= s
        coeff[(2**b)*d] -= scale*s
    coeff = {d: s for d, s in coeff.items() if s}
    prefix = [0]
    for j in range(1, period+1):
        f = int(gcd(j, q) == 1) * ((j % 2) - scale*(j % (2**b) == 0))
        assert f == sum(value for d, value in coeff.items() if j % d == 0)
        prefix.append(prefix[-1]+f)
    assert prefix[-1] == 0 and prefix[1] == 1
    return period, prefix, coeff


def interval_sum(mark, x, m):
    period, prefix, _ = mark
    return prefix[(x+m) % period] - prefix[x % period]


def variance_gate():
    counts = Counter()
    for q in QS:
        totient = sum(gcd(x, q) == 1 for x in range(q))
        v = Fraction(totient, q)
        rough = [0]
        for j in range(1, q+1):
            rough.append(rough[-1]+int(gcd(j, q) == 1))
        for m in sorted(set(range(min(q+2, 70))) | {q-1, q, q+1, 2*q+3}):
            def gprefix(t):
                return (t//q)*totient+rough[t % q]
            g2 = sum((gprefix(x+m)-gprefix(x))**2 for x in range(q))
            assert Fraction(g2, q)-(m*v)**2 <= 2*m*v
            counts['rough variance'] += 1
            for b in (1, 3):
                mark = marker(q, b)
                period = mark[0]
                second = Fraction(sum(interval_sum(mark, x, m)**2 for x in range(period)), period)
                bound = (5 if b == 1 else 4*(1+2**(b-1))**2)*m*v
                assert second <= bound
                counts['signed variance'] += 1
                if b == 3 and q % 15 == 0:
                    assert all(interval_sum(mark, j-1, 1) == 0 for j in range(2, 7))
            for d in divisor_signs(q):
                # Exact form of Parseval, by counts per residue class modulo d.
                counts_d = [(m+d-1-i)//d for i in range(d)]
                assert d*sum(x*x for x in counts_d)-m*m == (m%d)*(d-m%d)
                counts['Dirichlet kernel'] += 1
    print('Exact variance tests', dict(counts), flush=True)


def bounded_mark_gate():
    # B=2, W=2*3*5*7. The other sift primes are kept disjoint from W.
    R, W, phi = 105, 210, 48
    denominator = R-phi
    base = [(denominator if gcd(x, R) == 1 else -phi) * (x % 2)
            for x in range(W)]
    assert sum(base) == 0 and max(map(abs, base)) == denominator
    assert all(base[x] == 0 for x in range(0, W, 2))
    checks = 0
    for q in (1, 11, 143):
        period, prefix = W*q, [0]
        coeff = Counter()
        for d, s in divisor_signs(q).items():
            for even, sign in ((1, 1), (2, -1)):
                coeff[d*even] -= sign*s*phi
                for u, t in divisor_signs(R).items():
                    coeff[d*even*u] += sign*s*R*t
        for j in range(1, period+1):
            value = base[j % W] * (gcd(j, q) == 1)
            assert value == sum(c for d, c in coeff.items() if j % d == 0)
            prefix.append(prefix[-1]+value)
        assert prefix[-1] == 0 and prefix[1] == denominator
        v = Fraction(sum(gcd(x,q)==1 for x in range(q)),q)
        for m in (0,1,2,7,210,511,period+17):
            square = sum((prefix[(x+m) % period]-prefix[x])**2 for x in range(period))
            assert Fraction(square, period*denominator**2) <= 3*W*m*v
            checks += 1
    print('Bounded general mark: exact period entries, variance checks',
          W*(1+11+143), checks, flush=True)


def normalized(coeffs, h):
    low = sum(abs(w)*lg(r) for r, w in coeffs)
    width = sum(abs(w) for _, w in coeffs)
    result = Fraction(low, S*h), Fraction(low+width, S*h)
    assert result[1]-result[0] < Fraction(1, 10**15)
    return result


def phase_gate(p, h, prime_list, totals):
    for q in (1, 3, 15, 105):
        modulus = 2*q
        for length in range(6):
            lo = h//(length+1)
            hi = h//length if length else 2*h
            bins = Counter(p//r % modulus for r in prime_list if lo < r <= hi)
            width = hi-lo
            for d in (1, 2, 3, 5, 7, 11):
                # Exercise shifted floor differences, including integer endpoints.
                for t in range(lo//d+1, hi//d+1):
                    r = t*d
                    a = p//r % modulus
                    for j in (a, (a+1) % modulus):
                        exact = (p-j*r)//(modulus*r) - (p-(j+1)*r)//(modulus*r)
                        assert exact == (j == a)
                        totals['floor indicators'] += 1
            if sum(bins.values()) < 4*modulus:
                continue
            worst = max(bins.values())
            # Deliberately use finite constant 4; the theorem gives a larger
            # absolute leading constant and an error depending on this band.
            a = worst * modulus * lg(p)
            b = worst * modulus * (lg(p)+1)
            target = 4*width*S
            assert b <= target or a > target
            totals['populated histograms'] += 1
            totals['max exceeds 4-width test'] += a > target
            if p == LARGE and q == 105:
                print('large histogram Q,L,primes,max,4-width test', q, length, sum(bins.values()), worst, a <= target)


def site_data(p, h):
    # Independent factorization check at all records including the large start.
    assert len(segment(p-1, 1)[0]) == 1
    data = {}
    for n, factors in enumerate(segment(p, h), p+1):
        for r in set(factors):
            if r <= 2*h and n//r > 1:
                data.setdefault(r, []).append(n//r)
    return data


def arithmetic_gate():
    totals = Counter()
    for p in (*RECORDS, LARGE):
        h = 1 + isqrt(4*p)
        prime_list = primes(2*h)
        data = site_data(p, h)
        phase_gate(p, h, prime_list, totals)
        for ci, (a,b,c,d) in enumerate(PAIRS):
            M, K = p//power(p, a, b), power(p, c, d)
            result = []
            for q in QS:
                mark = marker(q)
                bounded, shared = [], []
                for r in prime_list:
                    x = p//r
                    m = max(0, min(M, (p+h)//r)-x)
                    # At the smallest starts 2H can exceed p. This finite
                    # gate counts proper cofactors only, as in the corollary.
                    if x == 0 and m:
                        x, m = 1, m-1
                    f = interval_sum(mark, x, m)
                    if p != LARGE:
                        observed = [j for j in data.get(r, ()) if j <= M]
                        assert len(observed) == m
                        assert sum((1 if j%2 else -1)*(gcd(j, q)==1) for j in observed) == f
                    elif m:
                        observed = data[r]
                        assert observed[0] == x+1 and observed[m-1] == x+m
                        assert m == len(observed) or observed[m] > M
                    assert abs(f) <= len(divisor_signs_cached(q))
                    if f:
                        bounded.append((r, f))
                        if m >= 2:
                            shared.append((r, f))
                    totals['prime columns'] += 1
                bounded_cap, shared_cap = normalized(bounded, h), normalized(shared, h)
                result.append((shared_cap, bounded_cap))
                applicable = max(mark[2]) <= K
                totals['Q-cutoff cases'] += 1
                totals['row-available cases'] += applicable
                if q == 1:
                    assert shared_cap[1] <= Fraction(1,2) or shared_cap[0] > Fraction(1,2)
                if q > 1:
                    base = result[0][0]
                    # Identical capacities can occur, including the empty set.
                    if shared_cap[0] > base[1]:
                        totals['shared exceeds unsifted'] += 1
                    elif shared_cap[1] < base[0]:
                        totals['shared below unsifted'] += 1
                # 0.3 is a diagnostic with no claimed finite onset.
                assert shared_cap[1] < Fraction(3,10) or shared_cap[0] > Fraction(3,10)
                totals['shared exceeds .3'] += shared_cap[0] > Fraction(3,10)
            def fmt(i):
                return ','.join(f'{float(row[i][0]):.5f}' for row in result)
            applicable_q = [q for q in QS if 2*q <= K]
            print('p H cfg K eligibleQ shared/H bounded2H/H', p, h, ci, K, applicable_q, fmt(0), fmt(1), flush=True)
    print('Finite arithmetic tests', dict(totals), flush=True)


@lru_cache(None)
def divisor_signs_cached(q):
    return divisor_signs(q)


def genuine_singleton_gate():
    """Check the one-sided true count at A=2, B=2, ell=3,5, without padding."""
    misses = Counter()
    for p in (*RECORDS, LARGE):
        h = 1+isqrt(4*p)
        terminal = []
        partners = {3: [], 5: []}
        for n, factors in enumerate(segment(p, h), p+1):
            if len(factors) == 1:
                terminal.append(n)
                continue
            for r in set(factors):
                j = n//r
                if r <= 2*h or j == 1 or j%2 == 0:
                    continue
                for ell in partners:
                    if j%ell == 0:
                        partners[ell].append(r)
        lo = sum(lg(r) for r in terminal)
        hi = lo+len(terminal)
        for ell, labels in partners.items():
            assert len(labels) == len(set(labels))
            lower = (ell-1)*sum(lg(r) for r in labels)
            upper = lower+(ell-1)*len(labels)
            assert lower >= hi or upper < lo
            fails = upper < lo
            misses[ell] += fails
            print('genuine terminal and (ell-1) partner mass/H', p, ell,
                  f'{lo/(S*h):.6f}', f'{lower/(S*h):.6f}', 'finite failure', fails)
    print('genuine unpadded failures over ten starts', dict(misses))


if __name__ == '__main__':
    variance_gate()
    bounded_mark_gate()
    arithmetic_gate()
    genuine_singleton_gate()

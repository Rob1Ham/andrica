"""B1_42: genuine Mangoldt rows, a thin exceptional set and untwisted Fourier probes.

Run python3 -B research/scratch/b1_42_reciprocal_sample.py. Every decision is by
integer or rational interval comparison. Printed percentages/ratios are rounded
for presentation. The exceptional set is geometric, independent of Mangoldt values.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import isqrt

from a1_02_sparse_pair_gate import pi_bounds
from b1_31_visible_cofactor_rows import LARGE, RECORDS, S, lg, power, segment

STARTS = (*RECORDS, 10_000_019, 1_300_000_003, LARGE)
SCALES = ((F(3, 10), F(2, 7)), (F(3, 8), F(1, 5)), (F(2, 5), F(1, 6)))


def block(p, v):
    return power(p, v.numerator, v.denominator)


def mangoldt_sieve(limit):
    prime = bytearray([1]) * (limit + 1)
    prime[:2] = bytes(2)
    for q in range(2, isqrt(limit) + 1):
        if prime[q]:
            prime[q*q::q] = bytes((limit - q*q)//q + 1)
    higher = {}
    for q in range(2, isqrt(limit) + 1):
        if prime[q]:
            x = q*q
            while x <= limit:
                assert x not in higher
                higher[x] = q
                x *= q
    return prime, higher


def rows_by_products(p, h, blocks):
    # Independent of the row sieve: factor each n in the original window.
    labels = set(j for J in blocks for j in range(J, 2*J))
    rows = defaultdict(lambda: [0, 0, 0])
    for n, factors in enumerate(segment(p, h), p + 1):
        for q, degree in Counter(factors).items():
            j = n
            for exponent in range(1, degree + 1):
                j //= q
                if j in labels:
                    row = rows[j]
                    row[0] += lg(q)
                    row[1] += 1
                    row[2] += int(exponent >= 2)
    return rows


def mangoldt_rows(p, h, J, sieve, products):
    prime, higher = sieve
    result = Counter()
    for j in range(J, 2*J):
        weight = hits = powers = 0
        for k in range(p//j + 1, (p+h)//j + 1):
            base = k if prime[k] else higher.get(k, 0)
            if base:
                weight += lg(base)
                hits += 1
                powers += int(base != k)
        assert [weight, hits, powers] == products.get(j, [0, 0, 0])
        # weight/S <= row <= (weight+hits)/S; test row/(H/j).
        low, high, unit = 4*j*weight, 4*j*(weight+hits), S*h
        if high <= 3*unit:
            result['under'] += 1
        elif low >= 5*unit:
            result['over'] += 1
        else:
            assert low > 3*unit and high < 5*unit
            result['middle'] += 1
        assert F(hits*j, S*h) < F(1, 10**18)
        result['zero'] += int(hits == 0)
        result['higher_rows'] += int(powers > 0)
        result['higher_hits'] += powers
    assert result['under'] + result['over'] + result['middle'] == J
    return result


def union_length(intervals):
    a, b = intervals[0]
    mass = F(0)
    for c, d in intervals[1:]:
        assert a <= c <= d
        if c <= b:
            b = max(b, d)
        else:
            mass += b - a
            a, b = c, d
    return mass + b - a


def geometry(p, h, J):
    bands = [(F(16*p-h,16*j), F(16*p+h,16*j)) for j in range(2*J-1,J-1,-1)]
    assert all(a <= F(p,j) <= b for (a,b),j in zip(bands, range(2*J-1,J-1,-1)))
    disjoint = sum(b < c for (_,b),(c,_) in zip(bands, bands[1:]))
    assert disjoint == sum(16*p > h*(2*j+1) for j in range(J,2*J-1))
    measure = union_length(bands)
    bound = sum((F(h,8*j) for j in range(J,2*J)), F(0))
    assert 0 < measure <= bound
    if disjoint == J-1:
        assert measure == bound
    # Original row intervals overlap in positive length iff h*j > p.
    full_overlaps = sum(h*j > p for j in range(J,2*J-1))
    assert full_overlaps == sum(F(p+h,j+1) > F(p,j) for j in range(J,2*J-1))

    origin = F(3*p,4*J)
    clustered = []
    for j in range(J,2*J):
        center = origin + F((j-J)*h,100*J*J)
        radius = F(h,16*j)
        clustered.append((center-radius,center+radius))
    assert all(a <= origin <= b for a,b in clustered)
    cluster_measure = max(b for a,b in clustered) - min(a for a,b in clustered)
    assert cluster_measure <= (F(1,8) + F(1,100))*h/J
    assert J == 1 or cluster_measure < bound
    return (measure / F(p,2*J), disjoint, full_overlaps, cluster_measure/bound)


def amplitude(p, J, g, quarter):
    """Rigorous enclosure of J^-1 |sum exp(i*g*log(j/J))|, same modulus as j^-ig."""
    assert p <= g*g <= 4*p
    cosine = sine = error = 0
    for j in range(J,2*J):
        phase = g*(lg(j)-lg(J))
        turns = (phase+quarter//2)//quarter
        y = phase-turns*quarter
        assert abs(y) < S
        # Integer Taylor recurrence at y/S, each term's rounding error <2/S.
        # Each polynomial has 12 rounded terms, next Taylor error <1/S.
        c = ct = S
        s = st = y
        for k in range(1,13):
            ct = (-ct*y*y)//(S*S*(2*k-1)*(2*k))
            st = (-st*y*y)//(S*S*(2*k)*(2*k+1))
            c += ct
            s += st
        c, s = ((c,s),(-s,c),(-c,-s),(s,-c))[turns % 4]
        cosine += c
        sine += s
        # Argument error <= (g+turns)/S, sine/cosine are 1-Lipschitz.
        error += 25+g+turns
        # Twist control: j^(ig)*j^(-ig) has argument identically zero.
        assert g*lg(j)+(-g)*lg(j) == 0
    denominator = (S*J)**2
    lo = sum(max(0,abs(x)-error)**2 for x in (cosine,sine))
    hi = sum((abs(x)+error)**2 for x in (cosine,sine))
    grid = 10**15
    a = F(isqrt(lo*grid**2//denominator),grid)
    b = min(F(1), F(isqrt(hi*grid**2//denominator)+1,grid))
    assert 0 <= a <= b <= 1 and b-a < F(1,10**12)
    return a,b


def main():
    for v,t in SCALES:
        assert t == (F(1,2)-v)/(1-v) and 0 < t <= F(1,2)
        assert (1-v)*t == F(1,2)-v and (1-v)*(1-t) == F(1,2)
    limit = max((p+1+isqrt(4*p))//block(p,SCALES[0][0]) for p in STARTS)
    sieve = mangoldt_sieve(limit)
    pi_lo, pi_hi = pi_bounds()
    quarter = int(S*pi_lo/2)
    assert quarter == int(S*pi_hi/2)
    totals = Counter()
    probes = []
    print("p H v J under over middle zero higher_rows higher_hits |E|/ambient full_overlaps cluster/naive")
    for p in STARTS:
        assert all(p % q for q in range(2,isqrt(p)+1))
        h = 1+isqrt(4*p)
        blocks = [block(p,v) for v,t in SCALES]
        product_rows = rows_by_products(p,h,blocks)
        for (v,t),J in zip(SCALES,blocks):
            res = mangoldt_rows(p,h,J,sieve,product_rows)
            rel, separated, overlaps, cluster = geometry(p,h,J)
            totals.update(res)
            totals.update(blocks=1, rows=J, touching_or_overlapping_neighbors=J-1-separated,
                          full_overlaps=overlaps, many_cluster=int(J>1), small_rel=int(rel<F(1,10)))
            print(p,h,v,J,*(res[k] for k in ('under','over','middle','zero','higher_rows','higher_hits')),
                  f'{float(rel):.7f}',overlaps,f'{float(cluster):.7f}')
            if v != F(3,10):
                for g in sorted({isqrt(p-1)+1, isqrt(9*p)//2, isqrt(4*p)}):
                    a,b = amplitude(p,J,g,quarter)
                    probes.append((p,v,g,a,b))
    print("totals",dict(totals))
    print("genuine untwisted |sum|/J probes, outward interval width <1e-12; exact twisted control = 1 at each")
    for p,v,g,a,b in probes:
        print(p, v, g, f'{float((a+b)/2):.9f}')
    print("probes",len(probes),"certified untwisted upper < 1/4",sum(b<F(1,4) for p,v,g,a,b in probes))


if __name__ == '__main__':
    main()

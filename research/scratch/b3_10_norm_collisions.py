"""Exact gates for positive quadratic norm collisions in square-root windows."""

from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations_with_replacement
from math import gcd, isqrt, prod

from b1_23_richert_gate import RECORDS, primes_to, root_floor
from b1_31_visible_cofactor_rows import segment
from b3_09_polynomial_templates import factors, is_prime, next_prime


def gaussian_orbits(n, primes):
    """Orbits of norm-n Gaussian integers under units and conjugation."""
    exponents = Counter(primes)
    if any(q % 4 == 3 and e % 2 for q, e in exponents.items()):
        return 0
    unit_orbits = prod(e + 1 for q, e in exponents.items() if q % 4 == 1)
    fixed = isqrt(n)**2 == n or (n % 2 == 0 and 2 * isqrt(n // 2)**2 == n)
    assert (unit_orbits + fixed) % 2 == 0
    return (unit_orbits + fixed) // 2


def gaussian_coordinates(n):
    result = []
    for x in range(isqrt(n // 2) + 1):
        y = isqrt(n - x*x)
        if x*x + y*y == n:
            result.append((x, y))
    return result


def has_balanced_factor(primes, lo, hi):
    possibilities = [1]
    for q in primes:
        possibilities += [u*q for u in possibilities if u*q <= hi]
    return any(lo <= u <= hi for u in possibilities)


def gates():
    # Alternating series at x in (0,1); an even partial sum is a rigorous lower bound.
    def log1p_lower(x):
        return sum((-1)**(j-1)*x**j/j for j in range(1, 25))
    theta, rho, delta = (Fraction(624999, 1000000), Fraction(124999, 1000000),
                          Fraction(1, 10000000))
    v = Fraction(3, 10)
    assert 2/theta*log1p_lower(theta/v-2) - Fraction(4,1000)/(rho-2*delta)**2 > Fraction(12,100000)
    assert Fraction(100,31)*log1p_lower(Fraction(1,15)) > Fraction(208,1000)
    assert Fraction(200,49)*log1p_lower(Fraction(1,24)) > Fraction(16,100)
    # The complete images modulo 24 of the three integral norm forms.
    for value in (lambda x,y: x*x+y*y, lambda x,y: x*x+2*y*y,
                  lambda x,y: x*x+x*y+y*y):
        image = {value(x,y) % 24 for x in range(24) for y in range(24)}
        assert 23 not in image
    for b in (2, 3, 5, 7, 11, 13):
        ps = primes_to(b)
        q = 8 * prod(ps[1:])
        units = [a for a in range(q) if gcd(a,q) == 1]
        negative_squares = {-a*a % q for a in units}
        assert len(negative_squares) * 2**(len(ps)+1) == len(units)
    # Exhaust coordinate orbits independently for every n through 25000.
    end = 25000
    actual = Counter(x*x + y*y for x,y in
                     combinations_with_replacement(range(isqrt(end)+1), 2)
                     if 0 < x*x+y*y <= end)
    for n, primes in enumerate(segment(0, end), 1):
        assert gaussian_orbits(n, primes) == actual[n]
        assert actual[n] < 2 or len(primes) > 1
    # A single representation can belong to a prime; signs/swaps give false collisions.
    assert gaussian_coordinates(5) == [(1,2)] and 5 == 2**2 + (-1)**2
    # The sign obstruction for negative discriminants fails in a real field.
    assert 23 == 5**2 - 2 * 1**2


def first_witness(squarefree=False):
    primes = primes_to(25000)
    for p, following in zip(primes, primes[1:]):
        z = root_floor(p, 3, 10)
        balanced_lo = root_floor(p, 249, 500) + 1
        balanced_hi = isqrt(p + 1 + isqrt(4*p))
        collision, escape = None, None
        for n in range(p+1, following):
            fs = factors(n, primes)
            if fs[0] <= z or has_balanced_factor(fs, balanced_lo, balanced_hi):
                continue
            if n % 24 == 23 and escape is None:
                escape = n, fs
            if squarefree and (len(fs) != 2 or fs[0] == fs[1]):
                continue
            if gaussian_orbits(n, fs) >= 2 and collision is None:
                collision = n, fs, gaussian_coordinates(n)
        if collision and escape:
            n, _, coords = collision
            (x,y),(u,v) = coords[:2]
            certificates = [gcd(n, x*u+s*y*v, y*u-s*x*v) for s in (1,-1)]
            assert any(1 < d < n and n % d == 0 for d in certificates)
            return p, following, collision, escape, certificates
    raise AssertionError("search found no joint gap witness")


def audit(p):
    h = isqrt(4*p) + 1
    y, z, lo = p+h, root_floor(p, 3, 10), root_floor(p, 249, 500)+1
    hi = isqrt(y)
    fs = segment(p, h)
    gap = next(j for j, f in enumerate(fs, 1) if len(f) == 1)
    totals = [[0]*5 for _ in (h, gap-1)]
    for j, f in enumerate(fs, 1):
        n = p+j
        if f[0] <= z:
            continue
        escaped = n % 24 == 23
        collision = gaussian_orbits(n, f) >= 2
        assert not (escaped and collision)
        assert not collision or len(f) > 1
        eligible = not has_balanced_factor(f, lo, hi)
        marks = (escaped, escaped and len(f)>1, escaped and eligible and len(f)>1,
                 collision, collision and eligible)
        for counts, length in zip(totals, (h, gap-1)):
            if j <= length:
                for k, mark in enumerate(marks):
                    counts[k] += mark
    # Test each unpadded numeric benchmark using outward neighbours of the logarithm.
    low_cut = root_floor(p, 6, 25)
    with localcontext() as ctx:
        ctx.prec = 50
        logp = Decimal(p).ln()
        tests = []
        for row, length in zip(totals, (h, gap-1)):
            low = sum((p+j)%24 == 23 and f[0] > low_cut for j,f in enumerate(fs[:length], 1))
            balanced_escape = row[0] - row[1] + row[2]
            decisions = []
            for count, c in ((low,Fraction(16,100)), (row[0],Fraction(208,1000)),
                             (balanced_escape,Fraction(12,100000))):
                bounds = [8*count*Fraction(x) for x in (logp.next_minus(), logp.next_plus())]
                assert not (bounds[0] <= c*length <= bounds[1])
                decisions.append(bounds[0] > c*length)
            tests.append(tuple(decisions))
    return h, gap, tuple(totals[0]), tuple(totals[1]), tuple(tests)


if __name__ == "__main__":
    gates()
    example = first_witness()
    print("first joint nonbalanced interior example", example)
    print("first such with squarefree semiprime collision", first_witness(True))
    presieve = primes_to(100000)
    bands = (10000,100000,1000000,10000000,100000000,1000000000,9000000000)
    holdouts = []
    for anchor in bands:
        p = next_prime(anchor-1, presieve)
        for _ in range(4):
            holdouts.append(p)
            p = next_prime(p, presieve)
    for name, starts in (("records",RECORDS),("holdouts",holdouts)):
        sums = [[0]*5 for _ in range(2)]
        failures = [[0]*3 for _ in range(2)]
        for p in starts:
            assert is_prime(p, presieve)
            h, gap, full, interior, tests = audit(p)
            if name == "records" or p == holdouts[-1]:
                print(p,h,gap,full,interior,tests)
            for i, row in enumerate((full, interior)):
                for j, value in enumerate(row):
                    sums[i][j] += value
                for j, passed in enumerate(tests[i]):
                    failures[i][j] += not passed
        print(name, len(starts), "totals", sums, "threshold failures", failures)

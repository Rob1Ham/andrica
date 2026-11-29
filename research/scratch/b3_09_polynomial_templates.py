"""Exact gates for quadratic and cubic factorization templates at actual prime starts.

Run: python3 -B research/scratch/b3_09_polynomial_templates.py
The B3_08 base credits factors <=p^.30 and divisors in [p^.498,sqrt(p+H)].
All cutoffs, primality tests and arithmetic predicates are exact.
"""

from collections import Counter
from itertools import product
from math import factorial, isqrt, prod

from b1_23_richert_gate import RECORDS, primes_to, root_floor

CUBE_BASE = 2 * 3 * 5 * 7 * 11 * 13
ANCHOR = CUBE_BASE**3 + 71
BANDS = (10**4, 10**5, 10**6, 10**7, 10**8, 10**9, 9_000_000_000)


def is_prime(n, primes):
    if n < 2:
        return False
    for q in primes:
        if q * q > n:
            return True
        if n % q == 0:
            return False
    raise AssertionError("base primes must extend past sqrt(n)")


def next_prime(n, primes):
    n += 1
    while not is_prime(n, primes):
        n += 1
    return n


def factors(n, primes):
    out = []
    for q in primes:
        if q * q > n:
            break
        while n % q == 0:
            out.append(q)
            n //= q
    if n > 1:
        out.append(n)
    return tuple(out)


def root_bound(h, degree):
    """Divided-difference bound for integer roots of translated monic polynomials."""
    limit = (2 ** (degree - 1) * (h - 1)) // factorial(degree)
    return degree * (root_floor(limit, 1, degree) + 1)


def quadratic(p, length):
    # With a = ceil(sqrt(p)), the template is Y²-c+j.
    a = isqrt(p) + 1
    c = a * a - p
    hits = {}
    for b in range(isqrt(c - 1) + 1):
        j = c - b * b
        if j <= length and a - b > 1:
            assert 1 < a - b <= a + b < p + j and (a - b) * (a + b) == p + j
            hits[j] = (a - b, a + b)
    return hits


def cubic(p, length):
    # With a = floor(cuberoot(p)), the template is Y³+c+j.
    a = root_floor(p, 1, 3)
    c = p - a**3
    hits = {}
    for b in range(root_floor(c, 1, 3) + 1, root_floor(c + length, 1, 3) + 1):
        j = b**3 - c
        u, v = a + b, a * a - a * b + b * b
        if min(u, v) > 1:
            assert 1 <= j <= length and max(u, v) < p + j and u * v == p + j
            hits[j] = (u, v)
    return hits


def masks(p, h, primes):
    """Distinct B3_08 base-covered sites, and genuine composites independent of the charts."""
    covered = bytearray(h)
    composite = bytearray(h)
    low = root_floor(p, 3, 10)
    high = (
        root_floor(p, 249, 500) + 1
    )  # the fractional power of this prime is irrational
    top = isqrt(p + h)
    for q in primes:
        if q > top:
            break
        offset = (-p - 1) % q
        marks = b"\x01" * len(range(offset, h, q))
        if q <= low:
            covered[offset::q] = marks
        # q<p+1 at all tested starts. This marks exactly the proper multiples.
        assert q < p + 1
        composite[offset::q] = marks
    for d in range(high, top + 1):
        offset = (-p - 1) % d
        covered[offset::d] = b"\x01" * len(range(offset, h, d))
    return covered, composite


def distinct_divisors(prime_factors):
    out = {1}
    for q in prime_factors:
        out |= {q * d for d in out}
    return out


def evaluate(p, primes, anchor=False):
    assert is_prime(p, primes)
    nxt = next_prime(p, primes)
    h = 1 + isqrt(4 * p)
    assert nxt - p - 1 < h
    covered, composite = masks(p, h, primes)
    # The segmented sieve independently verifies the two trial-division endpoints and gap.
    assert composite.index(0) + 1 == nxt - p
    quad, cube = quadratic(p, h), cubic(p, h)
    totals = []
    for length in (h, nxt - p - 1):
        q_hits = {j for j in quad if j <= length}
        c_hits = {j for j in cube if j <= length}
        assert q_hits == set(quadratic(p, length)) and c_hits == set(cubic(p, length))
        assert len(q_hits) <= root_bound(length, 2) and len(c_hits) <= root_bound(
            length, 3
        )
        # Cross-check reducibility by directly testing every discriminant/cube on short panels.
        if length <= 4000:
            aq, ac = isqrt(p) + 1, root_floor(p, 1, 3)
            qs, cs = set(), set()
            for j in range(1, length + 1):
                sq, cb = aq * aq - p - j, p - ac**3 + j
                if sq >= 0 and isqrt(sq) ** 2 == sq and aq - isqrt(sq) > 1:
                    qs.add(j)
                b = root_floor(cb, 1, 3)
                if b**3 == cb and min(ac + b, ac * ac - ac * b + b * b) > 1:
                    cs.add(j)
            assert (q_hits, c_hits) == (qs, cs)
        assert all(composite[j - 1] for j in q_hits | c_hits)
        fresh_q = {j for j in q_hits if not covered[j - 1]}
        fresh_c = {j for j in c_hits if not covered[j - 1]}
        holes = composite.count(0, 0, length)
        base_composites = length - holes - covered.count(1, 0, length)
        left = base_composites - len(fresh_q | fresh_c)
        assert left >= 0
        totals.append(
            Counter(
                windows=1,
                sites=length,
                primes=holes,
                base_residual_composites=base_composites,
                quadratic=len(q_hits),
                cubic=len(c_hits),
                fresh_quadratic=len(fresh_q),
                fresh_cubic=len(fresh_c),
                fresh_union=len(fresh_q | fresh_c),
                residual_composites=left,
            )
        )
    if anchor:
        assert p == ANCHOR and next_prime(CUBE_BASE**3, primes) == p
        assert nxt == 27_081_081_027_101 and h == 10_407_898
        assert (nxt - p - 1) ** 2 // 4 == 210
        uncredited = []
        for j, pair in sorted(cube.items()):
            fs = tuple(sorted(factors(pair[0], primes) + factors(pair[1], primes)))
            assert prod(fs) == p + j and all(is_prime(q, primes) for q in fs)
            ds = distinct_divisors(fs)
            small = min(fs) ** 10 <= p**3
            balanced = any(d**500 >= p**249 and d * d <= p + h for d in ds)
            assert bool(covered[j - 1]) == (small or balanced)
            if not (small or balanced):
                uncredited.append((j, pair, fs))
        assert len(cube) == 214 and not any(j < nxt - p for j in cube)
        assert [row[0] for row in uncredited] == [
            205308,
            492968,
            704898,
            1294958,
            2248020,
            5929670,
        ]
        interior = {
            j: factors(p + j, primes) for j in range(1, nxt - p) if not covered[j - 1]
        }
        assert interior == {18: (4347227, 6229507)}
        print("remaining base-uncovered interior composite", interior)
        print("highly divisible cube anchor", CUBE_BASE, "p", p, "next", nxt, "H", h)
        print(
            "six cubic sites outside both base credits (j, factors from the template, primes)"
        )
        for row in uncredited:
            print(*row)
    return totals


def controls():
    # A reducible quartic with no rational root shows where the root-only argument stops.
    assert 2**4 + 3 == 19 and (2**2 - 2 * 2 + 2) * (2**2 + 2 * 2 + 2) == 19 + 1
    # Exhaustive root chart tests with arbitrary integer coefficients on a finite root domain.
    total = 0
    for d in (2, 3, 4):
        for coeff in product(range(-2, 3), repeat=d):
            vals = {
                x**d + sum(a * x**k for k, a in enumerate(coeff))
                for x in range(-20, 21)
            }
            for h in (1, 4, 16, 64):
                for shift in (-60, -17, 0, 13, 62):
                    assert sum(shift < v <= shift + h for v in vals) <= root_bound(h, d)
                    total += 1
    return total


if __name__ == "__main__":
    # Extra margin guarantees that the base-prime list includes a prime above each square root.
    primes = primes_to(isqrt(ANCHOR + 1 + isqrt(4 * ANCHOR)) + 1000)
    distributed = []
    for x in BANDS:
        for _ in range(4):
            x = next_prime(x, primes)
            distributed.append(x)
    assert (
        len(set((*RECORDS, *distributed, ANCHOR)))
        == len(RECORDS) + len(distributed) + 1
    )
    print("bounded-domain degree 2/3/4 root tests", controls())
    for name, starts in (
        ("records", RECORDS),
        ("distributed", distributed),
        ("cube", (ANCHOR,)),
    ):
        sums = [Counter(), Counter()]
        print(name, "starts", *starts)
        for p in starts:
            rows = evaluate(p, primes, p == ANCHOR)
            if name == "records":
                print(
                    "record",
                    p,
                    "(full, interior) proper quadratic and cubic counts",
                    *((r["quadratic"], r["cubic"]) for r in rows),
                )
            for total, row in zip(sums, rows):
                total.update(row)
        for label, counts in zip(("full", "actual prime-free interior"), sums):
            print(name, label, dict(counts))

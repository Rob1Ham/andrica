"""Height-gated quadratic roots. Run python3 -B research/scratch/b3_12_small_roots.py."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from math import gcd, isqrt, prod

from b3_11_real_norms import (
    BASE,
    RECORDS,
    divisor_band,
    factors_after,
    logs,
    rank4type,
    root,
)


DS = tuple(
    prod(q for i, q in enumerate(BASE) if mask >> i & 1) for mask in range(1, 16)
)


def normalized_radius(p):
    """Certify floor(p^(3/4)/log p) by raising the endpoint inequalities to power four."""
    a, b = logs(p)
    n = int(p**0.75 / float(a))
    assert (n * b) ** 4 < p**3 < ((n + 1) * a) ** 4
    return n


def incidences(p, h, U, B):
    """Enumerate the actual root r mod n when |B r−A n|≤U for some integer A."""
    out = defaultdict(set)
    for d in DS:
        c = B * B * d

        def test(k, x):
            delta = x * x - c
            if delta % k:
                return
            n = delta // k
            assert p < n <= p + h
            g = gcd(B, n)
            if x % g:
                return
            base = (x // g) * pow(B // g, -1, n // g) % (n // g)
            for i in range(g):
                r = base + i * (n // g)
                if (r * r - d) % n == 0:
                    out[n, d].add(min(r, n - r))

        for k in range(1, (U * U - c) // (p + 1) + 1):
            lo = isqrt(k * p + c) + 1
            hi = min(U, isqrt(k * (p + h) + c))
            for x in range(lo, hi + 1):
                test(k, x)
        # This range only matters at the small finite controls.
        for k in range(1, c // (p + 1) + 1):
            v = c - k * (p + h)
            lo = 0 if v <= 0 else isqrt(v - 1) + 1
            hi = min(U, isqrt(c - k * (p + 1)))
            for x in range(lo, hi + 1):
                test(-k, x)
    return out


def gates():
    for p, h, U in ((7, 17, 4), (23, 21, 8), (113, 28, 18), (211, 19, 23)):
        for B in range(1, 5):
            direct = defaultdict(set)
            for n in range(p + 1, p + h + 1):
                for r in range(n // 2 + 1):
                    j = B * r % n
                    if min(j, n - j) <= U:
                        for d in DS:
                            if (r * r - d) % n == 0:
                                direct[n, d].add(r)
            assert incidences(p, h, U, B) == direct
    low = sum(F((-1) ** (i + 1), i) * F(1, 20) ** i for i in range(1, 21))
    low2 = sum(F((-1) ** (i + 1), i) * F(9, 201) ** i for i in range(1, 21))
    c = F(46, 256) * F(200, 41) * low * low2 / 3
    assert c > F(624, 10**6) and c - F(128, 10**6) > F(496, 10**6)
    # Over all 4-bit vectors; zero, equal, or one other zero is exactly dependence.
    assert sum(u == 0 or v == 0 or u == v for u in range(16) for v in range(16)) == 46
    for n in range(3, 701, 2):
        rs = [r for r in range(n) if (r * r - 2) % n == 0]
        oriented = Counter(gcd(r - s, n) for r in rs for s in rs if s not in (r, n - r))
        assert sum(oriented.values()) == len(rs) * max(0, len(rs) - 2)
        for a, tally in oriented.items():
            assert n % a == 0 and gcd(a, n // a) == 1 and 1 < a < n and tally == len(rs)
    u, v = 1, 0
    for _ in range(4):
        u, v = 3 * u + 2 * v, 4 * u + 3 * v
        n = u * u - 2
        assert v * v - 2 * u * u == -2 and n == (v - u) * (v + u)
    assert (u, v, n) == (577, 816, 332927)
    p = 332921
    assert factors_after(p - 1, 1) == [[p]]
    assert next(j for j, fs in enumerate(factors_after(p, 12), 1) if len(fs) == 1) == 12
    assert (
        normalized_radius(p) == 1089 and {577, 816} <= incidences(p, 12, 1089, 1)[n, 2]
    )
    assert witness(12673) == ((166, 2210), (2210, 166, 3501, 667))
    roots_12673 = [
        r for r in range(12673 // 2 + 1) if any((r * r - d) % 12673 == 0 for d in DS)
    ]
    assert [
        min(min(B * r % 12673, -B * r % 12673) for r in roots_12673)
        for B in range(1, 5)
    ] == [166, 332, 498, 664]


def witness(n):
    all_roots = [(r, d) for r in range(n // 2 + 1) for d in DS if (r * r - d) % n == 0]
    by_d = defaultdict(list)
    for r, d in all_roots:
        by_d[d].append(r)
    pair = min((rs[1], rs[0], d) for d, rs in by_d.items() if len(rs) > 1)
    s, r, d = pair
    assert 1 < gcd(s - r, n) < n
    return min(all_roots), (d, r, s, gcd(s - r, n))


def audit(p):
    h = isqrt(4 * p) + 1
    fs = factors_after(p, h)
    gap = next(j for j, f in enumerate(fs, 1) if len(f) == 1)
    U = normalized_radius(p)
    small = incidences(p, h, U, 1)
    four = defaultdict(set, {key: set(z) for key, z in small.items()})
    for B in range(2, 5):
        for key, z in incidences(p, h, U, B).items():
            four[key].update(z)
    any1 = {n for n, d in small}
    both1 = {n for (n, d), z in small.items() if len(z) >= 2}
    any4 = {n for n, d in four}
    both4 = {n for (n, d), z in four.items() if len(z) >= 2}
    z = root(p, F(1, 5))
    z30 = root(p, F(3, 10))
    lo = root(p, F(201, 1000))
    hi = root(p, F(21, 100))
    thin = root(p, F(499999, 10**6))
    balanced = isqrt(p + h)
    result = [Counter(), Counter()]
    first = None
    for j, ff in enumerate(fs, 1):
        n = p + j
        c = Counter(ff)
        valid = n % 2 == 1 and all(q % 8 in (1, 7) for q in c)
        count = 2 ** len(c) if valid else 0
        mass = count * max(count - 2, 0)
        short = 0
        if mass:
            a_list = [1]
            for q, e in c.items():
                v = q**e
                a_list += [a * v for a in a_list if a * v <= z]
            short = (len(a_list) - 1) * count
            assert short <= mass
        marked = False
        if ff[0] > z and gcd(n, 8840) == 1:
            for q, e in c.items():
                if lo < q <= hi and e == 1:
                    u, v = rank4type(q), rank4type(n // q)
                    marked |= u == 0 or v == 0 or u == v
        if marked:
            assert len(c) > 1 and any(
                all((rank4type(q) & k).bit_count() % 2 == 0 for q in c)
                for k in range(1, 16)
            )
        narrow = marked and not divisor_band(ff, thin, balanced)
        if first is None and narrow and n not in any4 and j < gap:
            first = n, ff
        data = {
            "one": n in any1,
            "two": n in both1,
            "one4": n in any4,
            "two4": n in both4,
            "marked": marked,
            "distant": marked and n not in any1,
            "thin4": narrow and n not in any4,
            "pairs": mass,
            "short": short,
            "roughpairs": mass if ff[0] > z30 else 0,
        }
        result[0].update(data)
        if j < gap:
            result[1].update(data)
    tests = []
    for c, length in zip(result, (h, gap - 1)):
        a, b = logs(p)
        row = []
        for key, v in (
            ("marked", F(624, 10**6)),
            ("distant", F(624, 10**6)),
            ("thin4", F(496, 10**6)),
        ):
            assert not (c[key] * a <= v * length <= c[key] * b)
            row.append(c[key] * a > v * length)
        for key in ("pairs", "short"):
            assert not (
                length * a * F(13, 10000) <= c[key] <= length * b * F(13, 10000)
            )
            row.append(c[key] > length * b * F(13, 10000))
        tests.append(row)
    return h, gap, U, result, tests, first


if __name__ == "__main__":
    gates()
    print("n=437, minimum root and minimum collision", witness(437))
    starts = (10009, 100003, 1000003, 10000019, 100000007, 1000000007, 9000000001)
    keys = (
        "one",
        "two",
        "one4",
        "two4",
        "marked",
        "distant",
        "thin4",
        "pairs",
        "short",
        "roughpairs",
    )
    print("columns", keys)
    for name, ps in (("record", RECORDS), ("holdout", starts)):
        sums = [Counter(), Counter()]
        failed = [[0] * 5 for _ in range(2)]
        for p in ps:
            assert factors_after(p - 1, 1) == [[p]]
            h, g, U, res, tests, w = audit(p)
            print(p, h, g, U, [[int(c[k]) for k in keys] for c in res], w)
            for i in range(2):
                sums[i].update(res[i])
                for j, ok in enumerate(tests[i]):
                    failed[i][j] += not ok
        print(
            name,
            "totals",
            [[int(c[k]) for k in keys] for c in sums],
            "failures",
            failed,
        )

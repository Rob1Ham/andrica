"""B1_54. Cubic generalized-von-Mangoldt minorant on true rough sites.

Run python3 -B research/scratch/b1_54_cubic_minorant.py. Retain n iff its least
prime factor satisfies q**6>p. Each physical width h uses N=h/log(p).
Power contamination means a pure prime power of exponent >=2, excluding primes.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from math import isqrt, prod

from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import RECORDS, LARGE, S, lg
from b1_42_reciprocal_sample import mangoldt_sieve

G = 10**26


def kernel(L, x):
    return x * x * (3 * L - 2 * x)


def divide(a, b, c, d):
    """Enclose G*[a,b]/[c,d] with positive denominator and integer endpoints."""
    assert 0 < c <= d and a <= b
    lo = a * G // (c if a < 0 else d)
    hi = -(-b * G // (c if b > 0 else d))
    return lo, hi


def literal(n, divisors):
    lo2 = hi2 = lo3 = hi3 = 0
    for d, sign, x in divisors:
        low = lg(n // d)
        high = low + int(d != n)
        if sign > 0:
            lo2 += low**2
            hi2 += high**2
            lo3 += low**3
            hi3 += high**3
        else:
            lo2 -= high**2
            hi2 -= low**2
            lo3 -= high**3
            hi3 -= low**3
    l = lg(n)
    terms = [3 * v * w for v in (l, l + 1) for w in (lo2, hi2)]
    return divide(min(terms) - 2 * hi3, max(terms) - 2 * lo3, l**3, (l + 1) ** 3)


def cubic(n, fs, check):
    assert prod(fs) == n
    mult = Counter(fs)
    items = [(q, e, lg(q)) for q, e in mult.items()]
    L = sum(e * l for q, e, l in items)
    D = L**3
    divs = [(1, 1, 0)]
    for q, e, l in items:
        divs += [(d * q, -mu, t + l) for d, mu, t in divs]
    # This Mobius polynomial evaluation has exact integer inputs, no rounding
    # within the polynomial. The interval gate below also uses independent logs
    # of the actual integer quotients n/d.
    numerator = sum(mu * kernel(L, L - t) for d, mu, t in divs)
    positive_side = sum(mu * (D - 2 * kernel(L, t)) for d, mu, t in divs if d * d < n)
    sf = len(items) == len(fs)
    if sf:
        assert numerator == (positive_side if len(fs) % 2 else 0)
    if len(items) == 1:
        a = len(fs)
        tag = "prime" if a == 1 else "pure"
        assert a**3 * numerator == (3 * a - 2) * D
        iv = divide(3 * a - 2, 3 * a - 2, a**3, a**3)
    elif len(items) == 2:
        (q, e, u), (r, g, v) = items
        extra = L - u - v
        assert numerator == -6 * u * v * extra
        if extra == 0:
            tag = "two_squarefree"
            iv = (0, 0)
        else:
            tag = "two_repeated"
            l = lg(n)
            w = lg(n // (q * r))
            iv = divide(
                -6 * (u + 1) * (v + 1) * (w + 1), -6 * u * v * w, l**3, (l + 1) ** 3
            )
    elif len(items) == 3:
        tag = "three_distinct"
        x, y, z = [l for q, e, l in items]
        assert numerator == -12 * x * y * z
        l = lg(n)
        iv = divide(
            -12 * (x + 1) * (y + 1) * (z + 1), -12 * x * y * z, l**3, (l + 1) ** 3
        )
    else:
        tag = "four_or_more"
        assert numerator == 0
        iv = (0, 0)
    if check:
        a, b = literal(n, divs)
        assert max(iv[0], a) <= min(iv[1], b)
        assert b - a < G // 10**14
    return tag, iv, sf


def test(iv, lo, hi=None):
    if hi is None:
        if iv[0] >= lo:
            return True
        assert iv[1] < lo
        return False
    if iv[0] >= lo and iv[1] <= hi:
        return True
    assert iv[1] < lo or iv[0] > hi
    return False


def summary(p, h, data):
    counts = Counter()
    result = defaultdict(lambda: [0, 0])
    for i, tag, iv, sf, omega, checked in data:
        if i > h:
            break
        counts[tag] += 1
        counts["rough"] += 1
        counts["squarefree"] += sf
        counts["literal"] += checked
        for t, m in [("W", 1), (tag, 1), ("parity", 1 + (-1) ** omega)]:
            result[t][0] += m * iv[0]
            result[t][1] += m * iv[1]
        if tag != "pure":
            for t, m in [("clean", 1), ("parity_clean", 1 + (-1) ** omega)]:
                result[t][0] += m * iv[0]
                result[t][1] += m * iv[1]

    def norm(iv):
        lp = lg(p)
        vals = [x * y for x in iv for y in (lp, lp + 1)]
        return F(min(vals), h * G * S), F(max(vals), h * G * S)

    values = {
        t: norm(result[t])
        for t in (
            "W",
            "prime",
            "pure",
            "two_repeated",
            "three_distinct",
            "clean",
            "parity",
            "parity_clean",
        )
    }
    assert values["parity_clean"][1] <= 0
    assert all(hi - lo < F(1, 10**16) for lo, hi in values.values())
    clean = values["clean"]
    success = clean[0] > 0
    if not success:
        assert clean[1] <= 0
    return (
        counts,
        values,
        dict(
            positive=success,
            at_least_point1=test(values["W"], F(1, 10)),
            near_point75=test(values["W"], F(65, 100), F(85, 100)),
            parity_clean_neg=values["parity_clean"][1] < 0,
            pure_only_positivity=not success and values["W"][0] > 0,
        ),
    )


def main():
    synthetic = [
        [2],
        [2] * 2,
        [3] * 5,
        [2, 3],
        [2, 2, 3],
        [2, 2, 3, 3],
        [2, 3, 5],
        [2, 2, 3, 5],
        [2, 3, 5, 7],
        [2, 3, 5, 7, 11],
        [2, 2, 3, 5, 7],
    ]
    for fs in synthetic:
        cubic(prod(fs), fs, True)
    flags, _ = mangoldt_sieve(10_000_000)
    distributed = {
        flags.find(b"\x01", 10**d + 9 * i * 10**d // 32)
        for d in range(3, 7)
        for i in range(32)
    }
    distributed.add(flags.rfind(b"\x01", 0, 10_000_001))
    assert len(distributed) == 129
    groups = {
        "records": set(RECORDS),
        "distributed": distributed,
        "large": {10_000_019, 1_300_000_003, LARGE},
    }
    groups["all"] = set.union(*groups.values())
    totals = defaultdict(Counter)
    ranges = defaultdict(dict)
    narrow = defaultdict(list)
    for p in sorted(groups["all"]):
        assert all(p % q for q in range(2, isqrt(p) + 1))
        H = 1 + isqrt(4 * p)
        factors = factor_interval(p, H)
        gap = next(i for i, fs in enumerate(factors) if len(fs) == 1)
        data = []
        seen = set()
        for i, fs in enumerate(factors, 1):
            if min(fs) ** 6 <= p:
                continue
            shape = tuple(sorted(Counter(fs).values()))
            checked = p <= 20000 or i <= gap or i % 113 == 0 or shape not in seen
            tag, iv, sf = cubic(p + i, fs, checked)
            seen.add(shape)
            data.append((i, tag, iv, sf, len(fs), checked))
        for kind, h in [("full", H), ("gap", gap)]:
            c, v, b = summary(p, h, data)
            for numerator, denominator, ceiling in (
                (8, 25, F(218725, 10**6)),
                (33, 100, F(53617, 10**6)),
            ):
                debits = [
                    (lo, hi)
                    for i, tag, (lo, hi), _, _, _ in data
                    if i <= h
                    and tag in ("two_repeated", "three_distinct")
                    and min(factors[i - 1]) ** denominator > p**numerator
                ]
                # The exact prime count minus the power-corrected cubic weight.
                low = F(-sum(hi for _, hi in debits) * lg(p), h * G * S)
                high = F(-sum(lo for lo, _ in debits) * (lg(p) + 1), h * G * S)
                assert 0 <= low <= high and high - low < F(1, 10**16)
                assert high <= ceiling or low > ceiling
                narrow[kind, numerator, denominator].append(
                    (p, high <= ceiling, high, len(debits))
                )
            assert c["prime"] == sum(len(fs) == 1 for fs in factors[:h])
            if kind == "gap":
                assert v["clean"][1] <= 0
            for g, starts in groups.items():
                if p not in starts:
                    continue
                key = g, kind
                t = totals[key]
                t.update(c)
                t.update({s: int(x) for s, x in b.items()})
                t.update(windows=1)
                for s in v:
                    lo, hi = v[s]
                    prev = ranges[key].get(s, ((lo, p), (hi, p)))
                    ranges[key][s] = (min(prev[0], (lo, p)), max(prev[1], (hi, p)))
            if p in groups["records"] | groups["large"]:
                print(
                    "gate",
                    p,
                    kind,
                    "h",
                    h,
                    "counts",
                    dict(c),
                    "normalizations",
                    {s: round(float(x[0]), 9) for s, x in v.items()},
                )
    for key, c in totals.items():
        print("summary", key, dict(c))
        print(
            "ranges",
            key,
            {
                s: (round(float(lo), 8), p, round(float(hi), 8), q)
                for s, ((lo, p), (hi, q)) in ranges[key].items()
            },
        )
    for key, rows in narrow.items():
        upper, where = max((row[2], row[0]) for row in rows)
        last = next(row for row in rows if row[0] == LARGE)
        print(
            "near-cube",
            key,
            "passes",
            sum(row[1] for row in rows),
            "/",
            len(rows),
            "maximum",
            round(float(upper), 9),
            where,
            "largest start",
            round(float(last[2]), 9),
            "debit sites",
            last[3],
        )
    print("All finite polynomial identities exact, normalized interval widths <1e-16.")


if __name__ == "__main__":
    main()

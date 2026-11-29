"""B1_57–58. Cubic/quintic prime minorants and a marked proper cofactor sum.

Run python3 -B research/scratch/b1_57_cofactor_polynomials.py [--failures].
Each site is squarefree and every prime divisor has sixth power greater than
the genuine start. Normalize by h/log(p) for the actual full/gap width.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import isqrt, prod

from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import RECORDS, LARGE, S, lg
from b1_42_reciprocal_sample import mangoldt_sieve

G = 10**25
ZERO = (0, 0)
KEYS = (
    "P",
    "U",
    "V",
    "R",
    "G3",
    "G5",
    "deleted3",
    "deleted5",
    "parity3",
    "parity5",
    "U3",
    "V3",
    "V5",
    "R2",
    "R4",
)


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def neg(a):
    return -a[1], -a[0]


def overlap(a, b):
    return max(a[0], b[0]) <= min(a[1], b[1])


def frac(lo, hi, dl, dh):
    return G * lo // (dl if lo < 0 else dh), -(-G * hi // (dl if hi > 0 else dh))


def k3(L, x):
    return x * x * (3 * L - 2 * x)


def k5(L, x):
    # Twice L^5 times f5(x/L); the half in 9/2 is exact.
    return 2 * L * L * k3(L, x) + 9 * x * x * (L - x) ** 2 * (L - 2 * x)


def literal(n, ds, quint):
    l = lg(n)
    f, pow_, factor = (k5, 5, 2) if quint else (k3, 3, 1)
    parts = ZERO
    for d, sign, unused in ds:
        if d == 1:
            v = G, G
        elif d == n:
            v = ZERO
        else:
            x = lg(n // d)
            # Both kernels increase on [0,1]: f5'=15x(1-x)(3x²−3x+1).
            v = (
                G * f(l + 1, x) // (factor * (l + 1) ** pow_),
                -(-G * f(l, x + 1) // (factor * l**pow_)),
            )
        parts = add(parts, v if sign > 0 else neg(v))
    return parts


def at_site(n, fs, check):
    s = len(fs)
    assert 1 <= s <= 5 and len(set(fs)) == s and prod(fs) == n
    if s == 1:
        # Divisors 1,n contribute f(1)-f(0)=1, with no marked q²<n.
        assert k3(1, 1) - k3(1, 0) == 1 and k5(1, 1) - k5(1, 0) == 2 and fs[0] ** 2 > n
        return (G, G), (G, G), ZERO, 0
    ls = [lg(q) for q in fs]
    L = sum(ls)
    hp = L + s
    prodlo = prod(ls)
    prodhi = prod(x + 1 for x in ls)
    ds = [(1, 1, 0)]
    for q, l in zip(fs, ls):
        ds += [(q * d, -mu, x + l) for d, mu, x in ds]
    u0 = sum(mu * k3(L, L - x) for d, mu, x in ds)
    v0 = sum(mu * k5(L, L - x) for d, mu, x in ds)
    U = V = R = ZERO
    if s == 3:
        e2 = sum(x * y for x, y in combinations(ls, 2))
        assert u0 == -12 * prodlo and v0 == -60 * prodlo * (L * L - 3 * e2)
        gaps = [abs(x - y) for x, y in combinations(ls, 2)]
        assert sum(x * x for x in gaps) == 2 * (L * L - 3 * e2)
        U = frac(-12 * prodhi, -12 * prodlo, L**3, hp**3)
        V = frac(
            -15 * prodhi * sum((d + 1) ** 2 for d in gaps),
            -15 * prodlo * sum(max(0, d - 1) ** 2 for d in gaps),
            L**5,
            hp**5,
        )
    elif s == 5:
        assert u0 == 0 and v0 == -2160 * prodlo
        V = frac(-1080 * prodhi, -1080 * prodlo, L**5, hp**5)
    else:
        assert u0 == v0 == 0
    marked = 0
    independent = ZERO
    for i, (q, l) in enumerate(zip(fs, ls)):
        if q * q >= n:
            continue
        marked += 1
        B = L - l
        co = [z for z in ds if z[0] % q]
        inner = sum(mu * k3(B, B - x) for d, mu, x in co)
        # e=q*d; q is absent from d, so the combined coefficient is -mu(e).
        assert inner == sum(-mu * k3(B, L - x) for e, mu, x in ds if e % q == 0)
        if s == 2:
            assert i == 0 and inner == B**3
            R = frac(2 * l, 2 * (l + 1), L, hp)
        elif s == 4:
            assert inner == -12 * prodlo // l and 2 * l * inner == -24 * prodlo
            R = add(
                R, frac(-24 * prodhi, -24 * prodlo, L * B**3, hp * (B + s - 1) ** 3)
            )
        else:
            assert inner == 0
        if check:
            uu = literal(n // q, co, False)
            ll = lg(n)
            mult = frac(2 * l, 2 * (l + 1), ll, ll + 1)
            w = [x * y for x in uu for y in mult]
            independent = add(independent, (min(w) // G, -(-max(w) // G)))
    assert s != 4 or marked == 4
    if check:
        assert overlap(U, literal(n, ds, False)) and overlap(V, literal(n, ds, True))
        assert overlap(R, independent)
    return U, V, R, marked


def upper(iv):
    if iv[1] <= F(1, 4):
        return True
    assert iv[0] > F(1, 4)
    return False


def positive(iv):
    if iv[0] > 0:
        return True
    assert iv[1] <= 0
    return False


def one_start(p):
    H = 1 + isqrt(4 * p)
    fs = factor_interval(p, H)
    gap = next(i for i, v in enumerate(fs) if len(v) == 1)
    sums = {t: {k: ZERO for k in KEYS} for t in ("full", "gap")}
    counts = {t: Counter() for t in sums}
    nonzero_seen = set()
    for i, ff in enumerate(fs, 1):
        s = len(ff)
        if ff[0] ** 6 <= p or len(set(ff)) != s:
            continue
        check = s > 1 and (
            p <= 20000 or i <= gap or i % 157 == 0 or s not in nonzero_seen
        )
        nonzero_seen.add(s)
        U, V, R, m = at_site(p + i, ff, check)
        g3, g5 = add(R, neg(U)), add(R, neg(V))
        P = (G, G) if s == 1 else ZERO
        parity = 1 + (-1) ** s
        v = dict(
            P=P,
            U=U,
            V=V,
            R=R,
            G3=g3,
            G5=g5,
            deleted3=add(g3, P),
            deleted5=add(g5, P),
            parity3=(parity * g3[0], parity * g3[1]),
            parity5=(parity * g5[0], parity * g5[1]),
            U3=U if s == 3 else ZERO,
            V3=V if s == 3 else ZERO,
            V5=V if s == 5 else ZERO,
            R2=R if s == 2 else ZERO,
            R4=R if s == 4 else ZERO,
        )
        assert v["parity3"] == v["parity5"] == (2 * R[0], 2 * R[1])
        for kind in ("full", "gap") if i <= gap else ("full",):
            counts[kind]["Omega" + str(s)] += 1
            counts[kind].update(sites=1, checked=check, marks=m)
            for k in KEYS:
                sums[kind][k] = add(sums[kind][k], v[k])
    result = {}
    for kind, h in [("full", H), ("gap", gap)]:
        vals = {}
        for k, v in sums[kind].items():
            ll = lg(p)
            x = [y * z for y in v for z in (ll, ll + 1)]
            vals[k] = F(min(x), G * h * S), F(max(x), G * h * S)
            assert vals[k][1] - vals[k][0] < F(1, 10**15)
        assert overlap(vals["V"], add(vals["P"], add(vals["V3"], vals["V5"])))
        assert overlap(vals["U"], add(vals["P"], vals["U3"]))
        assert overlap(vals["R"], add(vals["R2"], vals["R4"]))
        if kind == "gap":
            assert vals["V"][1] <= 0 and vals["G5"] == vals["deleted5"]
        result[kind] = vals, counts[kind], h
    return result


def mean_control(records):
    # Delete true terminal masses on the disjoint largest full window; multiply
    # terminal weights elsewhere by a common positive constant. This exactly
    # preserves the unweighted panel mean of P/N and of both genuine G/N scores.
    held = records[LARGE]["P"]
    other = tuple(
        sum(v["P"][s] for p, v in records.items() if p != LARGE) for s in (0, 1)
    )
    excess = held[0] / other[1], held[1] / other[0]
    for g in ("G3", "G5"):
        passed = 0
        for p, rec in records.items():
            if p == LARGE:
                new = add(rec[g], rec["P"])
            else:
                charge = rec["P"][0] * excess[0], rec["P"][1] * excess[1]
                new = add(rec[g], neg(charge))
            passed += upper(new)
        print(
            "mean-preserving deletion",
            g,
            "rescaling",
            float(1 + excess[0]),
            "passes",
            passed,
            "of",
            len(records),
            "holdout score",
            float(records[LARGE][g][0] + held[0]),
        )


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--failures", action="store_true")
    args = parser.parse_args()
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
    stats = defaultdict(Counter)
    failures = defaultdict(list)
    ranges = defaultdict(dict)
    full = {}
    for p in sorted(groups["all"]):
        assert all(p % q for q in range(2, isqrt(p) + 1))
        for kind, (v, c, h) in one_start(p).items():
            if kind == "full":
                full[p] = v
            tests = {
                g: upper(v[g])
                for g in ("G3", "G5", "deleted3", "deleted5", "parity3", "parity5")
            }
            tests["V>0"] = positive(v["V"])
            for g, starts in groups.items():
                if p not in starts:
                    continue
                key = g, kind
                stats[key].update(c)
                stats[key]["cases"] += 1
                for name, ok in tests.items():
                    stats[key][name] += int(ok)
                    if not ok and g == "all":
                        failures[kind, name].append(p)
                for rank, iv in v.items():
                    prev = ranges[key].get(rank, ((iv[0], p), (iv[1], p)))
                    ranges[key][rank] = (
                        min(prev[0], (iv[0], p)),
                        max(prev[1], (iv[1], p)),
                    )
            if p in groups["records"] | groups["large"] or p == 8317:
                print(
                    "case",
                    p,
                    kind,
                    "h",
                    h,
                    "scores",
                    {k: round(float(x[0]), 9) for k, x in v.items()},
                )
    mean_control(full)
    for key, c in stats.items():
        print("summary", key, dict(c))
        print(
            "ranges",
            key,
            {
                k: (round(float(lo), 8), p, round(float(hi), 8), q)
                for k, ((lo, p), (hi, q)) in ranges[key].items()
            },
        )
    if args.failures:
        for key, ps in failures.items():
            print("failed", key, ps)
    print(
        "Polynomial identities checked at exact additive log inputs, normalized enclosures <1e-15."
    )


if __name__ == "__main__":
    main()

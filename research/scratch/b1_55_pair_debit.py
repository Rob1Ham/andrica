"""B1_55: exact signed linear Richert balance and its positive pair debit.

Run python3 -B research/scratch/b1_55_pair_debit.py, optionally with --failures
for the individual failing prime starts. Only squarefree n with P^-(n)^6>p
contribute. Each normalized statistic uses the physical width h divided by log(p).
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
LABEL = (
    "P",
    "semi",
    "triple",
    "four",
    "five",
    "K4",
    "K",
    "T0",
    "lower",
    "upper",
    "credit_lower",
    "credit_upper",
    "credit_deleted",
)
TEST = {
    "K<=": ("K", "<=", F(29665, 100000)),
    "lower>=": ("lower", ">=", F(255, 1000)),
    "upper<=": ("upper", "<=", F(1, 4)),
    "T0>": ("T0", ">", F(55, 100)),
    "credit_lower>=": ("credit_lower", ">=", F(255, 1000)),
    "credit_upper<=": ("credit_upper", "<=", F(1, 4)),
    "deleted_lower>=": ("credit_deleted", ">=", F(255, 1000)),
    "deleted_upper<=": ("credit_deleted", "<=", F(1, 4)),
}
ZERO = (0, 0)


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def flip(a):
    return -a[1], -a[0]


def overlap(a, b):
    return max(a[0], b[0]) <= min(a[1], b[1])


def site(n, fs, check):
    assert prod(fs) == n
    s = len(fs)
    assert len(set(fs)) == s <= 5
    vals = {k: ZERO for k in LABEL}
    if s == 1:
        vals.update(
            P=(G, G),
            T0=(-G, -G),
            lower=(G, G),
            upper=(-G, -G),
            credit_lower=(G, G),
            credit_upper=(-G, -G),
        )
        return vals, 0
    logs = [lg(q) for q in fs]
    L = sum(logs)

    # Each log uses an independent lower multiple of 10^-20. For any product
    # of r factors, 2 log(product)/log(n) lies in this directed interval.
    def twice(x, r):
        return 2 * G * x // (L + s), -(-2 * G * (x + r) // L)

    single = ZERO
    formal_single = 0
    for q, x in zip(fs, logs):
        if q * q < n:
            single = add(single, add((G, G), flip(twice(x, 1))))
            formal_single += L - 2 * x
    B0 = add((G, G), flip(single))
    vals["T0"] = B0 if s % 2 == 0 else flip(B0)
    formal_T0 = (-1) ** s * (L - formal_single)
    K = ZERO
    formal_K = npairs = 0
    for i, j in combinations(range(s), 2):
        x = logs[i] + logs[j]
        if (fs[i] * fs[j]) ** 2 < n:
            one = add((G, G), flip(twice(x, 2)))
            assert one[0] > 0
            K = add(K, one)
            formal_K += L - 2 * x
            npairs += 1
    vals["K"] = K
    semi = triple = four = five = 0
    if s == 2:
        semi = 2 * logs[0]
        vals["semi"] = twice(logs[0], 1)
        assert npairs == 0
    elif s == 3:
        if fs[-1] ** 2 > n:
            triple = 2 * logs[-1] - L
            vals["triple"] = add(twice(logs[-1], 1), (-G, -G))
        assert formal_K == triple
    elif s == 4:
        four = L
        vals["four"] = (G, G)
        vals["K4"] = K
        assert npairs == 3
    elif s == 5:
        five = 2 * L
        vals["five"] = (2 * G, 2 * G)
        # Each complementary triple is above sqrt(n); thus every pair enters.
        assert npairs == 10 and formal_K == 2 * L
    assert formal_T0 == semi + triple - four + five
    vals["lower"] = add(vals["semi"], flip(vals["four"]))
    vals["upper"] = vals["lower"]
    vals["credit_deleted"] = add(vals["upper"], flip(vals["K4"]))
    vals["credit_lower"] = vals["credit_upper"] = vals["credit_deleted"]
    expanded = add(add(vals["upper"], vals["triple"]), vals["five"])
    assert overlap(expanded, vals["T0"])
    assert overlap(add(add(vals["upper"], vals["K"]), flip(vals["K4"])), vals["T0"])
    if check:
        # Directly evaluate with independent log(n) and log(q*r) grid points.
        z = lg(n)
        u = w = 0
        for q, r in combinations(fs, 2):
            if (q * r) ** 2 < n:
                v = lg(q * r)
                u += G + (-2 * G * (v + 1)) // z
                w += G - 2 * G * v // (z + 1)
        assert overlap((u, w), K)
    return vals, npairs


def decide(iv, op, limit):
    lo, hi = iv
    if op == "<=":
        if hi <= limit:
            return True
        assert lo > limit
    elif op == ">=":
        if lo >= limit:
            return True
        assert hi < limit
    else:
        if lo > limit:
            return True
        assert hi <= limit
    return False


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
    for p in sorted(groups["all"]):
        assert all(p % q for q in range(2, isqrt(p) + 1))
        H = 1 + isqrt(4 * p)
        factors = factor_interval(p, H)
        gap = next(i for i, f in enumerate(factors) if len(f) == 1)
        sums = {kind: {k: ZERO for k in LABEL} for kind in ("full", "gap")}
        counts = {kind: Counter() for kind in sums}
        for i, fs in enumerate(factors, 1):
            if fs[0] ** 6 <= p or len(fs) != len(set(fs)):
                continue
            check = len(fs) > 1 and (p <= 20000 or i <= gap or i % 113 == 0)
            terms, npairs = site(p + i, fs, check)
            for name in ("full", "gap") if i <= gap else ("full",):
                counts[name].update(sites=1, pair_terms=npairs, independent=int(check))
                counts[name]["Omega" + str(len(fs))] += 1
                for k in LABEL:
                    sums[name][k] = add(sums[name][k], terms[k])
        for kind, h in [("full", H), ("gap", gap)]:

            def normalize(iv):
                a, b = iv
                lp = lg(p)
                v = [x * y for x in (a, b) for y in (lp, lp + 1)]
                return F(min(v), h * G * S), F(max(v), h * G * S)

            result = {k: normalize(v) for k, v in sums[kind].items()}
            assert all(hi - lo < F(1, 10**16) for lo, hi in result.values())
            assert overlap(
                add(result["upper"], (2 * result["P"][0], 2 * result["P"][1])),
                result["lower"],
            )
            assert overlap(add(result["credit_upper"], result["K"]), result["T0"])
            assert overlap(
                add(result["credit_upper"], result["P"]), result["credit_deleted"]
            )
            for group, starts in groups.items():
                if p not in starts:
                    continue
                key = group, kind
                stats[key].update(counts[kind])
                stats[key]["cases"] += 1
                for tag, (k, op, value) in TEST.items():
                    good = decide(result[k], op, value)
                    stats[key][tag] += int(good)
                    if not good:
                        failures[group, kind, tag].append(p)
                for tag, val in result.items():
                    lo, hi = val
                    prev = ranges[key].get(tag, ((lo, p), (hi, p)))
                    ranges[key][tag] = min(prev[0], (lo, p)), max(prev[1], (hi, p))
            if p in groups["records"] | groups["large"]:
                print(
                    "case",
                    p,
                    kind,
                    "h",
                    h,
                    "counts",
                    dict(counts[kind]),
                    "normalized",
                    {k: round(float(v[0]), 9) for k, v in result.items()},
                )
    for key, c in stats.items():
        print("summary", key, dict(c))
        print(
            "range",
            key,
            {
                k: (round(float(lo), 8), p, round(float(hi), 8), q)
                for k, ((lo, p), (hi, q)) in ranges[key].items()
            },
        )
    if args.failures:
        for kind in ("full", "gap"):
            for tag in TEST:
                print("failed", kind, tag, failures["all", kind, tag])
    print(
        "Exact grid identities, independent log checks and certified thresholds passed; enclosures <1e-16."
    )


if __name__ == "__main__":
    main()

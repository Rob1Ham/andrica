"""B1_56. Charge true semiprimes and credit the three partitions of rough quartets.

Run python3 -B research/scratch/b1_56_rank_rows.py [--failures]. Bin endpoints
are frozen at p^(1/3), p^(3/8); the upper endpoint is sqrt(n). The reference
normalization is h/log(p), including for shortened prime-free gap interiors.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import isqrt

from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import RECORDS, LARGE, S, lg
from b1_42_reciprocal_sample import mangoldt_sieve
from b1_53_semiprime_density import log_ratio
from b1_55_pair_debit import G, site

U = 3 * G  # one third is exact on this grid
ZERO = (0, 0)


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def sub(a, b):
    return a[0] - b[1], a[1] - b[0]


def overlap(a, b):
    return max(a[0], b[0]) <= min(a[1], b[1])


def sum_iv(values):
    lo = hi = 0
    for a, b in values:
        lo += a
        hi += b
    return lo, hi


def bin_index(d, p):
    return 0 if d**3 < p else 1 if d**8 < p**3 else 2


def constant_gate():
    # On the ordered/unordered simplex the product is minimized at three
    # coordinates equal to 1/6 and the fourth equal to 1/2. A single
    # coordinate of 3*(t_i-1/6) has upper-tail (1-x)^3 for uniform volume.
    volume = F(1, 3) ** 3 / 6
    reciprocal_cap = 1 / (F(1, 6) ** 3 * F(1, 2))
    assert volume * reciprocal_cap / 24 == F(1, 9)
    mean_excess = F(1, 3) * F(1, 2) ** 4 / 4
    assert mean_excess == F(1, 192)
    total_cap = F(1, 9) * (1 + F(1, 3) + 16 * mean_excess)
    assert total_cap == F(17, 108)
    for ratio, lower in ((F(5, 4), F(".28887969")), (F(4, 3), F(".41795673"))):
        lo, hi = log_ratio(ratio)
        assert 2 * lo - total_cap > lower > F(1, 4)
        print(
            "analytic prefix minus ALL credit, lower", ratio, float(2 * lo - total_cap)
        )


def fresh():
    return dict(
        P=0,
        S=[ZERO] * 3,
        C=[ZERO] * 3,
        reach=[ZERO] * 8,
        forced=[ZERO] * 8,
        counts=Counter(),
        ranks=Counter(),
    )


def build(p, fs, i, buckets):
    n = p + i
    if len(set(fs)) != len(fs) or fs[0] ** 6 <= p:
        return
    if len(fs) == 1:
        for a in buckets:
            a["P"] += 1
        return
    if len(fs) not in (2, 4):
        return
    z = lg(n)
    if len(fs) == 2:
        d = fs[0]
        assert d * d < n and n // d == fs[1]
        b = bin_index(d, p)
        ld = lg(d)
        w = (2 * U * ld // (z + 1), -(-2 * U * (ld + 1) // z))
        for a in buckets:
            a["S"][b] = add(a["S"][b], w)
            a["counts"]["semis"] += 1
            a["ranks"][("semis", b)] += 1
        return
    # Three complementary pairs, independently of enumerating six small divisors.
    parts = []
    logsum = sum(lg(q) for q in fs)
    formalK = 0
    for q in fs[1:]:
        x = fs[0] * q
        d = min(x, n // x)
        assert d * d < n and d**3 > p
        ld = lg(d)
        # Lower endpoint subtracts a ceiling; upper endpoint subtracts a floor.
        w = (
            U // 3 + U - ((2 * U * (ld + 1) + z - 1) // z),
            U // 3 + U - 2 * U * ld // (z + 1),
        )
        assert w[0] >= U // 3
        parts.append((d, bin_index(d, p), w))
        lx = lg(fs[0]) + lg(q)
        small_log = lx if d == x else logsum - lx
        formalK += logsum - 2 * small_log
    small = {q * r for q, r in combinations(fs, 2) if (q * r) ** 2 < n}
    assert len(small) == 3 and small == {d for d, _, _ in parts}
    assert formalK == max(logsum - 4 * lg(fs[0]), 4 * lg(fs[-1]) - logsum)
    total = sum_iv(w for d, b, w in parts)
    prior = site(n, fs, False)[0]["K4"]
    assert overlap(total, (U + 3 * prior[0], U + 3 * prior[1]))
    allowed = sum(1 << b for b in {b for d, b, w in parts})
    for a in buckets:
        a["counts"]["quartets"] += 1
        for d, b, w in parts:
            a["C"][b] = add(a["C"][b], w)
            a["ranks"][("quartet partitions", b)] += 1
        for mask in range(1, 8):
            if allowed & mask:
                a["reach"][mask] = add(a["reach"][mask], total)
            if allowed & mask == allowed:
                a["forced"][mask] = add(a["forced"][mask], total)


def test_window(p, h, group):
    P = (group["P"] * U,) * 2
    S2, C = group["S"], group["C"]
    allC = sum_iv(C)
    assert overlap(allC, group["reach"][7]) and overlap(allC, group["forced"][7])
    assert C[0] == ZERO and group["reach"][1] == ZERO

    def norm(v):
        lp = lg(p)
        x = [a * b for a in v for b in (lp, lp + 1)]
        return F(min(x), h * U * S), F(max(x), h * U * S)

    v = {"P": P, "semiprime_total": sum_iv(S2), "credit": allC}
    for b in range(3):
        v["S" + str(b + 1)] = S2[b]
        v["C" + str(b + 1)] = C[b]
    for name, mask in [("third", 1), ("three_eighths", 3), ("all", 7)]:
        exposed = sum_iv(S2[i] for i in range(3) if mask & (1 << i))
        actual = sum_iv(C[i] for i in range(3) if mask & (1 << i))
        for scheme, credit in [
            ("all_credit", allC),
            ("reachable", group["reach"][mask]),
            ("forced", group["forced"][mask]),
            ("actual", actual),
        ]:
            deleted = sub(exposed, credit)
            v[name + "_" + scheme + "_deleted"] = deleted
            v[name + "_" + scheme + "_true"] = sub(deleted, P)
    # For real-valued splittable nonnegative credits on the three allowed
    # partitions, minimum sum of positive bin residuals equals this largest
    # cut deficit (transportation-network max flow). Include the empty cut.
    cuts = [
        sub(sum_iv(S2[i] for i in range(3) if mask & (1 << i)), group["reach"][mask])
        for mask in range(8)
    ]
    v["opt_positive_deleted"] = max(u[0] for u in cuts), max(u[1] for u in cuts)
    # Independent finite enumeration of breakpoints on an exact integer
    # representative: all quartet support is in the middle and upper bins.
    low = group["forced"][2][0]
    high = group["reach"][2][0]
    credit = allC[0]
    m, high_demand = S2[1][0], S2[2][0]
    pts = {low, high, min(high, max(low, m)), min(high, max(low, credit - high_demand))}
    direct = S2[0][0] + min(
        max(0, m - x) + max(0, high_demand - credit + x) for x in pts
    )
    max_cut = max(
        sum(S2[i][0] for i in range(3) if mask & (1 << i)) - group["reach"][mask][0]
        for mask in range(8)
    )
    assert direct == max_cut
    v["opt_positive_true"] = sub(v["opt_positive_deleted"], P)
    v["exact_label_positive_deleted"] = sum_iv(S2)
    result = {k: norm(iv) for k, iv in v.items()}
    assert all(u - l < F(1, 10**15) for l, u in result.values())
    return result


def pass_quarter(iv):
    if iv[1] <= F(1, 4):
        return True
    assert iv[0] > F(1, 4)
    return False


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--failures", action="store_true")
    args = parser.parse_args()
    constant_gate()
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
    failures = defaultdict(list)
    for p in sorted(groups["all"]):
        assert all(p % q for q in range(2, isqrt(p) + 1))
        H = 1 + isqrt(4 * p)
        factors = factor_interval(p, H)
        gap = next(i for i, fs in enumerate(factors) if len(fs) == 1)
        full, inner = fresh(), fresh()
        for i, fs in enumerate(factors, 1):
            build(p, fs, i, (full, inner) if i <= gap else (full,))
        for tag, h, bucket in [("full", H, full), ("gap", gap, inner)]:
            result = test_window(p, h, bucket)
            for g, starts in groups.items():
                if p not in starts:
                    continue
                agg = totals[g, tag]
                agg["cases"] += 1
                agg.update(bucket["counts"])
                for key, iv in result.items():
                    if key.endswith(("_true", "_deleted")):
                        good = pass_quarter(iv)
                        agg[key] += int(good)
                        if not good:
                            failures[g, tag, key].append(p)
            if p == LARGE or (p in (113, 1327, 8317) and tag == "full"):
                print(
                    "case",
                    p,
                    tag,
                    "h",
                    h,
                    "ranks",
                    dict(bucket["ranks"]),
                    {
                        k: round(float(iv[0]), 9)
                        for k, iv in result.items()
                        if not k.endswith("_forced_true")
                    },
                )
    for key, st in totals.items():
        print("summary", key, dict(st))
    assert failures["all", "full", "all_actual_true"] == [113, 1327, 8317]
    if args.failures:
        for (grp, tag, key), ps in failures.items():
            if grp == "all":
                print("failed", tag, key, ps)
    print("All directed intervals have width <1e-15.")


if __name__ == "__main__":
    main()

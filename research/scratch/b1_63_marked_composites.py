"""B1_63. Signed marked and unmarked sectors at v=19/100.

Run python3 -B research/scratch/b1_63_marked_composites.py [--failures].
Each signed sum uses squarefree n whose least prime has sixth power >p.
Windows have width 1+floor(2 sqrt(p)); true prime-free interiors stop just
before the following prime. Normalize by the actual width/log(p).
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import isqrt

from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import LARGE, RECORDS, S, lg
from b1_42_reciprocal_sample import mangoldt_sieve
from b1_55_pair_debit import G, add, flip, overlap, site
from b1_59_missing_factor import at_most, poly
from b1_62_quarter_divisors import (
    M,
    ZERO,
    gate as reference,
    integer_root,
    low_prime,
    missing_weight,
)

ONE = (G, G)
CAP = F(2796, 1000)
CAP_POS = F(105, 1000)
COLS = (
    "unmarked",
    "marked",
    "positive",
    "credit_one",
    "credit_many",
    "high",
    "double_only",
    "no_credits",
    "single_triple",
    "omit_single_triple",
    "triple_375",
    "triple_390",
)


def rough_sieve(p, h, cut):
    """Independent interval sieve. Removing composite moduli too is redundant."""
    allowed = bytearray([1]) * h
    for d in range(2, cut + 1):
        first = (-(p + 1)) % d
        if first < h:
            allowed[first:h:d] = bytes(1 + (h - 1 - first) // d)
    return allowed


def positive_semi(q, n):
    # f42 is increasing, and each real log is in [lg/G0,(lg+1)/G0].
    x, L = lg(q), lg(n)
    return G * poly(L + 1, x, M) // (L + 1) ** (M + 1), -(
        -G * poly(L, x + 1, M) // L ** (M + 1)
    )


def classify(n, fs, marks):
    rank = len(fs)
    if rank == 1:
        assert not marks
        return ZERO
    w = missing_weight(fs)
    z = site(n, fs, False)[0]["credit_deleted"] if rank in (2, 4) else ZERO
    val = add(ONE, add(z, flip(w)))
    for q in marks:
        val = add(val, flip(low_prime(q, n)))
    if marks and rank == 2:
        assert len(marks) == 1 and marks[0] == fs[0]
        narrow = positive_semi(fs[0], n)
        assert overlap(val, narrow) and narrow[0] > 0
        return narrow
    if marks:
        assert rank in (3, 4, 5) and val[1] < 0
    return val


def evaluate(p):
    H = 1 + isqrt(4 * p)
    factors = factor_interval(p, H)
    gap = next(i for i, fs in enumerate(factors) if len(fs) == 1)
    cut = integer_root(p**19, 100)
    sixth = integer_root(p, 6)
    sel_z = rough_sieve(p, H, cut)
    sel_sixth = rough_sieve(p, H, sixth)
    raw = {kind: dict.fromkeys(COLS, ZERO) for kind in ("full", "gap")}
    counts = {kind: Counter() for kind in raw}
    for i, fs in enumerate(factors):
        n = p + i + 1
        sf = len(set(fs)) == len(fs)
        assert bool(sel_sixth[i]) == (fs[0] ** 6 > p)
        assert bool(sel_z[i]) == (fs[0] ** 100 > p**19)
        kinds = ("full", "gap") if i < gap else ("full",)
        for kind in kinds:
            counts[kind].update(
                rough_sixth=sel_sixth[i], rough_z=sel_z[i], sf_z=int(sf and sel_z[i])
            )
        if not sf or not sel_sixth[i]:
            continue
        marks = [q for q in fs if q <= cut]
        assert bool(sel_z[i]) == (not marks)
        val = classify(n, fs, marks)
        rank = len(fs)
        for kind in kinds:
            c = counts[kind]
            sums = raw[kind]
            c["sf_sixth"] += 1
            c["marked" if marks else "unmarked"] += 1
            c["prime"] += int(rank == 1)
            sums["high"] = add(sums["high"], val)
            col = "marked" if marks else "unmarked"
            sums[col] = add(sums[col], val)
            if marks:
                c["one" if len(marks) == 1 else "many"] += 1
                c["rows"] += len(marks)
                if rank == 2:
                    c["positive"] += 1
                    sums["positive"] = add(sums["positive"], val)
                else:
                    label = "credit_one" if len(marks) == 1 else "credit_many"
                    sums[label] = add(sums[label], flip(val))
                    c[label] += 1
                    if rank == 3 and len(marks) == 1:
                        sums["single_triple"] = add(sums["single_triple"], flip(val))
                        c["single_triple"] += 1
                        if fs[1] ** 8 <= p**3:
                            sums["triple_375"] = add(sums["triple_375"], flip(val))
                        if fs[1] ** 100 <= p**39:
                            sums["triple_390"] = add(sums["triple_390"], flip(val))
    ref, _ = reference(p)
    output = {}
    L = lg(p)
    for kind, h in [("full", H), ("gap", gap)]:
        r, c = raw[kind], counts[kind]
        assert c["sf_sixth"] == c["sf_z"] + c["marked"] and c["sf_z"] == c["unmarked"]
        assert (
            c["marked"] == c["one"] + c["many"]
            and c["one"] == c["positive"] + c["credit_one"]
        )
        assert c["many"] == c["credit_many"]
        assert overlap(
            r["marked"],
            add(r["positive"], flip(add(r["credit_one"], r["credit_many"]))),
        )
        assert overlap(r["high"], add(r["marked"], r["unmarked"]))
        r["omit_single_triple"] = add(r["high"], r["single_triple"])
        r["no_credits"] = add(r["unmarked"], r["positive"])
        r["double_only"] = add(r["no_credits"], flip(r["credit_many"]))
        assert overlap(r["double_only"], add(r["high"], r["credit_one"]))
        vals = {}
        for col, (a, b) in r.items():
            x = [v * y for v in (a, b) for y in (L, L + 1)]
            vals[col] = F(min(x), h * S * G), F(max(x), h * S * G)
            assert vals[col][1] - vals[col][0] < F(1, 10**15)
        assert h == ref[kind, "true"][0] and overlap(
            ref[kind, "true"][1]["high19"], vals["high"]
        )
        output[kind] = h, c, vals
    return output


def main():
    opts = ArgumentParser(description=__doc__)
    opts.add_argument("--failures", action="store_true")
    show_fail = opts.parse_args().failures
    assert 2 * F(8, 9) ** M < F(1, 9)
    flags, _ = mangoldt_sieve(10_000_000)
    sample = {
        flags.find(b"\x01", 10**d + 9 * i * 10**d // 32)
        for d in range(3, 7)
        for i in range(32)
    }
    sample.add(flags.rfind(b"\x01", 0, 10_000_001))
    groups = {
        "records": set(RECORDS),
        "distributed": sample,
        "large": {10_000_019, 1_300_000_003, LARGE},
    }
    groups["all"] = set.union(*groups.values())
    assert len(groups["all"]) == 141
    totals = defaultdict(Counter)
    sums = defaultdict(lambda: dict.fromkeys(COLS, ZERO))
    raw_credit = defaultdict(lambda: dict.fromkeys(("credit_one", "credit_many"), ZERO))
    failures = defaultdict(list)
    for p in sorted(groups["all"]):
        for kind, (h, c, vals) in evaluate(p).items():
            tests = {
                col: at_most(vals[col], CAP)
                for col in (
                    "unmarked",
                    "high",
                    "double_only",
                    "no_credits",
                    "omit_single_triple",
                )
            }
            tests["triple_at_least_003"] = at_most(
                flip(vals["single_triple"]), -F(3, 1000)
            )
            tests["triple_at_least_030"] = at_most(
                flip(vals["single_triple"]), -F(3, 100)
            )
            tests["rest_at_most_2826"] = at_most(vals["omit_single_triple"], F("2.826"))
            for band in ("triple_375", "triple_390"):
                tests[band + "_at_least_030"] = at_most(flip(vals[band]), -F(".030"))
            tests["positive"] = at_most(vals["positive"], CAP_POS)
            tests["both_separate"] = tests["positive"] and tests["unmarked"]
            for panel, starts in groups.items():
                if p not in starts:
                    continue
                key = panel, kind
                totals[key].update(c)
                totals[key].update(windows=1)
                totals[key].update({"pass_" + k: int(ok) for k, ok in tests.items()})
                for col in COLS:
                    sums[key][col] = add(sums[key][col], vals[col])
                for col in raw_credit[key]:
                    # Undo normalization with directed log enclosures; this also
                    # reports the unnormalized sum of credits across incidences.
                    a, b = vals[col]
                    raw_credit[key][col] = add(
                        raw_credit[key][col],
                        (a * h * S / (lg(p) + 1), b * h * S / lg(p)),
                    )
            for col, ok in tests.items():
                if not ok:
                    failures[kind, col].append(p)
            if p in groups["records"] | groups["large"]:
                print(
                    "case",
                    p,
                    kind,
                    "h",
                    h,
                    "counts",
                    dict(c),
                    "values",
                    {k: round(float(a), 9) for k, (a, b) in vals.items()},
                )
    for key, t in sorted(totals.items()):
        print(
            "summary",
            key,
            dict(t),
            "means",
            {k: round(float(a / t["windows"]), 9) for k, (a, b) in sums[key].items()},
            "raw_credit",
            {k: round(float(a), 9) for k, (a, b) in raw_credit[key].items()},
        )
    if show_fail:
        for key, ps in sorted(failures.items()):
            print("failed", key, ps)
    assert (
        totals["all", "full"]["pass_high"] == 141
        and totals["all", "gap"]["pass_high"] == 94
    )
    print(
        "282 independent B1_62 high comparisons. All normalized interval widths below 1e-15."
    )


if __name__ == "__main__":
    main()

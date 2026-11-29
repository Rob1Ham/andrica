"""B1_80. Same-start semiprime cells, prime-power and joint-divisor observations.

Run python3 -B research/scratch/b1_80_semiprime_sectors.py. A raw B1_75
--dump file for the full 10^7 census can be reused with --census PATH.
--rows NEW_FILE retains all the finite per-cell and per-modulus observations.
"""

from argparse import ArgumentParser
from bisect import bisect_left, bisect_right
from collections import Counter
from functools import lru_cache
from math import isqrt
from pathlib import Path
import shutil
import subprocess
import tempfile

from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import RECORDS, S as LOG, lg, power
from b1_42_reciprocal_sample import mangoldt_sieve
from b1_55_pair_debit import G
from b1_63_marked_composites import classify
from b1_75_upper_scan import END, events

S = 10**12
# Every displayed or tested fixed-grid aggregate per start is enclosed in
# its computed value +/- EPS grid units; see the bound in the companion note.
EPS = 50000
LOW = 2796 * 10**9
HIGH = 2826 * 10**9
SMALL = ((19, 100), (1, 4), (1, 3), (2, 5), (47, 100), (12, 25), (247, 500))
LARGE = ((253, 500), (13, 25), (53, 100), (3, 5), (2, 3), (3, 4), (81, 100))
NAMED = (287347, 637883, 638159, 359761)
DIRECT = set(RECORDS) | set(NAMED)
POWER42 = S**42


def bounds(p, cutoffs):
    return [power(p, a, b) for a, b in cutoffs]


def weight(t, marked):
    if marked:
        return t + ((S - t) * t**42 - t * (S - t) ** 42) // POWER42
    return S + 2 * t


@lru_cache(None)
def genuine(q, c, marked):
    return weight(lg(q) * S // (lg(q) + lg(c)), marked)


def census(path):
    highs, lows = [], []
    chosen, total, max_upper, over305 = {}, 0, (0, 0), 0
    previous = 0
    with path.open() as stream:
        for line in stream:
            p, h, primes, jlo, jhi, rlo, rhi, _, _ = map(int, line.split())
            total += 1
            assert p > previous and h == 1 + isqrt(4 * p) and rhi - rlo <= 20
            previous = p
            assert rhi <= 305 * S // 100 or rlo > 305 * S // 100
            over305 += rlo > 305 * S // 100
            max_upper = max(max_upper, (rhi, p))
            if rlo > HIGH:
                highs.append(p)
            elif rhi <= LOW:
                lows.append(p)
            else:
                assert rlo > LOW and rhi <= HIGH
    assert (total, len(highs), len(lows)) == (664579, 2415, 659301)
    matches = {}
    for p in highs:
        i = bisect_left(lows, p)
        matches[p] = min(lows[max(0, i - 1) : i + 1], key=lambda x: (abs(x - p), x))
    use = set(highs) | set(matches.values()) | DIRECT
    with path.open() as stream:
        for line in stream:
            row = tuple(map(int, line.split()))
            if row[0] in use:
                chosen[row[0]] = row
    assert len(chosen) == len(use)
    print(
        "census n/high/passes/distinct-controls/selected/over3.05/max-upper-at",
        total,
        len(highs),
        len(lows),
        len(set(matches.values())),
        len(use),
        over305,
        max_upper,
    )
    return matches, chosen


def make_census(tmp):
    compiler = shutil.which("clang++") or shutil.which("g++")
    if not compiler:
        raise SystemExit("A C++17 compiler or an existing --census is required.")
    events(tmp / "events")
    src = Path(__file__).with_name("b1_75_upper_scan.cpp")
    subprocess.run([compiler, "-std=c++17", "-O3", src, "-o", tmp / "scan"], check=True)
    with (tmp / "rows").open("wb") as out:
        subprocess.run([tmp / "scan", str(END), tmp / "events"], stdout=out, check=True)
    return tmp / "rows"


def metrics(row, flags, primes, powers, all_powers):
    p, h, P, _, _, rlo, rhi, _, _ = row
    end = p + h
    logp = lg(p)

    def norm(x):
        return x * logp // (h * LOG)

    low, high = bounds(p, SMALL), bounds(p, LARGE)
    z = power(p, 1, 6)
    counts, costs = Counter(), Counter()
    unifs, floors, truths = Counter(), Counter(), Counter()
    balanced_q = []
    frozen_scores = Counter()
    label_rows = []
    for q in primes[bisect_right(primes, z) : bisect_right(primes, isqrt(end))]:
        i = bisect_left(low, q)
        first, last = max(q, p // q) + 1, end // q
        candidates = max(0, last - first + 1)
        # Positive-part length equals the continuum count in the clipped c>q row.
        numerator = max(0, end - max(p, q * q))
        frozen = weight(lg(q) * S // logp, i == 0)
        per_integer = frozen * LOG // (logp - lg(q))
        unifs[i] += numerator * per_integer // q
        floors[i] += candidates * per_integer
        if i == 6:
            balanced_q.append(q)
        observed_primes = 0
        for c in range(first, last + 1):
            if flags[c]:
                j = bisect_left(high, c)
                counts[i, j] += 1
                score = genuine(q, c, i == 0)
                costs[i, j] += score
                truths[i] += score
                observed_primes += 1
        frozen_scores[i] += observed_primes * frozen
        if p in DIRECT:
            label_rows.append(("q", q, first, last, candidates, observed_primes))
    # Sum each prime-power label with multiplicity n=d*k, even when nested.
    pp_count = [
        0,
        0,
        0,
        0,
    ]  # base prime/higher power crossed with partner composite/prime
    moment, reference, prime_partner_charge = 0, 0, 0
    for d in all_powers[
        bisect_right(all_powers, high[0]) : bisect_right(all_powers, high[2])
    ]:
        base = powers.get(d, d)
        charge = lg(base)
        first, last = p // d + 1, end // d
        hits = last - first + 1
        prime_hits = sum(flags[first : last + 1])
        if p in DIRECT:
            label_rows.append(("B", d, base, first, last, hits, prime_hits))
        kind = int(d != base) * 2
        pp_count[kind] += hits - prime_hits
        pp_count[kind + 1] += prime_hits
        moment += hits * charge
        prime_partner_charge += prime_hits * charge
        reference += h * charge // d
    # Retain raw q*d counts and rational reciprocal comparisons for each label d.
    # Groups may overlap by design. d is an extra divisor of n/q.
    dgroups = [[2], [3], [5], [7]]
    for a, b in [((0, 1), (3, 100)), ((7, 100), (14, 100))]:
        cut = bounds(p, (a, b))
        dgroups.append(
            primes[bisect_right(primes, cut[0]) : bisect_right(primes, cut[1])]
        )
    # Vaughan ranges suggested by B1_79 use ALL d, including composites.
    # d=1 is represented separately, and is excluded from these three ranges.
    dgroups.extend(
        [
            range(2, power(p, 3, 500) + 1),
            range(2, power(p, 21, 200) + 1),
            range(2, power(p, 39, 500) + 1),
        ]
    )
    partners = primes[bisect_right(primes, high[0]) : bisect_right(primes, high[1])]
    labels = [balanced_q] * (len(dgroups) - 1) + [partners]
    joint = []
    for group, (ds, row_labels) in enumerate(zip(dgroups, labels)):
        observed = ref = 0
        for q in row_labels:
            for d in ds:
                div = q * d
                raw = end // div - p // div
                if p in DIRECT:
                    label_rows.append(("qd", group, q, d, raw))
                observed += raw
                ref += h * S // div
        joint.append((observed, ref))
    if p in DIRECT:
        direct_counts, direct_pp, direct_joint = Counter(), [0] * 4, [0] * len(dgroups)
        for n, factors in enumerate(factor_interval(p, h), p + 1):
            if len(factors) == 2 and z < factors[0] < factors[1]:
                direct_counts[
                    bisect_left(low, factors[0]), bisect_left(high, factors[1])
                ] += 1
                q, c = factors
                marked = q <= low[0]
                exact = classify(n, factors, [q] if marked else [])
                calculated = genuine(q, c, marked)
                assert (
                    (calculated - 11) * G
                    <= exact[0] * S
                    <= exact[1] * S
                    <= (calculated + 11) * G
                )
            for base, multiplicity in Counter(factors).items():
                for k in range(1, multiplicity + 1):
                    d = base**k
                    if high[0] < d <= high[2]:
                        direct_pp[2 * int(k > 1) + int(flags[n // d])] += 1
                for j, (ds, row_labels) in enumerate(zip(dgroups, labels)):
                    if base in row_labels:
                        direct_joint[j] += sum((n // base) % d == 0 for d in ds)
        assert (
            counts == direct_counts
            and pp_count == direct_pp
            and [a for a, b in joint] == direct_joint
        )
    bands = [norm(truths[i]) for i in range(8)]
    integer_density = [norm(floors[i]) for i in range(8)]
    length_density = [norm(unifs[i]) for i in range(8)]
    cells = {k: norm(v) for k, v in costs.items()}

    def comp(x):
        return x * S // (h * LOG)

    return dict(
        p=p,
        h=h,
        P=P,
        R=(rlo + rhi) // 2,
        bands=bands,
        frozen=[norm(frozen_scores[i]) for i in range(8)],
        label_rows=label_rows,
        counts=counts,
        cells=cells,
        length=length_density,
        integer=integer_density,
        pp=pp_count,
        B=comp(moment),
        Bprime=comp(prime_partner_charge),
        Berr=comp(moment - reference),
        joint=joint,
        dcounts=[len(ds) for ds in dgroups],
        Q=len(balanced_q),
    )


def threshold(value, cut):
    assert abs(value - cut) > EPS, ("ambiguous threshold", value, cut)
    return value > cut


def series(xs):
    return " ".join(f"{x / S:.8f}" for x in xs)


def summarize(matches, data):
    pairs = [(data[p], data[q]) for p, q in matches.items()]
    number = len(pairs)

    def mean(fn):
        return sum(fn(a) - fn(b) for a, b in pairs) // number

    def group(row, k):
        if k == "B":
            return sum(v for (i, j), v in row["cells"].items() if j in (1, 2))
        if k == "balanced":
            return row["bands"][6]
        if k == "all":
            return sum(row["bands"])
        return row["bands"][int(k)]

    print(
        "mean R and same-start semiprime difference",
        series([mean(lambda x: x["R"]), mean(lambda x: sum(x["bands"]))]),
    )
    print(
        "mean high / matched R and total semiprime / integer and length references",
        *[
            series(
                [
                    sum(row[k] if k == "R" else sum(row[k]) for row in rows) // number
                    for k in ("R", "bands", "integer", "length")
                ]
            )
            for rows in zip(*pairs)
        ],
    )
    print("mean paired genuine / floor-minus-length / genuine-minus-integer by q band")
    for i in range(8):
        a = mean(lambda r: r["bands"][i])
        b = mean(lambda r: r["integer"][i])
        c = mean(lambda r: r["length"][i])
        print(i, series((a, b - c, a - b)))
    matrix = Counter()
    for a, b in pairs:
        matrix.update(a["cells"])
        matrix.subtract(b["cells"])
    print("mean paired nonempty cells (q,c) increasing cutoff indexes")
    print(
        " ".join(
            f"{i},{j}={v / (S * number):.8f}" for (i, j), v in sorted(matrix.items())
        )
    )
    print(
        "sector; still >2.826 after removal; after replacement at 2.826/2.796; mean difference"
    )
    for k in ["balanced", "B", "all", *map(str, range(8))]:
        dropped = [a["R"] - group(a, k) for a, b in pairs]
        replaced = [x + group(b, k) for x, (a, b) in zip(dropped, pairs)]
        print(
            k,
            sum(threshold(v, HIGH) for v in dropped),
            sum(threshold(v, HIGH) for v in replaced),
            sum(threshold(v, LOW) for v in replaced),
            series([mean(lambda r: group(r, k))]),
        )
    for key in ("Berr", "Bprime"):
        print(
            "paired high/low means",
            key,
            series([sum(row[key] for row in rows) // number for rows in zip(*pairs)]),
        )
    print("paired mean observed q*d minus reciprocal per N by group")
    for i in range(len(pairs[0][0]["joint"])):

        def err(r):
            obs, ref = r["joint"][i]
            return (obs * S - ref) * lg(r["p"]) // (r["h"] * LOG)

        print(
            i, series([sum(err(row) for row in rows) // number for rows in zip(*pairs)])
        )
    print(
        "records and peak controls: p h P R | genuine q bins | integer-site reference bins | B all/prime-partner/error | raw pp | balanced q | joint counts:references"
    )
    for p in dict.fromkeys((*NAMED, *RECORDS)):
        r = data[p]
        print(
            p,
            r["h"],
            r["P"],
            series([r["R"]]),
            "|",
            series(r["bands"]),
            "|",
            series(r["integer"]),
            "|",
            series([r["B"], r["Bprime"], r["Berr"]]),
            "|",
            r["pp"],
            "|",
            r["Q"],
            "|",
            " ".join(f"{a}:{b / S:.5f}" for a, b in r["joint"]),
        )
        if p in NAMED:
            print(
                "  cells count:whole score",
                " ".join(
                    f"{i},{j}={n}:{r['cells'][i, j] / S:.8f}"
                    for (i, j), n in sorted(r["counts"].items())
                ),
            )
    for p in (638159, 359761):
        a, b = data[637883], data[p]
        print(
            "637883 minus",
            p,
            "R, total semiprime, conditional prime, floor, length, non-semi",
            series(
                (
                    a["R"] - b["R"],
                    sum(a["bands"]) - sum(b["bands"]),
                    sum(a["bands"])
                    - sum(b["bands"])
                    - sum(a["integer"])
                    + sum(b["integer"]),
                    sum(a["integer"])
                    - sum(b["integer"])
                    - sum(a["length"])
                    + sum(b["length"]),
                    sum(a["length"]) - sum(b["length"]),
                    a["R"] - b["R"] - sum(a["bands"]) + sum(b["bands"]),
                )
            ),
        )
    for group, rows in zip(("high", "matched"), zip(*pairs)):
        pure = [sum(r["frozen"]) - sum(r["integer"]) for r in rows]
        site = [sum(r["bands"]) - sum(r["frozen"]) for r in rows]
        adjusted = [r["R"] - v for r, v in zip(rows, pure)]
        print(
            "cofactor primality excess / moving-weight correction",
            group,
            series((sum(pure) // number, sum(site) // number, min(pure), max(pure))),
            "adjusted above 2.796,2.826",
            sum(threshold(v, LOW) for v in adjusted),
            sum(threshold(v, HIGH) for v in adjusted),
            "largest at",
            max((v, r["p"]) for v, r in zip(adjusted, rows)),
        )
    for key in ("bands", "prime", "frozen-prime"):
        differences = []
        for a, b in pairs:
            val = sum(a["bands"]) - sum(b["bands"])
            if key == "prime":
                val -= sum(a["integer"]) - sum(b["integer"])
            if key == "frozen-prime":
                val = (
                    sum(a["frozen"])
                    - sum(b["frozen"])
                    - sum(a["integer"])
                    + sum(b["integer"])
                )
            differences.append(val)
        print(
            key,
            "positive paired differences",
            sum(threshold(v, 0) for v in differences),
            number,
        )


def residual_gate(matches, data):
    """The B1_81 residual keeps higher ranks and the frozen cofactor-primality excess."""

    def value(row):
        return row["R"] - sum(row["bands"]) + sum(row["frozen"]) - sum(row["integer"])

    groups = {
        "all": list(data.values()),
        "high": [data[p] for p in matches],
        "control-unique": [data[p] for p in sorted(set(matches.values()))],
        "control-weighted": [data[p] for p in matches.values()],
        "records": [data[p] for p in RECORDS],
    }
    cuts = (S // 2, 3 * S // 5, 6067 * S // 10000, 7 * S // 10, 4 * S // 5)
    for name, rows in groups.items():
        measured = [(value(row), row["p"]) for row in rows]
        print(
            "joint residual",
            name,
            len(measured),
            "thresholds .5/.6/.6067/.7/.8",
            [sum(threshold(v, cut) for v, p in measured) for cut in cuts],
            "max/grid",
            max(measured),
            "largest .6067 crossing",
            max((p for v, p in measured if threshold(v, cuts[2])), default=None),
        )
    print(
        "joint residual named/grid", [(p, value(data[p])) for p in (*NAMED, *RECORDS)]
    )


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--census", type=Path)
    cli.add_argument("--rows", type=Path)
    args = cli.parse_args()
    with tempfile.TemporaryDirectory(prefix="andrica-b180-") as tmp:
        matches, selected = census(args.census or make_census(Path(tmp)))
    end = max(p + row[1] for p, row in selected.items())
    flags, powers = mangoldt_sieve(end)
    primes = [p for p in range(2, max(power(end, 53, 100), isqrt(end)) + 1) if flags[p]]
    all_powers = sorted(primes + [x for x in powers if x <= power(end, 53, 100)])
    data = {
        p: metrics(row, flags, primes, powers, all_powers)
        for p, row in selected.items()
    }
    summarize(matches, data)
    residual_gate(matches, data)
    if args.rows:
        import json

        with args.rows.open("x") as out:
            for p, r in data.items():
                obj = dict(r, control=matches.get(p))
                for key in ("counts", "cells"):
                    obj[key] = [[*k, v] for k, v in sorted(r[key].items())]
                print(json.dumps(obj), file=out)


if __name__ == "__main__":
    main()

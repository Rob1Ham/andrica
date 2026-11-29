"""Certified exhaustive full-window J and R=J+T census to 10^7.

Run python3 -B research/scratch/b1_75_upper_scan.py . Needs Python 3 and a
C++17 compiler. All intermediate files are confined to a temporary directory.
Use --dump /path/to/file to retain all nine integer columns (described below).
"""

from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import shutil
import subprocess
import tempfile

from b1_31_visible_cofactor_rows import LARGE, RECORDS
from b1_25_transfer_gate import factor_interval
from b1_42_reciprocal_sample import mangoldt_sieve
from b1_55_pair_debit import add
from b1_63_marked_composites import classify
from b1_69_complementary_rows import normalize
from b1_73_rough_packet import packet_sites

END = 10**7
Q = 10**12
A = 2796 * 10**9
B = 2826 * 10**9


def events(path):
    # Only prime changes affect the two cutoffs. Find the FIRST integer x
    # for q^100<=x^19 by bisection; rough q is excluded starting from q^6.
    primes = [q for q in range(2, 100) if all(q % d for d in range(2, isqrt(q) + 1))]
    assert 100**100 > END**19
    jumps = {2}
    for q in primes:
        if q**6 <= END:
            jumps.add(q**6)
        if q**100 <= END**19:
            a, b = 1, END
            while b - a > 1:
                m = (a + b) // 2
                if q**100 <= m**19:
                    b = m
                else:
                    a = m
            assert (b - 1) ** 19 < q**100 <= b**19
            jumps.add(b)
    states = []
    with path.open("w") as out:
        for p in sorted(jumps):
            z = max([1] + [q for q in primes if q**6 <= p])
            v = max([1] + [q for q in primes if q**100 <= p**19])
            print(p, z, v, file=out)
            states.append((p, z, v))
    return states


def above(iv, cut):
    if iv[0] > cut:
        return True
    assert iv[1] <= cut, ("threshold unresolved", iv, cut)
    return False


@dataclass
class Row:
    p: int
    h: int
    count: int
    j: tuple
    r: tuple
    pn: tuple

    @classmethod
    def read(cls, line):
        p, h, n, a, b, c, d, e, f = map(int, line.split())
        return cls(p, h, n, (a, b), (c, d), (e, f))

    def display(self):
        def rounded(iv):
            return f"{iv[0] / Q:.10f}..{iv[1] / Q:.10f}"

        return f"p={self.p} h={self.h} P={self.count} P/N={rounded(self.pn)} J/N={rounded(self.j)} R/N={rounded(self.r)}"


class Cohort:
    def __init__(self):
        self.count = Counter()
        self.top = {}
        self.runner = {}
        self.first = {}

    def add(self, r, jhi, jtop, rhi, rtop):
        self.count.update(
            n=1,
            J2796=jhi,
            J2826=jtop,
            R2796=rhi,
            R2826=rtop,
            middle=int(rhi and not rtop),
            R_high_J_pass=int(rhi and not jhi),
            middle_J_pass=int(rhi and not rtop and not jhi),
        )
        for k, yes in [
            ("J2796", jhi),
            ("J2826", jtop),
            ("R2796", rhi),
            ("R2826", rtop),
        ]:
            if yes and k not in self.first:
                self.first[k] = r
        for k, (a, b) in [("maxJ", r.j), ("maxR", r.r), ("minP", (-r.pn[1], -r.pn[0]))]:
            prev = self.top.get(k)
            if prev is None or a > prev[0]:
                if prev:
                    self.runner[k] = max(self.runner.get(k, -100 * Q), prev[1])
                self.top[k] = (a, b, r)
            else:
                self.runner[k] = max(self.runner.get(k, -100 * Q), b)

    def check(self):
        for k, (a, _, _) in self.top.items():
            assert a > self.runner.get(k, -100 * Q), ("extremum unresolved", k)


def calculate(path, flags, sample, states, limit):
    groups = {
        name: Cohort()
        for name in (
            "all",
            "p>=1000",
            "P<=.90N",
            "P<=.80N",
            "prior_in_range",
            "R>2.796",
            "R>2.826",
            "J>2.796",
            "no-mark-prime",
            "mark-prime",
            "p>=1m",
            "p>=5m",
            "p>=9m",
        )
    }
    selected = {}
    extra_checks = {}
    near = {k: (100 * Q, 0) for k in ("J2796", "R2796", "J2826", "R2826")}
    maximum_width = 0
    last = i_state = 0
    with path.open() as src:
        for line in src:
            r = Row.read(line)
            assert last < r.p <= END and flags[r.p] and r.h == isqrt(4 * r.p) + 1
            last = r.p
            width = max(b - a for a, b in (r.j, r.r, r.pn))
            assert 0 <= width < 20000
            maximum_width = max(maximum_width, width)
            jhi, jtop = above(r.j, A), above(r.j, B)
            rhi, rtop = above(r.r, A), above(r.r, B)
            assert not jhi or rhi
            assert not jtop or rtop
            for name, x, b in [
                ("J2796", r.j, A),
                ("J2826", r.j, B),
                ("R2796", r.r, A),
                ("R2826", r.r, B),
            ]:
                near[name] = min(near[name], (max(b - x[1], x[0] - b), r.p))
            while i_state + 1 < len(states) and states[i_state + 1][0] <= r.p:
                i_state += 1
            cohorts = [
                "all",
                "no-mark-prime"
                if states[i_state][1] == states[i_state][2]
                else "mark-prime",
            ]
            for lower, name in (
                (10**6, "p>=1m"),
                (5 * 10**6, "p>=5m"),
                (9 * 10**6, "p>=9m"),
            ):
                if r.p >= lower:
                    cohorts.append(name)
            if r.p >= 1000:
                cohorts.append("p>=1000")
                if not above(r.pn, 9 * Q // 10):
                    cohorts.append("P<=.90N")
                if not above(r.pn, 8 * Q // 10):
                    cohorts.append("P<=.80N")
            if r.p in sample:
                selected[r.p] = r
                cohorts.append("prior_in_range")
            if r.p in (2, 3, 5, 359761, 638159):
                extra_checks[r.p] = r
            if rtop and not jhi:
                print("R above 2.826 while J passes 2.796", r.display())
                extra_checks[r.p] = r
            if rhi:
                cohorts.append("R>2.796")
            if rtop:
                cohorts.append("R>2.826")
            if jhi:
                cohorts.append("J>2.796")
            for name in cohorts:
                groups[name].add(r, jhi, jtop, rhi, rtop)
    assert groups["all"].count["n"] == flags.count(1, 0, limit + 1)
    assert len(selected) == len(sample)
    if limit == END:
        assert groups["all"].count["n"] == 664579 and len(selected) == 138
    selected.update(extra_checks)
    for group in groups.values():
        group.check()
    print(
        "Maximum normalized enclosure width",
        maximum_width,
        "/10^12",
        "nearest thresholds",
        near,
    )
    for name, g in groups.items():
        print(
            "cohort",
            name,
            dict(g.count),
            "first crossings",
            {k: v.p for k, v in g.first.items()},
        )
        for k, (_, _, r) in g.top.items():
            print(name, k, r.display())
            selected[r.p] = r
        for r in g.first.values():
            selected[r.p] = r
    return selected


def verify(selected, flags, complete):
    # Independent factorizations of complete windows plus B1_59 coupon weights.
    # The three above-range starts also verify the preceding 141-case comparison.
    above_range = (10_000_019, 1_300_000_003, LARGE) if complete else ()
    for p in sorted(set(selected) | set(above_range)):
        windows, widths, _ = packet_sites(p, flags)
        w = windows["full"]
        h = widths["full"]
        j = normalize(w["J"], p, h)
        r = normalize(add(w["J"], w["T_all"]), p, h)
        if p in selected:
            v = selected[p]
            assert v.h == h and max(F(v.j[0], Q), j[0]) <= min(F(v.j[1], Q), j[1])
            assert max(F(v.r[0], Q), r[0]) <= min(F(v.r[1], Q), r[1])
        if p in RECORDS or p in above_range:
            print("independent", p, "J/N", float(j[0]), "R/N", float(r[0]))
        if p in above_range:
            assert r[1] < F(2796, 1000)
    print(
        "Independently verified",
        len(selected),
        "in-range windows plus",
        len(above_range),
        "earlier large controls.",
    )


def rank_breakdown(p):
    h = 1 + isqrt(4 * p)
    amounts = {
        k: ((0, 0), (0, 0), 0) for k in (1, 2, 3, 4, 5, "height-strip", "site-strip")
    }
    for i, fs in enumerate(factor_interval(p, h), 1):
        n = p + i
        if len(set(fs)) != len(fs) or fs[0] ** 6 <= p:
            continue
        rank = len(fs)
        marks = [q for q in fs if q**100 <= p**19]
        j = classify(n, fs, marks)
        r = (0, 0) if rank == 3 and len(marks) == 1 else j
        keys = [rank]
        if rank == 2:
            for target, scale in (("height-strip", p), ("site-strip", n)):
                if fs[0] ** 25 > scale**12 and fs[0] ** 500 <= scale**247:
                    keys.append(target)
        for k in keys:
            a, b, count = amounts[k]
            amounts[k] = add(a, j), add(b, r), count + 1
    for k, (a, b, count) in amounts.items():
        j, r = normalize(a, p, h), normalize(b, p, h)
        assert max(j[1] - j[0], r[1] - r[0]) < F(1, 10**15)
        print("rank", p, k, count, "J/N", float(j[0]), "R/N", float(r[0]))


def main():
    opts = ArgumentParser(description=__doc__)
    opts.add_argument(
        "--limit",
        type=int,
        default=END,
        help="inclusive prime-start cutoff, 2 to 10000000",
    )
    opts.add_argument(
        "--sanitize",
        action="store_true",
        help="compile with undefined-behavior and overflow checks",
    )
    opts.add_argument(
        "--dump",
        type=Path,
        help="retain p,h,P,Jlo,Jhi,Rlo,Rhi,Plo,Phi (scores in 10^-12 units)",
    )
    args = opts.parse_args()
    if not 2 <= args.limit <= END:
        opts.error("--limit must be in [2,10000000]")
    flags, _ = mangoldt_sieve(END)
    sample = {
        flags.find(b"\x01", 10**d + 9 * i * 10**d // 32)
        for d in range(3, 7)
        for i in range(32)
    }
    sample |= set(RECORDS) | {flags.rfind(b"\x01", 0, END + 1)}
    sample = {p for p in sample if p <= args.limit}
    with tempfile.TemporaryDirectory(prefix="andrica-b175-") as tmp:
        base = Path(tmp)
        states = events(base / "events")
        binary = base / "scan"
        code = Path(__file__).with_suffix(".cpp")
        compiler = shutil.which("clang++") or shutil.which("g++")
        if compiler is None:
            raise SystemExit("C++17 compiler required")
        options = ["-std=c++17", "-O3", "-Wall", "-Wextra"]
        if args.sanitize:
            options += ["-fsanitize=undefined", "-fno-sanitize-recover=undefined"]
        subprocess.run([compiler, *options, str(code), "-o", str(binary)], check=True)
        output = base / "rows"
        with output.open("wb") as o:
            subprocess.run(
                [binary, str(args.limit), base / "events"], stdout=o, check=True
            )
        selected = calculate(output, flags, sample, states, args.limit)
        if args.dump:
            with args.dump.open("xb") as dest, output.open("rb") as src:
                shutil.copyfileobj(src, dest)
    verify(selected, flags, args.limit == END)
    for p in (287347, 637883, 638159, 359761):
        if p <= args.limit:
            rank_breakdown(p)


if __name__ == "__main__":
    main()

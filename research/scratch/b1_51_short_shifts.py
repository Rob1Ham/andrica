"""B1_51. Exact short shifts of the support in mem_richertP2WindowSupport_iff.

Run python3 -B research/scratch/b1_51_short_shifts.py. Every unordered pair is
counted once, in increasing order of site. R(h) splits into two semiprimes,
two primes, or one of each. For moduli with a factor >= the Lean rough cutoff
only an explicitly unit-restricted subset is used and reported separately.
"""

from collections import Counter, defaultdict, deque
from argparse import ArgumentParser
from math import gcd, isqrt, prod

from b1_23_richert_gate import RECORDS, primes_to
from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import LARGE, S, lg, power
from b1_42_reciprocal_sample import mangoldt_sieve
from b1_45_exceptional_rows import primes_in_row

STARTS = (*RECORDS, 10_000_019, 1_300_000_003, LARGE)
MODULI = (1, 2, 6, 30)


def classify(p, flags, base):
    H = 1 + isqrt(4 * p)
    fs = factor_interval(p, H)
    z = power(p, 117, 800)
    y = power(p, 117, 274)
    b = power(p, 8307, 54800)
    lp = lg(p)
    marks = {}
    for i, fac in enumerate(fs, 1):
        n = p + i
        assert prod(fac) == n
        if len(fac) > 2:
            continue
        charged = {q for q in fac if z <= q <= y}
        assert len(charged) <= 1
        clean = all(n % (q * q) for q in charged)
        positive = True
        if charged:
            q = next(iter(charged))
            # Lambda=129/200, y=p^(117/274). For a single penalty the
            # literal weight is positive iff 54800 log(q)>8307 log(p).
            lower = 54800 * lg(q) - 8307 * (lp + 1)
            upper = 54800 * (lg(q) + 1) - 8307 * lp
            assert lower > 0 or upper < 0
            positive = lower > 0
        eligible = min(fac) >= z and clean and positive
        assert eligible == (len(fac) == 1 or fac[0] > b)
        if eligible:
            marks[i] = len(fac)
    # Independent prime-products enumeration: u<=v (includes u=v), with a
    # segmented sieve for v, rather than the membership scan over integer sites.
    check = {q - p: 1 for q in primes_in_row(p + 1, p + H, flags, base)}
    for u in base:
        if u * u > p + H:
            break
        if u <= b:
            continue
        for v in primes_in_row(max(u, p // u + 1), (p + H) // u, flags, base):
            i = u * v - p
            assert i not in check
            check[i] = 2
    assert check == marks
    return H, z, sorted(marks.items())


def bitmask(h, positions):
    bs = bytearray((h + 7) // 8)
    for i in positions:
        bs[(i - 1) // 8] |= 1 << ((i - 1) % 8)
    return int.from_bytes(bs, "little")


def histograms(h, marks, D):
    L = min(h - 1, D)
    v = bitmask(h, (i for i, t in marks))
    p = bitmask(h, (i for i, t in marks if t == 1))
    s = bitmask(h, (i for i, t in marks if t == 2))
    assert p | s == v and not p & s
    out = [(0, 0, 0, 0)]
    for r in range(1, L + 1):
        total = ((v >> r) & v).bit_count()
        semis = ((s >> r) & s).bit_count()
        primes = ((p >> r) & p).bit_count()
        mixed = (((s >> r) & p) | ((p >> r) & s)).bit_count()
        assert total == semis + primes + mixed
        out.append((total, semis, primes, mixed))
    if h <= 300:
        check = [[0, 0, 0, 0] for _ in out]
        for k, (i, u) in enumerate(marks):
            for j, vv in marks[k + 1 :]:
                if j - i > L:
                    break
                row = check[j - i]
                row[0] += 1
                row[1 if u == vv == 2 else 2 if u == vv == 1 else 3] += 1
        assert all(tuple(a) == b for a, b in zip(check, out))
    return out


def collect(p, h, marks, D, q, profile):
    phi = sum(gcd(r, q) == 1 for r in range(q))
    cells = (h + D - 1) // D * phi
    groups = Counter()
    sliding = defaultdict(deque)
    recent = defaultdict(Counter)
    sweep = [0] * 4
    for i, t in marks:
        a = (p + i) % q
        assert gcd(a, q) == 1
        groups[(i - 1) // D, a] += 1
        queue = sliding[a]
        counts = recent[a]
        while queue and queue[0][0] < i - D:
            _, old = queue.popleft()
            counts[old] -= 1
        sweep[0] += counts[1] + counts[2]
        if t == 1:
            sweep[2] += counts[1]
            sweep[3] += counts[2]
        else:
            sweep[1] += counts[2]
            sweep[3] += counts[1]
        counts[t] += 1
        queue.append((i, t))
    rows = [(r, profile[r]) for r in range(q, len(profile), q)]
    sums = tuple(sum(v[t] for _, v in rows) for t in range(4))
    assert sums == tuple(sweep)
    in_cells = sum(v * (v - 1) // 2 for v in groups.values())
    M = len(marks)
    rhs = M * M - cells * M
    assert rhs <= 2 * cells * in_cells <= 2 * cells * sums[0]
    need = max(0, -(-rhs // (2 * cells)))
    per_lag = -(-need // len(rows)) if rows else 0
    assert rows or not need
    top = max(rows, key=lambda w: (w[1][0], -w[0]), default=(0, (0, 0, 0, 0)))
    max_s = max((v[1] for r, v in rows), default=0)
    assert top[1][0] >= per_lag
    # The same bound also holds when only the actual semiprimes are used.
    ms = sum(t == 2 for i, t in marks)
    assert 2 * cells * sums[1] >= ms * ms - cells * ms
    semi_need = max(0, -(-(ms * ms - cells * ms) // (2 * cells)))
    return dict(
        M=M,
        ms=ms,
        B=cells,
        need=need,
        sums=sums,
        per=per_lag,
        top=top,
        max_s=max_s,
        in_cells=in_cells,
        semi_need=semi_need,
    )


def main():
    args = ArgumentParser(description=__doc__)
    args.add_argument(
        "--histogram",
        type=int,
        choices=STARTS,
        metavar="START",
        help="Print every eligible lag and pair type at ceil(log(start)^2).",
    )
    show = args.parse_args().histogram
    flags, _ = mangoldt_sieve(10_000_000)
    base = primes_to(isqrt(LARGE + 1 + isqrt(4 * LARGE)))
    panels = defaultdict(Counter)
    for p in STARTS:
        assert all(p % q for q in base if q * q <= p)
        H, z, sites = classify(p, flags, base)
        lp = lg(p)
        # The illustrative coefficient 1/10000 has no effective onset here.
        # Even its nominal full-window right-hand side is <1 at these heights.
        assert H * S < 10_000 * lp
        D1 = (lp // S) + 1
        D2 = lp * lp // (S * S) + 1
        assert (D1 - 1) * S < lp and lp + 1 < D1 * S
        assert (D2 - 1) * S * S < lp**2 and (lp + 1) ** 2 < D2 * S * S
        gap = next(i for i, t in sites if t == 1) - 1
        for domain, h in [("full", H), ("interior", gap)]:
            local = [(i, t) for i, t in sites if i <= h]
            if domain == "interior":
                assert all(t == 2 for i, t in local)
            for q in MODULI:
                eligible = all(r < z for r in (2, 3, 5) if q % r == 0)
                retained = [(i, t) for i, t in local if gcd(p + i, q) == 1]
                if eligible:
                    assert retained == local
                kind = "all_support" if eligible else "unit_subset_only"
                for scale, D in [("log", D1), ("log²", D2)]:
                    profile = histograms(h, retained, D)
                    row = collect(p, h, retained, D, q, profile)
                    if p == show and scale == "log²":
                        for shift in range(q, len(profile), q):
                            print(
                                "histogram", p, domain, kind, q, shift, *profile[shift]
                            )
                    key = domain, kind, scale, q
                    cnt = panels[key]
                    cnt.update(
                        cases=1,
                        positive_bound=int(row["need"] > 0),
                        semis_cover_bound=int(
                            row["need"] > 0 and row["sums"][1] >= row["need"]
                        ),
                        semis_cover_lag=int(
                            row["per"] > 0 and row["max_s"] >= row["per"]
                        ),
                        semis_cover_top_demand=int(
                            row["per"] > 0 and row["top"][1][1] >= row["per"]
                        ),
                        all_pairs=row["sums"][0],
                        semipairs=row["sums"][1],
                        witness_count=row["M"],
                        lost=len(local) - len(retained),
                        brute_cases=int(h <= 300),
                    )
                    if scale == "log²" and (
                        p == LARGE or (p in RECORDS and q in (1, 30))
                    ):
                        print(
                            "gate",
                            p,
                            domain,
                            "h z D q",
                            h,
                            z,
                            D,
                            q,
                            kind,
                            "M/semis/B/need",
                            row["M"],
                            row["ms"],
                            row["B"],
                            row["need"],
                            "total/SS/PP/mixed",
                            row["sums"],
                            "per-lag need",
                            row["per"],
                            "peak (lag; total/SS/PP/mixed)",
                            row["top"],
                            "max SS",
                            row["max_s"],
                            "need from M_semis",
                            row["semi_need"],
                        )
    for key, c in sorted(panels.items()):
        print("summary", key, dict(c))
    print(
        "Every incidence, support predicate, full pair sum, split and integer inequality passed."
    )


if __name__ == "__main__":
    main()

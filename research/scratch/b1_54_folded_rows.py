"""B1_54. Fold the cubic minorant at sqrt(n) on odd, squarefree rough sites.

Run python3 -B research/scratch/b1_54_folded_rows.py. Inputs are the 141
B1_54 prime starts, with H=1+isqrt(4p) or the genuine gap interior length.
Each count/mass is normalized by the actual length divided by log(p).
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from math import isqrt

from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import RECORDS, LARGE, S, lg
from b1_42_reciprocal_sample import mangoldt_sieve
from b1_54_cubic_minorant import G, cubic, kernel

NAMES = (
    "base",
    "single",
    "L1",
    "double",
    "triple",
    "squarefree",
    "power",
    "nonsquarefree_debit",
    "clean",
    "original",
    "lower_no_powers",
    "lower_with_powers",
    "lower_squarefree",
)


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def overlap(x, y):
    return max(x[0], y[0]) <= min(x[1], y[1])


def folded_site(n, fs):
    tag, original, sf = cubic(n, fs, False)
    z = 0, 0
    pieces = {k: z for k in NAMES}
    hits = Counter()
    if sf:
        logs = [lg(q) for q in fs]
        L = sum(logs)
        D = L**3
        K = [D - 2 * kernel(L, x) if q * q < n else 0 for q, x in zip(fs, logs)]
        lam = (-1) ** len(fs)
        # lambda(n/q)=-lambda(n) and the prime logs sum to L exactly in
        # this polynomial ring. Both sides represent lambda(n) times L1(n).
        assert lam * (D - sum(K)) == sum(-lam * (k - x * L**2) for k, x in zip(K, logs))
    if not sf:
        keep = "power" if tag == "pure" else "nonsquarefree_debit"
        pieces[keep] = original
        assert keep == "power" or original[1] <= 0
    elif len(fs) % 2 == 0:
        assert original == z
    else:
        pieces["base"] = G, G
        hits["odd_squarefree"] = 1
        # Distinct prime logs form exact formal inputs for the polynomial identity.
        formalL = sum(lg(q) for q in fs)
        logs = lg(n)
        polys = [(1, 0, 0)]
        for q in fs:
            y = lg(q)
            polys += [(d * q, k + 1, x + y) for d, k, x in polys]
        folded = formalL**3
        for d, arity, x in polys:
            if d == 1 or d * d >= n:
                continue
            # For t=p^(1/6), three distinct factors have product greater
            # than t(t+1)(t+2)>sqrt(p)+1>=sqrt(n) throughout the window.
            assert 1 <= arity <= 2
            label = ("single", "double", "triple")[arity - 1]
            ld = lg(d)
            assert 2 * (ld + 1) < logs
            # g(t)=1-2*(3t²-2t³) is decreasing on [0,1/2].
            lo = G * (logs**3 - 2 * kernel(logs, ld + 1)) // logs**3
            hi = -(-G * ((logs + 1) ** 3 - 2 * kernel(logs + 1, ld)) // (logs + 1) ** 3)
            assert 0 <= lo <= hi <= G
            v = (lo, hi) if arity == 2 else (-hi, -lo)
            pieces[label] = add(pieces[label], v)
            hits[label] += 1
            folded += (-1) ** arity * (formalL**3 - 2 * kernel(formalL, x))
        direct = sum(
            (-1) ** arity * kernel(formalL, formalL - x) for d, arity, x in polys
        )
        assert folded == direct
        pieces["squarefree"] = add(
            add(pieces["base"], pieces["single"]),
            add(pieces["double"], pieces["triple"]),
        )
        assert overlap(pieces["squarefree"], original)
    pieces["clean"] = add(pieces["squarefree"], pieces["nonsquarefree_debit"])
    pieces["original"] = add(pieces["clean"], pieces["power"])
    assert overlap(pieces["original"], original)
    # Omit the positive rows directly, avoiding losses from interval subtraction.
    pieces["L1"] = add(pieces["base"], pieces["single"])
    pieces["lower_squarefree"] = add(pieces["L1"], pieces["triple"])
    pieces["lower_no_powers"] = add(
        pieces["lower_squarefree"], pieces["nonsquarefree_debit"]
    )
    pieces["lower_with_powers"] = add(pieces["lower_no_powers"], pieces["power"])
    hits["squarefree"] = int(sf)
    hits["rough"] = 1
    hits["repeated_two_prime_sites"] = int(tag == "two_repeated")
    hits["non_squarefree"] = int(not sf)
    return pieces, hits


def decide(iv, goal, strict):
    lo, hi = iv
    if strict:
        if lo > goal:
            return True
        assert hi <= goal
    else:
        if lo >= goal:
            return True
        assert hi < goal
    return False


def main():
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
    ranges = defaultdict(dict)
    for p in sorted(groups["all"]):
        assert all(p % q for q in range(2, isqrt(p) + 1))
        H = 1 + isqrt(4 * p)
        factors = factor_interval(p, H)
        gap = next(i for i, f in enumerate(factors) if len(f) == 1)
        sums = {kind: {k: (0, 0) for k in NAMES} for kind in ("full", "gap")}
        counts = {kind: Counter() for kind in sums}
        for i, fs in enumerate(factors, 1):
            if fs[0] ** 6 <= p:
                continue
            part, hits = folded_site(p + i, fs)
            for kind in ("full", "gap") if i <= gap else ("full",):
                counts[kind].update(hits)
                for k in NAMES:
                    sums[kind][k] = add(sums[kind][k], part[k])
        for kind, h in [("full", H), ("gap", gap)]:

            def norm(v):
                lp = lg(p)
                u = [x * y for x in v for y in (lp, lp + 1)]
                return F(min(u), G * h * S), F(max(u), G * h * S)

            vals = {k: norm(v) for k, v in sums[kind].items()}
            assert all(y - x < F(1, 10**16) for x, y in vals.values())
            assert overlap(add(vals["lower_no_powers"], vals["double"]), vals["clean"])
            if kind == "gap":
                assert vals["lower_no_powers"][1] <= 0
            for name, starts in groups.items():
                if p not in starts:
                    continue
                key = name, kind
                out = stats[key]
                out["cases"] += 1
                out.update(counts[kind])
                for tag in (
                    "lower_no_powers",
                    "lower_with_powers",
                    "lower_squarefree",
                    "clean",
                    "original",
                ):
                    out[tag + ">0"] += int(decide(vals[tag], F(0), True))
                    out[tag + ">=.1"] += int(decide(vals[tag], F(1, 10), False))
                for k, iv in vals.items():
                    prev = ranges[key].get(k, ((iv[0], p), (iv[1], p)))
                    ranges[key][k] = min(prev[0], (iv[0], p)), max(prev[1], (iv[1], p))
            if p in groups["records"] | groups["large"]:
                print(
                    "case",
                    p,
                    kind,
                    h,
                    dict(counts[kind]),
                    {k: round(float(v[0]), 9) for k, v in vals.items()},
                )
    for key, c in stats.items():
        print("summary", key, dict(c))
        print(
            "range",
            key,
            {
                k: (round(float(l), 8), p, round(float(u), 8), q)
                for k, ((l, p), (u, q)) in ranges[key].items()
            },
        )
    print(
        "All finite polynomial equalities passed; each normalized enclosure has width <1e-16."
    )


if __name__ == "__main__":
    main()

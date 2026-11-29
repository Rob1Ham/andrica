"""B1_62. Quarter-divisor split of the B1_57 exact row minus B1_59 W_42.

Run python3 -B research/scratch/b1_62_quarter_divisors.py [--failures].
Use squarefree sites with all prime divisors strictly above p^(1/6).
D^4<=p is exact, as are the 19/100 and 1/5 cuts. The score uses log(n);
'frozen' uses log(p) in the low
prime weights. N=h/log(p) always takes the actual width h.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import isqrt

from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import LARGE, RECORDS, S, lg
from b1_42_reciprocal_sample import mangoldt_sieve
from b1_55_pair_debit import G, add, flip, overlap, site
from b1_58_quintic_bounds import row_kernel
from b1_59_missing_factor import at_most, coupon, poly

M = 42
ZERO = (0, 0)
MINUS_ONE = (-G, -G)
LIMITS = {
    "low": F(-895, 1000),
    "frozen": F(-895, 1000),
    "high": F(1145, 1000),
    "score": F(1, 4),
}
for suffix, low, high in [
    ("19", F(-25461, 10000), F(2796, 1000)),
    ("20", F(-2261, 1000), F(2511, 1000)),
]:
    LIMITS.update({"low" + suffix: low, "frozen" + suffix: low, "high" + suffix: high})


def integer_root(n, power):
    low, high = 0, 1 << ((n.bit_length() + power - 1) // power)
    while high - low > 1:
        mid = (low + high) // 2
        if mid**power <= n:
            low = mid
        else:
            high = mid
    assert low**power <= n < high**power
    return low


def low_prime(q, scale):
    """Enclose 1+2t-f(t) from independent logs. f is increasing on [0,1]."""
    x = lg(q)
    L = lg(scale)
    below = G * poly(L + 1, x, M) // (L + 1) ** (M + 1)
    above = -(-G * poly(L, x + 1, M) // L ** (M + 1))
    return G + 2 * G * x // (L + 1) - above, G - (-2 * G * (x + 1) // L) - below


def missing_weight(fs):
    if len(fs) == 1:
        return G, G
    if len(fs) % 2 == 0:
        return ZERO
    logs = [lg(q) for q in fs]
    sums = [0]
    for x in logs:
        sums += [y + x for y in sums]
    lo = coupon(logs, [u**M for u in sums])
    hi = coupon(
        [x + 1 for x in logs], [(u + i.bit_count()) ** M for i, u in enumerate(sums)]
    )
    # The coupon numerator counts sequences with nonnegative weights at all inputs.
    return -2 * G * hi // sums[-1] ** (M + 1), -(
        2 * G * lo // (sums[-1] + len(fs)) ** (M + 1)
    )


def original_kernel(t, u):
    """B1_57 displayed version. B1_58's continuous taper has the same site sum."""
    if u in (0, 1):
        return u
    base = max(0, min(1, 3 * u / 2 - F(1, 4)))

    def positive(v):
        return max(0, 1 - 2 * t - 2 * (1 - t) * v)

    return base - (positive(u) - positive(1 - u)) / (8 * t)


def validate_unfolding(cuts, n, fs, actual):
    """Literal divisors at exact additive log coordinates, for BOTH prior kernels."""
    logs = [lg(q) for q in fs]
    L = sum(logs)
    ds = [(1, 1, 0)]
    for q, x in zip(fs, logs):
        ds += [(d * q, -mu, s + x) for d, mu, s in ds]
    divisor_weight = sum(mu * poly(L, L - s, M) for d, mu, s in ds)
    divisor_weight = F(divisor_weight, L ** (M + 1))
    z = F(2 * min(logs), L) if len(fs) == 2 else F(0)
    if len(fs) == 4:
        z = -1 - sum(
            max(0, 1 - F(2 * (a + b), L))
            for i, a in enumerate(logs)
            for b in logs[i + 1 :]
        )
        # This certifies that the plateau used in B1_57 really applies to this site.
        assert all(
            (n // q) ** 11 <= r**60 <= (n // q) ** 49 for q in fs for r in fs if q != r
        )
    expected_low = {
        suffix: -1
        + sum(
            1 + F(2 * x, L) - F(poly(L, x, M), L ** (M + 1))
            for q, x in zip(fs, logs)
            if q <= cut
        )
        for suffix, cut in cuts.items()
    }
    target = z - divisor_weight
    for kernel in (original_kernel, row_kernel):
        low = dict.fromkeys(cuts, F(0))
        high = dict.fromkeys(cuts, F(0))
        for d, mu, s in ds:
            mark = sum(
                F(2 * x, L) * kernel(F(x, L), F(L - s, L - x))
                for q, x in zip(fs, logs)
                if d % q == 0 and q * q < n
            )
            val = -mu * (F(poly(L, L - s, M), L ** (M + 1)) + mark)
            for suffix, cut in cuts.items():
                if d <= cut:
                    assert d == 1 or d in fs
                    low[suffix] += val
                else:
                    high[suffix] += val
        assert low == expected_low and all(low[s] + high[s] == target for s in cuts)
        if len(fs) == 1:
            assert all(low[s] == -1 and high[s] == 0 for s in cuts)
    # The actual enclosures are for genuine logs, hence need not contain a
    # value computed on the independent additive grid. Check their distance.
    for suffix in cuts:
        for name, values in [("low", low), ("high", high)]:
            a, b = actual[name + suffix]
            assert F(a, G) - F(1, 10**17) <= values[suffix] <= F(b, G) + F(1, 10**17)


def gate(p):
    H = 1 + isqrt(4 * p)
    factors = factor_interval(p, H)
    gap = next(i for i, fs in enumerate(factors) if len(fs) == 1)
    cuts = {
        "": integer_root(p, 4),
        "19": integer_root(p**19, 100),
        "20": integer_root(p, 5),
    }
    totals = {
        (kind, typ): dict.fromkeys([*LIMITS, "rough"], ZERO)
        for kind in ("full", "gap")
        for typ in ("true", "deletion", "parity")
    }
    counted = {kind: Counter() for kind in ("full", "gap")}
    seen = set()
    for i, fs in enumerate(factors, 1):
        n = p + i
        rank = len(fs)
        if fs[0] ** 6 <= p or len(set(fs)) != rank:
            continue
        cols = [q for q in fs if q <= cuts[""]]
        assert all(q * q < n for q in cols)
        if rank >= 2:
            assert (fs[0] * fs[1]) ** 4 > p
        w = missing_weight(fs)
        z = site(n, fs, False)[0]["credit_deleted"] if rank in (2, 4) else ZERO
        score = add(z, flip(w))
        data = {"score": score, "rough": (G, G)}
        row = [(q, low_prime(q, n), low_prime(q, p)) for q in cols]
        for suffix, cut in cuts.items():
            low = frozen = MINUS_ONE
            for q, irr, fr in row:
                if q <= cut:
                    low = add(low, irr)
                    frozen = add(frozen, fr)
            high = add(score, flip(low))
            if rank == 1:
                assert high == ZERO and score == low == MINUS_ONE
            data.update(
                {"low" + suffix: low, "frozen" + suffix: frozen, "high" + suffix: high}
            )
        check = rank not in seen or p <= 1327 or i <= gap or i % 503 == 0
        seen.add(rank)
        if check:
            validate_unfolding(cuts, n, fs, data)
        for kind in ("full", "gap") if i <= gap else ("full",):
            counted[kind].update(
                sites=1, sampled=int(check), prime=int(rank == 1), prime_rows=len(cols)
            )
            for typ, wt in [
                ("true", 1),
                ("deletion", int(rank != 1)),
                ("parity", 1 + (-1) ** rank),
            ]:
                for name, (a, b) in data.items():
                    totals[kind, typ][name] = add(
                        totals[kind, typ][name], (a * wt, b * wt)
                    )
    results = {}
    L = lg(p)
    for (kind, typ), vals in totals.items():
        h = H if kind == "full" else gap
        out = {}
        for name, (a, b) in vals.items():
            endpoints = [x * y for x in (a, b) for y in (L, L + 1)]
            out[name] = F(min(endpoints), h * G * S), F(max(endpoints), h * G * S)
            assert out[name][1] - out[name][0] < F(1, 10**15)
        for suffix in cuts:
            assert overlap(add(out["low" + suffix], out["high" + suffix]), out["score"])
        results[kind, typ] = h, out
    for kind in ("full", "gap"):
        for suffix in cuts:
            assert (
                results[kind, "true"][1]["high" + suffix]
                == results[kind, "deletion"][1]["high" + suffix]
            )
    return results, counted


def continuum():
    # B1_56 bounds the long quartet credit by 17/108. The Buchstab equation
    # gives 1/2<=omega(s)<=.6 on s>=2 from its [2,3] formula; on [3,4]
    # omega(s)>=[1+log(2)+(s-3)/2]/s>.54, which propagates. Put t=log q/log p.
    # The marked low prime term is at most 6*.6∫[1+(1+(5/6)^42)t]/t dt.
    assert F(lg(2), S) > F(66, 100)
    assert F(lg(5) + 1 - lg(3), S) < F(6, 10)
    marked_upper = F(18, 5) * (F(lg(3) + 1 - lg(2), S) + (1 + F(5, 6) ** M) / 12)
    g_lower = 2 * F(lg(5) - lg(3) - 1, S) - F(17, 108) - 1
    hi_lower = 6 * F(54, 100) - marked_upper + g_lower
    assert hi_lower > F(134, 100)
    print(
        "Continuum lower bound for high",
        float(hi_lower),
        "marked upper",
        float(marked_upper),
        "G lower",
        float(g_lower),
    )


def main():
    args = ArgumentParser(description=__doc__)
    args.add_argument("--failures", action="store_true")
    failures_requested = args.parse_args().failures
    continuum()
    flags, _ = mangoldt_sieve(10_000_000)
    dist = {
        flags.find(b"\x01", 10**d + 9 * i * 10**d // 32)
        for d in range(3, 7)
        for i in range(32)
    }
    dist.add(flags.rfind(b"\x01", 0, 10_000_001))
    groups = {
        "records": set(RECORDS),
        "distributed": dist,
        "large": {10_000_019, 1_300_000_003, LARGE},
    }
    groups["all"] = set.union(*groups.values())
    assert len(groups["all"]) == 141 and len(dist) == 129
    totals = defaultdict(Counter)
    sums = defaultdict(lambda: defaultdict(lambda: ZERO))
    bad = defaultdict(list)
    sites = defaultdict(Counter)
    for p in sorted(groups["all"]):
        assert all(p % q for q in range(2, isqrt(p) + 1))
        result, ct = gate(p)
        for kind, c in ct.items():
            sites[kind].update(c)
        for (kind, typ), (h, v) in result.items():
            tests = {name: at_most(v[name], limit) for name, limit in LIMITS.items()}
            tests["rough"] = at_most(flip(v["rough"]), F(-3237, 1000))
            for suffix in ("", "19", "20"):
                tests["both" + suffix] = (
                    tests["low" + suffix] and tests["high" + suffix]
                )
            tests["rough_low19"] = tests["rough"] and tests["low19"]
            tests["rough_low19_high19"] = tests["rough_low19"] and tests["high19"]
            if (
                tests["rough_low19"]
                and not tests["high19"]
                and (kind, typ) in (("full", "parity"), ("gap", "true"))
            ):
                print(
                    "conditional control",
                    p,
                    kind,
                    typ,
                    "h",
                    h,
                    {k: round(float(v[k][0]), 9) for k in ("rough", "low19", "high19")},
                )
            for name, passed in tests.items():
                if not passed:
                    bad[kind, typ, name].append(p)
            for panel, ps in groups.items():
                if p not in ps:
                    continue
                key = panel, kind, typ
                totals[key].update(windows=1)
                totals[key].update({k: int(ok) for k, ok in tests.items()})
                for name, iv in v.items():
                    sums[key][name] = add(sums[key][name], iv)
            if p in groups["records"] | groups["large"]:
                print(
                    "case",
                    p,
                    kind,
                    typ,
                    "h",
                    h,
                    {k: round(float(iv[0]), 9) for k, iv in v.items()},
                )
    for key, ct in sorted(totals.items()):
        print(
            "summary",
            key,
            dict(ct),
            "means",
            {k: round(float(iv[0] / ct["windows"]), 9) for k, iv in sums[key].items()},
        )
    print("Site counts", {k: dict(v) for k, v in sites.items()})
    if failures_requested:
        for key, ps in sorted(bad.items()):
            print("failed", key, ps)


if __name__ == "__main__":
    main()

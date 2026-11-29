"""B1_59. Exact Möbius divisor polynomial versus the missing-one-label formula.

Run python3 -B research/scratch/b1_59_missing_factor.py [--failures].
True sites are squarefree and sixth-root rough; each score uses the actual
width h/log(p). The parity model and the terminal deletion are separate.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import isqrt

from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import RECORDS, LARGE, S, lg
from b1_42_reciprocal_sample import mangoldt_sieve
from b1_55_pair_debit import G, add, flip, overlap, site

MS = (8, 24, 42)
ZERO = (0, 0)
ONE = (G, G)


def poly(L, x, m):
    """L^(m+1) f_m(x/L)."""
    return x * L**m - x * (L - x) ** m + (L - x) * x**m


def directed_divisor(n, ds, m):
    """Independent direct check at logs of the actual integer quotients."""
    L = lg(n)
    low = high = 0
    for d, sgn in ds:
        if d == 1:
            a = b = G
        elif d == n:
            a = b = 0
        else:
            x = lg(n // d)
            # f'_m=1-(1-x)^m-x^m+m[x(1-x)^(m-1)+(1-x)x^(m-1)] >= 0.
            a = G * poly(L + 1, x, m) // (L + 1) ** (m + 1)
            b = -(-G * poly(L, x + 1, m) // L ** (m + 1))
        if sgn > 0:
            low += a
            high += b
        else:
            low -= b
            high -= a
    return low, high


def occupation(logs, m):
    """Positive integer recurrence; states count the labels drawn at least once."""
    size = 1 << len(logs)
    state = [0] * size
    state[0] = 1
    for _ in range(m):
        nxt = [0] * size
        for mask, v in enumerate(state):
            if v:
                for i, l in enumerate(logs):
                    nxt[mask | 1 << i] += v * l
        state = nxt
    return state


def coupon(logs, pows):
    k = len(logs)
    full = (1 << k) - 1
    total = 0
    for i, x in enumerate(logs):
        wanted = full ^ (1 << i)
        sub = wanted
        inc = 0
        while True:
            inc += (-1 if (wanted ^ sub).bit_count() % 2 else 1) * pows[sub]
            if not sub:
                break
            sub = (sub - 1) & wanted
        assert 0 <= inc <= pows[wanted]
        total += x * inc
    return total


def evaluate_site(n, fs, check):
    rank = len(fs)
    assert 1 <= rank <= 5
    if rank == 1:
        assert all(poly(1, 1, m) - poly(1, 0, m) == 1 for m in MS)
        return {m: ONE for m in MS}
    logs = [lg(q) for q in fs]
    ds = [(1, 1)]
    x = [0]
    for q, l in zip(fs, logs):
        ds += [(d * q, -mu) for d, mu in ds]
        x += [t + l for t in x]
    last = len(x) - 1
    L = x[-1]
    assert all(t + x[last ^ mask] == L for mask, t in enumerate(x))
    if rank % 2 == 0:
        # Complementary subsets have equal Möbius signs on even rank. The
        # f(x)+f(1-x)=1 identity is polynomial in the inputs at every m.
        assert sum(mu for (d, mu) in ds[: len(ds) // 2]) == 0
    out = {}
    for m in MS:
        powlo = [t**m for t in x]
        den = powlo[-1] * L
        # Literal convolution at exact additive inputs. Signs index divisors,
        # the polynomial argument is the log of the complementary quotient.
        actual = sum(
            mu * ((L - t) * powlo[-1] - (L - t) * powlo[i] + t * powlo[last ^ i])
            for i, ((d, mu), t) in enumerate(zip(ds, x))
        )
        if rank % 2 == 0:
            assert actual == 0
            bounds = ZERO
        else:
            lo = coupon(logs, powlo)
            assert actual == -2 * lo
            # Although evaluated by inclusion-exclusion, the numerator counts
            # weighted sequences of draws and is monotone in all prime logs.
            # Use this to enclose it without interval cancellation near zero.
            powhi = [(t + mask.bit_count()) ** m for mask, t in enumerate(x)]
            hi = coupon([l + 1 for l in logs], powhi)
            assert lo <= hi
            bounds = (-2 * G * hi // den, -((2 * G * lo) // (L + rank) ** (m + 1)))
            assert bounds[0] <= bounds[1] <= 0
            assert lo <= L * (L - min(logs)) ** m
            if check:
                dp = occupation(logs, m)
                assert sum(dp) == den // L
                assert lo == sum(l * dp[last ^ (1 << i)] for i, l in enumerate(logs))
        if check:
            assert overlap(bounds, directed_divisor(n, ds, m))
        out[m] = bounds
    return out


def at_most(v, k):
    if v[1] <= k:
        return True
    assert v[0] > k
    return False


def observe(p):
    H = 1 + isqrt(4 * p)
    factors = factor_interval(p, H)
    gap = next(i for i, fs in enumerate(factors) if len(fs) == 1)
    terms = {t: {k: ZERO for k in ("P", "credit", *MS)} for t in ("full", "gap")}
    counts = {t: Counter() for t in terms}
    for i, fs in enumerate(factors, 1):
        rank = len(fs)
        if fs[0] ** 6 <= p or len(set(fs)) != rank:
            continue
        check = rank > 1 and (p <= 1327 or i <= gap or i % 503 == 0)
        v = evaluate_site(p + i, fs, check)
        raw = site(p + i, fs, False)[0]["credit_deleted"] if rank in (2, 4) else ZERO
        for name in ("full", "gap") if i <= gap else ("full",):
            counts[name].update(sites=1, independent=int(check))
            counts[name]["Omega" + str(rank)] += 1
            if rank == 1:
                terms[name]["P"] = add(terms[name]["P"], ONE)
            terms[name]["credit"] = add(terms[name]["credit"], raw)
            for m in MS:
                terms[name][m] = add(terms[name][m], v[m])
    answer = {}
    for name, h in [("full", H), ("gap", gap)]:
        s = terms[name]

        def norm(iv):
            l = lg(p)
            vals = [x * y for x in iv for y in (l, l + 1)]
            return F(min(vals), h * G * S), F(max(vals), h * G * S)

        vals = {}
        for m in MS:
            W = s[m]
            debit = add(s["P"], flip(W))
            true = add(s["credit"], flip(W))
            deleted = add(true, s["P"])
            parity = (
                2 * s["credit"][0],
                2 * s["credit"][1],
            )  # all remaining raw row contributions have even rank
            base = add(s["credit"], flip(s["P"]))
            stats = {
                k: norm(iv)
                for k, iv in dict(
                    W=W,
                    debit=debit,
                    score=true,
                    deleted=deleted,
                    parity=parity,
                    base=base,
                    credit=s["credit"],
                ).items()
            }
            assert all(b - a < F(1, 10**15) for a, b in stats.values())
            assert stats["debit"][0] >= 0
            assert overlap(stats["score"], add(stats["base"], stats["debit"]))
            vals[m] = stats
        answer[name] = h, counts[name], vals
    return answer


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
    totals = defaultdict(Counter)
    bad = defaultdict(list)
    maxdebit = {}
    margin = []
    for p in sorted(groups["all"]):
        assert all(p % q for q in range(2, isqrt(p) + 1))
        for kind, (h, counts, ws) in observe(p).items():
            for m, v in ws.items():
                tests = {
                    k: at_most(v[k], F(1, 4))
                    for k in ("score", "deleted", "parity", "base")
                }
                tests["debit_bound"] = at_most(v["debit"], 8 * F(5, 6) ** m)
                assert tests["base"] or not tests["score"]
                for panel, starts in groups.items():
                    if p not in starts:
                        continue
                    key = panel, kind, m
                    st = totals[key]
                    st.update(counts)
                    st["windows"] += 1
                    for k, ok in tests.items():
                        st[k] += int(ok)
                        if panel == "all" and not ok:
                            bad[kind, m, k].append(p)
                    st["extra_failures"] += int(tests["base"] and not tests["score"])
                    maxdebit[key] = max(
                        maxdebit.get(key, (F(-1), 0)), (v["debit"][1], p)
                    )
                if kind == "full" and m == 8 and tests["base"]:
                    margin.append((F(1, 4) - v["base"][1], p))
                if p == LARGE or p in (113, 1327, 8317):
                    print(
                        "case",
                        p,
                        kind,
                        "H",
                        h,
                        "m",
                        m,
                        {k: round(float(val[0]), 9) for k, val in v.items()},
                    )
    for key, st in totals.items():
        print(
            "summary",
            key,
            dict(st),
            "max_debit",
            round(float(maxdebit[key][0]), 10),
            maxdebit[key][1],
        )
    print(
        "B1_55 smallest passing full-window margin",
        float(min(margin)[0]),
        min(margin)[1],
    )
    assert bad["full", 8, "base"] == [113, 1327, 8317]
    for m in MS:
        print(
            "m",
            m,
            "debit threshold",
            float(8 * F(5, 6) ** m),
            "full extra failures",
            sorted(set(bad["full", m, "score"]) - set(bad["full", m, "base"])),
        )
    if args.failures:
        for key, values in sorted(bad.items()):
            print("failed", key, values)
    print("All directed normalized score enclosures narrower than 1e-15.")


if __name__ == "__main__":
    main()

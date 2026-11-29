"""B1_49. Genuine B1_47 large-product lag distribution, including all four terms.

Run python3 -B research/scratch/b1_49_lag_modes.py. All decisions use directed
integer bounds. The tested holding class has coprime jk>L and at least one
composite index. The complement ranges over every other eligible coprime pair.
"""

from bisect import bisect_right
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction as F
from math import gcd, isqrt, prod

from a1_02_sparse_pair_gate import pi_bounds
from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import RECORDS, LARGE, S, lg, power
from b1_42_reciprocal_sample import mangoldt_sieve
from b1_45_exceptional_rows import hit_rows
from b1_46_rough_excess import p_product
from b1_47_pair_regimes import Q, UNIT, mobius_groups, vector, product_cells, signed

V = 10**20
PILO, PIHI = pi_bounds()
HALF_PI = int(V * PILO / 2)
assert HALF_PI == int(V * PIHI / 2)


@lru_cache(None)
def cosine(k, T):
    """Enclose cos(pi*k/T) using a reduced Taylor argument and Machin's pi."""
    k %= 2 * T
    turns = (4 * k + T) // (2 * T)
    y = (HALF_PI * (2 * k - turns * T)) // T
    assert abs(y) < V
    c = ct = V
    s = st = y
    for n in range(1, 13):
        ct = (-ct * y * y) // (V * V * (2 * n - 1) * (2 * n))
        st = (-st * y * y) // (V * V * (2 * n) * (2 * n + 1))
        c += ct
        s += st
    value = (c, -s, -c, s)[turns % 4]
    # 12 rounded terms cost <24 units, the Taylor tail <1 and argument <2.
    return max(-V, value - 27), min(V, value + 27)


def plus(a, b):
    return a[0] + b[0], a[1] + b[1]


def times(a, b):
    v = [x * y for x in a for y in b]
    return min(v), max(v)


def mid(v, den):
    return float(F(v[0] + v[1], 2 * den))


def panel(p, prime, base):
    H = 1 + isqrt(4 * p)
    fs = factor_interval(p, H)
    J = p // power(p, 59, 100)
    modulus = prod(p_product(p, "p^.05"))
    keep = [j for j in range(2, J + 1) if gcd(j, modulus) == 1]
    allowed = set(keep)
    B = [Q // j if j in allowed else 0 for j in range(J + 1)]
    groups = mobius_groups(J, keep)
    bproj = [sum(B[j] for j in v) for s, v in groups]
    pin = [j for j in keep if prime[j]]
    rows = hit_rows(p, fs, J, prime, base)
    events = []
    for row in rows:
        ps = []
        ss = [0]
        for i, q in row:
            ps.append(i)
            ss.append(ss[-1] + lg(q))
        events.append((ps, ss))

    def labels(a, b):
        return {
            i: [
                ((p + i) // q, q, lg(q) * (Q // S))
                for q in set(fs[i - 1])
                if (p + i) // q in allowed
            ]
            for i in range(a + 1, b + 1)
        }

    eighth = [(k * H // 8, (k + 1) * H // 8) for k in range(8)]
    first = next(
        (l, r) for l, r in zip(eighth, eighth[1:]) if l[1] > l[0] and r[1] > r[0]
    )
    if (first[0][1] - first[0][0]) * (first[1][1] - first[1][0]) <= 250_000:
        crops = [("eighth", *first)]
    else:
        m = H // 2
        crops = [("central32", (m - 32, m), (m, m + 32))]
    g = next(i for i, f in enumerate(fs) if len(f) == 1)
    if g >= 2:
        crops.append(("gap", (0, g // 2), (g - g // 2, g)))
    out = []
    for kind, left, right in crops:
        a, b = left
        c, d = right
        L = b - a
        area = L * (d - c)
        ll = labels(a, b)
        rr = labels(c, d)
        obs = {**ll, **rr}
        vec = [vector(q, events, keep, B, groups) for q in (left, right)]
        cells, recterr = product_cells(
            *vec, B, bproj, groups, keep, pin, prime, L, J <= 30
        )
        bb = [sum(cells[t][3] for t in range(3)), cells[3][3]]
        berr = 2 * len(keep) * sum(B) + len(keep) ** 2

        def holding(j, k):
            return int(j * k > L and not (prime[j] and prime[k]))

        rowref = {}
        for ev in obs.values():
            for j, q, x in ev:
                if j not in rowref:
                    ref = [[0, 0], [0, 0]]
                    for k in keep:
                        if gcd(j, k) == 1:
                            t = holding(j, k)
                            ref[t][0] += B[k]
                            ref[t][1] += 1
                    rowref[j] = ref
        # For each site and class, independently accumulate observed-reference.
        mixed = {}
        for i, ev in obs.items():
            m = [[0, 0], [0, 0]]
            for j, q, x in ev:
                for t, (v, n) in enumerate(rowref[j]):
                    m[t][0] += x * v
                    m[t][1] += (x + Q // S) * (v + n)
            mixed[i] = m

        def mixed_prefix(left0, right0):
            ps = [[[0, 0], [0, 0]]]
            for i in range(left0 + 1, right0 + 1):
                ps.append([plus(ps[-1][t], mixed[i][t]) for t in (0, 1)])

            def by_interval(a, b, t):
                return tuple(ps[b - left0][t][v] - ps[a - left0][t][v] for v in (0, 1))

            return by_interval

        mleft = mixed_prefix(a, b)
        mright = mixed_prefix(c, d)
        fixed = c - a
        raw = defaultdict(lambda: [[0, 0], [0, 0]])
        ncounts = Counter()
        # Every actual pair must pass its own deterministic congruence. Holding
        # h fixed while lifting the lag restriction is a different experiment.
        for n, labs in ll.items():
            if not labs:
                continue
            for m, rabs in rr.items():
                h = m - n
                for j, q, x in labs:
                    for k, r, y in rabs:
                        if gcd(j, k) != 1:
                            continue
                        t = holding(j, k)
                        ncounts[t, "genuine"] += 1
                        inv = pow(j, -1, k)
                        assert q % k == (-h * inv) % k and k * r - j * q == h
                        ncounts[t, "own modulus"] += 1
                        ncounts[t, "fixed modulus"] += q % k == (-fixed * inv) % k
                        ncounts[t, "fixed lag"] += h == fixed
                        raw[h][t][0] += x * y
                        raw[h][t][1] += (x + Q // S) * (y + Q // S)
        # Direct row convolution supplies an independent raw all-lag identity.
        for t in (0, 1):
            cell = cells[3][0] if t else sum(x[0] for x in cells[:3])
            lo = sum(x[t][0] for x in raw.values())
            hi = sum(x[t][1] for x in raw.values())
            eL, eR = vec[0][1], vec[1][1]
            eraw = eL * (sum(vec[1][0]) + eR) + sum(vec[0][0]) * eR
            assert lo <= area * (cell + eraw) and area * cell <= hi
            assert (
                ncounts[t, "fixed lag"]
                <= ncounts[t, "fixed modulus"]
                <= ncounts[t, "own modulus"]
            )
        hmin, hmax = c - b + 1, d - a - 1  # physical minimum/maximum lag; (c,d], (a,b]
        T = 1
        while T < hmax - hmin + 1:
            T *= 2
        center2 = c + d - a - b
        modes = {}
        for measure in ("uniform", "odd"):
            if measure == "odd" and (p <= 2**20 or any(j % 2 == 0 for j in keep)):
                continue
            if measure == "odd":
                assert all((p + i) % 2 == 1 for i, e in obs.items() if e)
            vals = defaultdict(lambda: (0, 0))
            for h in range(hmin, hmax + 1):
                lo, hi = max(a, c - h), min(b, d - h)
                assert hi > lo
                count = hi - lo
                if measure == "odd":
                    valid = h % 2 == 0
                    leftscale = rightscale = 2 * int(valid)
                    both = 4 * ((p + hi + 1) // 2 - (p + lo + 1) // 2) * int(valid)
                else:
                    leftscale = rightscale = 1
                    both = count
                for t in (0, 1):
                    e = raw[h][t]
                    ll0, lu = mleft(lo, hi, t)
                    rl, ru = mright(lo + h, hi + h, t)
                    C = (
                        e[0] - rightscale * lu - leftscale * ru + both * bb[t],
                        e[1]
                        - rightscale * ll0
                        - leftscale * rl
                        + both * (bb[t] + berr),
                    )
                    if measure == "odd" and h % 2:
                        assert C == (0, 0)
                    vals[t, "zero"] = plus(vals[t, "zero"], C)
                    vals[t, "cos"] = plus(
                        vals[t, "cos"], times(C, cosine(2 * h - center2, T))
                    )
                    split = (
                        "below"
                        if 2 * h < center2
                        else "above"
                        if 2 * h > center2
                        else "center"
                    )
                    vals[t, split] = plus(vals[t, split], C)
            for t in (0, 1):
                bins = plus(plus(vals[t, "below"], vals[t, "above"]), vals[t, "center"])
                assert bins == vals[t, "zero"]
                v = vals[t, "zero"]
                if measure == "uniform" or ((b - a) % 2 == (d - c) % 2 == 0):
                    total = signed(cells[3]) if t else sum(signed(x) for x in cells[:3])
                    assert v[0] <= area * (total + recterr) and v[1] >= area * (
                        total - recterr
                    )
                for name in ("zero", "cos", "below", "center", "above"):
                    den = area * UNIT * (V if name == "cos" else 1)
                    iv = vals[t, name]
                    assert F(iv[1] - iv[0], den) < F(1, 10**12)
                    modes[measure, t, name] = (F(iv[0], den), F(iv[1], den))
        terminals = sum(len(fs[i - 1]) == 1 for i in obs)
        out.append((kind, left, right, T, ncounts, modes, terminals))
    return out


def main():
    # Nonnegative abstract masses on two adjacent physical cells. Their four
    # attainable lags exhaust a period-four cycle. Every nonzero DFT mode
    # vanishes although zero-mode mass is 4. No prime-factor identity is claimed.
    geometry = Counter(m - n for n in (1, 2) for m in (3, 4, 5))
    lagmass = Counter()
    for n in (1, 2):
        for m in (3, 4, 5):
            lagmass[m - n] += F(1, geometry[m - n])
    assert sum(lagmass.values()) == 4
    roots = ((1, 0), (0, 1), (-1, 0), (0, -1))
    for f in (1, 2, 3):
        assert all(
            sum(x * roots[(f * h) % 4][side] for h, x in lagmass.items()) == 0
            for side in (0, 1)
        )
    starts = (*RECORDS, 10_000_019, 1_300_000_003, LARGE)
    prime, _ = mangoldt_sieve(10_000_000)
    base = [q for q in range(2, isqrt(LARGE + 1 + isqrt(4 * LARGE)) + 1) if prime[q]]
    total = defaultdict(Counter)
    for p in starts:
        assert all(p % q for q in base if q * q <= p)
        for kind, left, right, T, counts, modes, terminals in panel(p, prime, base):
            for tag in ("genuine", "own modulus", "fixed modulus", "fixed lag"):
                total[kind][tag] += counts[1, tag]
            for measure in ("uniform", "odd"):
                if (measure, 1, "zero") not in modes:
                    continue
                t = total[measure, kind]
                t["cases"] += 1
                t["nonconstant sampled cosine"] += int(T > 1)
                for label, which in [("complement", 0), ("holding", 1)]:
                    z = modes[measure, which, "zero"]
                    f = modes[measure, which, "cos"]
                    lowabs = min(abs(z[0]), abs(z[1])) if z[1] < 0 or z[0] > 0 else 0
                    maxf = max(map(abs, f))
                    t[label + " |cos|<|zero|"] += int(maxf < lowabs)
                    t[label + " positive zero, nonpositive cos"] += int(
                        z[0] > 0 and f[1] <= 0
                    )
                    t[label + " zero>.8 and |cos|<=.8"] += int(
                        z[0] > F(4, 5) and maxf <= F(4, 5)
                    )
                if p in (1327, LARGE):
                    print(
                        p,
                        kind,
                        left,
                        right,
                        measure,
                        "period",
                        T,
                        "terminal primes",
                        terminals,
                        {
                            ("hold" if k else "comp"): {
                                n: round(float(modes[measure, k, n][0]), 8)
                                for n in ("zero", "cos", "below", "center", "above")
                            }
                            for k in (0, 1)
                        },
                        "holding raw",
                        {
                            n: counts[1, n]
                            for n in (
                                "genuine",
                                "own modulus",
                                "fixed modulus",
                                "fixed lag",
                            )
                        },
                    )
    for key, v in total.items():
        print("summary", key, dict(v))
    print(
        "Each interval width <1e-12. The cosine is centered at the geometric midpoint of lag support."
    )


if __name__ == "__main__":
    main()

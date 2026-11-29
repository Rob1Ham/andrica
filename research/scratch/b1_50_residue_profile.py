"""B1_50. Four-term signed cofactor products by actual residue of the lag.

Run python3 -B research/scratch/b1_50_residue_profile.py. Every physical crop
has equal-length disjoint halves; their middle site is discarded if necessary.
The reference is 2/j on all odd sites, including nonunits modulo Q.
Test |(Q/2) C(t)/L² - 1 - (1+S_J)²(G_Q(t)-1)| <= 1/4, with S_J the
reciprocal sum of eligible proper indices and G_Q(t)=Qr_Q(t)/(2 phi(Q)²).
The full windows are controls. All of the genuinely prime-free gap interiors
are shorter than the full Andrica window at the same height.
"""

from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import gcd, isqrt

from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import RECORDS, LARGE, S, lg, power
from b1_42_reciprocal_sample import mangoldt_sieve
from b1_45_exceptional_rows import hit_rows
from b1_47_pair_regimes import mobius_groups

V = 10**28
assert V % S == 0
MODULI = ((6, 3), (30, 5))
STARTS = (*RECORDS, 10_000_019, 1_300_000_003, LARGE)
TOL = F(1, 4)


def score(terms):
    return terms[0] - terms[1] - terms[2] + terms[3]


def sign(iv):
    a, b = iv
    if a > 0:
        return 1
    if b < 0:
        return -1
    assert a == b == 0, iv
    return 0


def add(v, a, b, c, d, sgn):
    v[0] += sgn * a * c
    v[1] += sgn * a * d
    v[2] += sgn * b * c
    v[3] += sgn * b * d


def evaluate(p, J, rows, left, right, M, w):
    a, b = left
    c, d = right
    L = b - a
    assert L == d - c > 0 and b <= c
    odd = list(range(1, M, 2))
    phi = sum(gcd(i, M) == 1 for i in range(M))
    rough = max(w, power(p, 1, 20))
    divisors = [u for u in (2, 3, 5) if u <= rough]
    assert rough <= 5 and rough >= w
    keep = [j for j in range(2, J + 1) if all(j % q for q in divisors)]
    groups = mobius_groups(J, keep)
    baseline = [0] * (J + 1)
    for j in keep:
        baseline[j] = V // j
    totalB = sum(baseline)
    harm = (F(totalB, V), F(totalB + len(keep), V))

    def prepare(a, b):
        multiplicity = [(p + b - r) // M - (p + a - r) // M for r in range(M)]
        vals = [[0] * (J + 1) for r in range(M)]
        nsum = nhit = 0
        for j in keep:
            for i, q in rows[j]:
                if a < i <= b and q > w:
                    r = (p + i) % M
                    assert gcd(r, M) == 1
                    assert (p + i) == j * q
                    val = lg(q) * (V // S)
                    vals[r][j] += val
                    nhit += 1
                    nsum += val
        obsref = 2 * sum(multiplicity[r] for r in odd) * totalB
        error = nhit * (V // S) + 2 * sum(multiplicity[r] for r in odd) * len(keep)
        return multiplicity, vals, nsum + obsref, error

    nl, x, norm1, e1 = prepare(a, b)
    nr, y, norm2, e2 = prepare(c, d)
    err = e1 * (norm2 + e2) + norm1 * e2
    terms = [[0] * 4 for _ in range(M)]
    pooled = [0] * 4
    for mu, cols in groups:
        base = sum(baseline[j] for j in cols)
        xa = [sum(x[r][j] for j in cols) for r in odd]
        ya = [sum(y[r][j] for j in cols) for r in odd]
        xb = [2 * nl[r] * base for r in odd]
        yb = [2 * nr[r] * base for r in odd]
        add(pooled, sum(xa), sum(xb), sum(ya), sum(yb), mu)
        for i, r in enumerate(odd):
            for k, s in enumerate(odd):
                add(terms[(s - r) % M], xa[i], xb[i], ya[k], yb[k], mu)
    assert [sum(v[t] for v in terms) for t in range(4)] == pooled
    assert all(min(row) >= 0 for row in terms)
    brute = J <= 30
    if brute:
        truth = [[0] * 4 for _ in range(M)]
        for j in keep:
            for k in keep:
                if gcd(j, k) == 1:
                    for r in odd:
                        for s in odd:
                            add(
                                truth[(s - r) % M],
                                x[r][j],
                                2 * nl[r] * baseline[j],
                                y[s][k],
                                2 * nr[s] * baseline[k],
                                1,
                            )
        assert truth == terms

        # An independent physical expansion observes actual factors by direct
        # division and trial primality, and charges each odd site its reference.
        def physical(a, b):
            out = []
            for n in range(p + a + 1, p + b + 1):
                if not n % 2:
                    continue
                obs = {}
                for j in keep:
                    q, rem = divmod(n, j)
                    if (
                        rem == 0
                        and q > w
                        and all(q % s for s in range(2, isqrt(q) + 1))
                    ):
                        obs[j] = lg(q) * (V // S)
                out.append((n, obs))
            return out

        site_terms = [[0] * 4 for _ in range(M)]
        rights = physical(c, d)
        for n, xx in physical(a, b):
            for m, yy in rights:
                v = site_terms[(m - n) % M]
                for j in keep:
                    for k in keep:
                        if gcd(j, k) == 1:
                            add(
                                v,
                                xx.get(j, 0),
                                2 * baseline[j],
                                yy.get(k, 0),
                                2 * baseline[k],
                                1,
                            )
        assert site_terms == terms
    denom = L**2 * V**2
    ret = []
    for t in range(0, M, 2):
        rq = sum(gcd(u, M) == 1 and gcd(u + t, M) == 1 for u in range(M))
        g = F(M * rq, 2 * phi**2)
        low, hi = sorted(((1 + harm[0]) ** 2 * (g - 1), (1 + harm[1]) ** 2 * (g - 1)))
        prediction = (1 + low, 1 + hi)
        nominal = score(terms[t]) * M // 2
        actual = (
            F(nominal - err * (M // 2), denom),
            F(nominal + err * (M // 2), denom),
        )
        difference = actual[0] - prediction[1], actual[1] - prediction[0]
        assert difference[1] - difference[0] < F(1, 10**12)
        good = difference[0] >= -TOL and difference[1] <= TOL
        if not good:
            assert difference[0] > TOL or difference[1] < -TOL
        # If all four nominal terms vanish exactly, the nominal grid alone
        # cannot certify zero; inspect the corresponding support. If the
        # nonnegative observed/reference masses ever occur, keep the interval.
        if not any(terms[t]):
            assert (
                not keep
                or all(nl[r] * nr[(r + t) % M] == 0 for r in odd)
                or not any(gcd(j, k) == 1 for j in keep for k in keep)
            )
            actual = (F(0), F(0))
        st = sign(actual)
        sp = sign(prediction)
        parts = tuple(F(x * (M // 2), denom) for x in terms[t])
        ret.append((t, harm, g, prediction, actual, good, st, sp, brute, parts))
    assert sum(v[2] for v in ret) == M // 2
    return ret


def main():
    flags, _ = mangoldt_sieve(10_000_000)
    base = [q for q in range(2, isqrt(LARGE + 1 + isqrt(4 * LARGE)) + 1) if flags[q]]
    stats = defaultdict(Counter)
    for p in STARTS:
        assert all(p % q for q in base if q * q <= p)
        H = 1 + isqrt(4 * p)
        fs = factor_interval(p, H)
        terminal = [i for i, f in enumerate(fs, 1) if len(f) == 1]
        J = p // power(p, 59, 100)
        rows = hit_rows(p, fs, J, flags, base)
        for kind, h in [("full", H), ("gap", terminal[0] - 1)]:
            L = h // 2
            if not L:
                continue
            left, right = (0, L), (h - L, h)
            nt = sum(
                bisect_right(terminal, b) - bisect_right(terminal, a)
                for a, b in (left, right)
            )
            for Q, w in MODULI:
                out = evaluate(p, J, rows, left, right, Q, w)
                for t, Sj, G, pred, actual, good, st, sp, brute, terms in out:
                    for group in ("all", "records" if p in RECORDS else "large"):
                        for sub in [
                            "all_t",
                            *(["zero"] if t == 0 else []),
                            *(["coprime_odd"] if gcd(t, Q // 2) == 1 else []),
                        ]:
                            counts = stats[group, kind, Q, sub]
                            counts.update(
                                tests=1,
                                pass_abs=int(good),
                                pass_sign=int(st == sp),
                                empty=int(not nt),
                                empty_pass=int(not nt and good),
                                exact_zero=int(st == 0),
                                brute=int(brute),
                            )
                    if p == LARGE:
                        print(
                            "holdout",
                            kind,
                            "L",
                            L,
                            "terminal",
                            nt,
                            "Q",
                            Q,
                            "t",
                            t,
                            "S",
                            round(float(Sj[0]), 8),
                            "G",
                            G,
                            "pred",
                            round(float(pred[0]), 8),
                            "actual",
                            round(float(actual[0]), 8),
                            "terms",
                            *[round(float(v), 8) for v in terms],
                        )
    for key, counts in stats.items():
        print("summary", key, dict(counts))
    print(
        "All classifications certified. Prediction-minus-observed interval widths <1e-12."
    )


if __name__ == "__main__":
    main()

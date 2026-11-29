"""Vaughan's identity on genuine B1_80 prime-partner rows. Standard library."""

from array import array
from functools import lru_cache
from math import isqrt

from b1_23_richert_gate import primes_to, root_floor
from b1_31_visible_cofactor_rows import RECORDS, S, lg, segment


NAMED = (287347, 637883, 638159, 359761)
HOLD = (1000000007, 9000000001)
KEYS = (
    "prime",
    "integer",
    "lambda",
    "Ilog",
    "Ismall",
    "Isingle",
    "II",
    "variation",
    "powers",
)


def plus(a, b):
    return a[0] + b[0], a[1] + b[1]


def minus(a, b):
    return a[0] - b[1], a[1] - b[0]


def times(a, b):
    terms = [x * y for x in a for y in b]
    return min(terms) // S, -(-max(terms) // S)


def divide(a, b):
    assert b[0] > 0
    return min(x * S // y for x in a for y in b), max(
        -(-x * S // y) for x in a for y in b
    )


def whole(n):
    return n * S, n * S


def logbox(n):
    return (0, 0) if n == 1 else (lg(n), lg(n) + 1)


def overlap(a, b):
    return max(a[0], b[0]) <= min(a[1], b[1])


def mobius(n):
    k, sign = n, 1
    for d in range(2, isqrt(n) + 1):
        if k % d == 0:
            k //= d
            if k % d == 0:
                return 0
            sign = -sign
    return sign if k == 1 else -sign


def spf_table(limit):
    least = array("I", [0]) * (limit + 1)
    for q in range(2, isqrt(limit) + 1):
        if not least[q]:
            for n in range(q * q, limit + 1, q):
                if not least[n]:
                    least[n] = q
    return least


def components(limit, U):
    spf = spf_table(limit)
    mu = [(d, mobius(d)) for d in range(1, U + 1) if mobius(d)]

    def low(a):
        return sum(v for d, v in mu if a % d == 0)

    @lru_cache(None)
    def at(n):
        k = n
        factors = []
        while k > 1:
            q = spf[k] or k
            e = 0
            while k % q == 0:
                k //= q
                e += 1
            factors.append((q, e))
        isprime = len(factors) == 1 and factors[0][1] == 1
        values = [0] * 7
        error = [0] * 7
        pos = neg = 0
        for q, e in factors:
            logcoeff = 0
            for d, md in mu:
                if n % d == 0:
                    x, t = d, 0
                    while x % q == 0:
                        x //= q
                        t += 1
                    logcoeff += md * (e - t)
            power = 1
            small = bi = var = 0
            for _ in range(e):
                power *= q
                a = n // power
                if power <= U:
                    small -= low(a)
                else:
                    coeff = int(a == 1) - low(a)
                    assert coeff == 0 or a > U
                    bi += coeff
                    var += abs(coeff)
                    pos += coeff > 0
                    neg += coeff < 0
            lam = int(len(factors) == 1)
            lone = lam * int(n <= U)
            assert logcoeff + small + lone + bi == lam
            if U == 1:
                assert bi == lam - e
            co = (lam, logcoeff, small, lone, bi, var, lam * int(not isprime))
            lq = lg(q)
            for i, c in enumerate(co):
                values[i] += c * lq
                error[i] += abs(c)
        assert max(error, default=0) <= 200
        return (
            int(isprime),
            1,
            *values,
            pos,
            neg,
            int(len(factors) == 1 and not isprime),
        )

    return at


Z = (0, 0)


def audit(p, direct):
    H = 1 + isqrt(4 * p)
    U = root_floor(p, 8, 125)
    lo, hi = root_floor(p, 2, 5), root_floor(p, 47, 100)
    qs = [q for q in primes_to(hi) if q > lo]
    A = components((p + 8 * H) // max(1, qs[0] if qs else p), U)
    short, long = [{k: Z for k in KEYS} for _ in range(2)]
    counts = [[0] * 5 for _ in range(2)]
    lp = logbox(p)
    for q in qs:
        logq = logbox(q)
        w = plus(whole(1), divide(times(whole(2), logq), lp))
        W = divide(w, minus(lp, logq))
        first = max(q, p // q) + 1
        ends = [(p + H) // q, (p + 8 * H) // q]
        sums = [0] * 12
        for passno, end in enumerate(ends):
            for k in range(first, end + 1):
                rr = A(k)
                for j, t in enumerate(rr):
                    sums[j] += t
            first = end + 1
            total = (short, long)[passno]
            for j, key in enumerate(KEYS):
                if j <= 1:
                    val = whole(sums[j])
                else:
                    offset = 200 * sums[1]
                    val = (sums[j] - offset, sums[j] + offset)
                weighted = times(w if j == 0 else W, val)
                total[key] = plus(total[key], weighted)
            for jj, k in enumerate((0, 1, 9, 10, 11)):
                counts[passno][jj] += sums[k]
    if direct:
        check = [[0, 0, 0] for _ in range(2)]
        labels = set(qs)
        for j, fs in enumerate(segment(p, 8 * H), 1):
            for q in set(fs) & labels:
                c = (p + j) // q
                if c <= q:
                    continue
                rest = list(fs)
                rest.remove(q)
                marks = (len(rest) == 1, 1, len(rest) > 1 and len(set(rest)) == 1)
                for i, e in enumerate((H, 8 * H)):
                    if j <= e:
                        for k, v in enumerate(marks):
                            check[i][k] += v
        assert check == [[c[0], c[1], c[4]] for c in counts]

    def derive(t):
        ti = plus(plus(t["Ilog"], t["Ismall"]), t["Isingle"])
        t.update(
            typeI=ti,
            Iex=minus(ti, t["integer"]),
            L=minus(t["lambda"], t["integer"]),
            F=minus(t["prime"], t["integer"]),
            drift=minus(minus(t["lambda"], t["powers"]), t["prime"]),
        )
        assert overlap(plus(t["typeI"], t["II"]), t["lambda"])
        assert overlap(plus(t["Iex"], t["II"]), t["L"])
        assert overlap(plus(plus(t["F"], t["powers"]), t["drift"]), t["L"])

    for t, width in ((short, H), (long, 8 * H)):
        norm = divide(lp, whole(width))
        for key in t:
            t[key] = times(t[key], norm)
        derive(t)
    delta = {k: minus(short[k], long[k]) for k in short}
    derive(delta)
    assert all(
        v[1] - v[0] < S // 10**10 for t in (short, long, delta) for v in t.values()
    )
    assert all(t["drift"][1] >= 0 and t["powers"][1] >= 0 for t in (short, long))
    return H, U, len(qs), counts, short, long, delta


def val(z):
    return (z[0] + z[1]) / (2 * S)


def sign(z):
    if z[0] > 0:
        return 1
    if z[1] < 0:
        return -1
    raise AssertionError(f"ambiguous sign at {z}")


def absolute(z):
    return z if sign(z) > 0 else (-z[1], -z[0])


if __name__ == "__main__":
    opposed = []
    larger_I = []
    for p in (*RECORDS, *NAMED, *HOLD):
        assert segment(p - 1, 1) == [[p]]
        h, U, Q, counts, short, long, delta = audit(p, p not in HOLD)
        print(
            p,
            h,
            U,
            Q,
            counts,
            "short",
            *[
                f"{val(short[k]):.6f}"
                for k in ("F", "L", "Iex", "II", "variation", "powers", "drift")
            ],
            "8H",
            *[f"{val(long[k]):.6f}" for k in ("F", "L", "II")],
            "delta",
            *[
                f"{val(delta[k]):.6f}"
                for k in ("F", "L", "Iex", "II", "lambda", "integer")
            ],
            flush=True,
        )
        if Q:
            if sign(delta["L"]) != sign(delta["II"]):
                opposed.append(p)
            if sign(minus(absolute(delta["Iex"]), absolute(delta["II"]))) > 0:
                larger_I.append(p)
    print(
        "opposed centered Lambda and Type II",
        opposed,
        "larger centered Type I excess",
        larger_I,
    )

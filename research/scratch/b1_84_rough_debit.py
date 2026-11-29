"""Exact support and outward score checks for the full-label, short Type II term."""

from collections import Counter
from functools import lru_cache
from math import isqrt, prod

from b1_23_richert_gate import primes_to
from b1_31_visible_cofactor_rows import RECORDS, lg, segment
from b1_55_pair_debit import G, add, flip, overlap
from b1_62_quarter_divisors import integer_root
from b1_63_marked_composites import classify, positive_semi
from b1_84_vaughan_partners import NAMED, mobius


ZERO = (0, 0)


def first_three():
    n = integer_root(3**1000, 49)
    ps = primes_to(isqrt(n + 1000) + 1)
    for p in range(n + 1, n + 1000):
        if all(p % q for q in ps if q * q <= p):
            assert (p - 1) ** 49 >= 3**1000 or p == n + 1
            return p
    raise AssertionError("prime not found")


def directed_product_ratio(w, numer, denom):
    # w carries scale G; the log numerator and denominator share the log grid.
    assert w[0] > 0 and denom[0] > 0
    return (
        min(x * y // z for x in w for y in numer for z in denom),
        max(-(-x * y // z) for x in w for y in numer for z in denom),
    )


def test(p):
    H = 1 + isqrt(4 * p)
    fslist = segment(p, H)
    assert segment(p - 1, 1) == [[p]]
    z = integer_root(p, 6)
    mark = integer_root(p**19, 100)
    U = integer_root(p**49, 1000)
    bound = isqrt(p)
    mu = [(d, mobius(d)) for d in range(1, U + 1)]
    small = primes_to(U)

    @lru_cache(None)
    def beta(a):
        value = int(a == 1) - sum(v for d, v in mu if a % d == 0)
        assert a > U or value == 0
        radical = prod(ell for ell in small if a % ell == 0)
        if radical <= U:
            assert value == (-1 if a > 1 and radical == 1 else 0)
        return value

    lp = lg(p)

    @lru_cache(None)
    def weight(q):
        x = lg(q)
        return (
            positive_semi(q, p)
            if q <= mark
            else (G + 2 * G * x // (lp + 1), G - (-2 * G * (x + 1) // lp))
        )

    stats = Counter()
    max_width = 0
    worst = None
    witness = None
    for j, fs in enumerate(fslist, 1):
        n = p + j
        high = fs[0] > z and len(fs) >= 3 and len(fs) == len(set(fs))
        counts = Counter(fs)
        labels = [q for q in counts if z < q <= bound]
        marked = tuple(q for q in fs if q <= mark)
        v2 = ZERO
        if high:
            assert len(labels) >= len(fs) - 1
            stats["higher"] += 1
            stats[f"rank{len(fs)}"] += 1
            stats[f"mark{min(len(marked), 2)}"] += 1
            stats["higher_labels"] += len(labels)
        positive_site = False
        for q in labels:
            k = n // q
            stats["labels"] += 1
            has_large_rad = prod(s for s in small if k % s == 0) > U
            stats["large_rad"] += has_large_rad
            numer = denom = 1
            psign = nsign = 0
            coefficients = []
            for ell, e in counts.items():
                e -= int(ell == q)
                if not e:
                    continue
                power = 1
                subtotal = 0
                for _ in range(e):
                    power *= ell
                    if power > U:
                        a = k // power
                        v = beta(a)
                        subtotal += v
                        if v > 0:
                            psign += 1
                            assert (
                                has_large_rad
                                and prod(s for s in small if a % s == 0) > U
                            )
                        nsign += v < 0
                coefficients.append((ell, subtotal))
                if subtotal > 0:
                    numer *= ell**subtotal
                elif subtotal < 0:
                    denom *= ell ** (-subtotal)
            pos = numer > denom
            pure = not any(
                ell <= U and ell ** (e - int(ell == q)) > U for ell, e in counts.items()
            )
            if pure:
                trunc = sum(v for d, v in mu if k % d == 0)
                for ell, subtotal in coefficients:
                    expected = (
                        (
                            int(len(coefficients) == 1)
                            - trunc * (counts[ell] - int(ell == q))
                        )
                        if ell > U
                        else 0
                    )
                    assert subtotal == expected
                stats["pure"] += 1
            else:
                stats["small_power"] += 1
            assert not pos or (has_large_rad and psign)
            if U <= 2:
                assert not pos and not psign
            if U == 3 and k > 36:
                assert pos == (k % 6 == 0) and pos == bool(psign)
                if pos:
                    assert nsign == 0
            stats["subpositive"] += psign
            stats["posrows"] += pos
            positive_site |= pos
            if pos and witness is None:
                witness = (
                    n,
                    q,
                    k,
                    tuple(fs),
                    tuple((ell, c) for ell, c in coefficients if c),
                    numer,
                    denom,
                )
            if not high:
                continue
            assert not pos and psign == 0 and all(c == -1 for ell, c in coefficients)
            assert nsign == len(fs) - 1 and numer == 1 and denom == k
            lq = lg(q)
            div = (lp - lq - 1, lp - lq + 1)
            sumlog = sum(lg(ell) for ell, c in coefficients)
            # Closed forms from the actual prime-log coefficients and from log(k).
            measured = flip(
                directed_product_ratio(
                    weight(q), (sumlog, sumlog + len(coefficients)), div
                )
            )
            formula = flip(directed_product_ratio(weight(q), (lg(k), lg(k) + 1), div))
            assert overlap(measured, formula)
            v2 = add(v2, measured)
        stats["possites"] += positive_site
        if high:
            raw = classify(n, fs, marked)
            score = ZERO if len(fs) == 3 and len(marked) == 1 else raw
            joint = add(score, v2)
            max_width = max(max_width, joint[1] - joint[0])
            for hundredths in (33, 154):
                cutoff = -(hundredths * G // 100)
                assert joint[1] < cutoff or joint[0] >= cutoff, (
                    "interval straddles strict bound"
                )
                stats[f"fail{hundredths}"] += joint[0] >= cutoff
            row = (joint[1], n, joint[0], tuple(fs), score, v2)
            if worst is None or row[0] > worst[0]:
                worst = row
    assert max_width * 10**12 < G
    return H, U, stats, worst, witness, max_width


if __name__ == "__main__":
    hold = first_three()
    assert hold == 5459696059
    keys = (
        "higher",
        "rank3",
        "rank4",
        "rank5",
        "higher_labels",
        "labels",
        "large_rad",
        "posrows",
        "subpositive",
        "possites",
        "fail33",
        "fail154",
    )
    print("columns", keys)
    total = Counter()
    best = None
    width = 0
    for p in (*RECORDS, *NAMED, hold):
        h, U, c, w, v, err = test(p)
        print(
            p,
            h,
            U,
            [c[k] for k in keys],
            "max",
            None if w is None else (w[1], w[0] / G, w[3]),
            "positive",
            v,
            flush=True,
        )
        total.update(c)
        width = max(width, err)
        if w is not None and (best is None or w[0] > best[0]):
            best = (*w, p)
    print(
        "total",
        [total[k] for k in keys],
        "marks 0/1/2+",
        [total[f"mark{i}"] for i in range(3)],
        "regular/log identity, exceptional small power",
        total["pure"],
        total["small_power"],
    )
    print("worst [hi,n,lo,factors,R,V2,p]", best, "width/G", width / G)
    assert best is not None and total["fail33"] == total["fail154"] == 0
    assert total["pure"] + total["small_power"] == total["labels"]
    assert total["posrows"] > 0 and total["rank5"] > 0

"""Larger deterministic windows, with direct Buchstab terms separated by least prime."""
from math import comb, isqrt, log

import numpy as np

from b1_06_harman_cofactor import BOXES, audit_directly, primes_through, small_divisors


def divisor_cutoff(p):
    target = p**37
    a, b = 1, isqrt(p)+1
    while b-a > 1:
        mid = (a+b)//2
        if mid**75 <= target:
            a = mid
        else:
            b = mid
    return a


def first_crossings(smalls, ceiling, e=1, sign=1):
    # Select primes in descending order and stop this branch at the first crossing.
    for i in range(len(smalls)-1, -1, -1):
        f = e*smalls[i]
        if f > ceiling:
            yield f, -sign, small_divisors(smalls[:i])
        else:
            yield from first_crossings(smalls[:i], ceiling, f, -sign)


def cofactor_least(left, right, primes):
    """Least prime factor on (left,right], with zero reserved for primes."""
    assert left >= 1
    least = np.zeros(right-left, dtype=np.int32)
    upto = isqrt(right)
    for t in primes:
        if t > upto:
            break
        first = max(t*t, (left//t+1)*t)
        if first <= right:
            block = least[first-left-1::t]
            np.putmask(block, block == 0, t)
    return least


def in_box(x, lo, hi, p):
    return p**lo.numerator < x**lo.denominator and x**hi.denominator < p**hi.numerator


def get_box(p, H, L, box, primes, flags, audit_crossings=False):
    u0, u1, v0, v1 = box
    # K counts cofactors hit by at least three distinct primes below q.
    # All keys count labelled factorizations. Only P is a count of prime cofactors.
    # B counts one-prime first crossings after the smaller divisors have been summed.
    rows = [dict.fromkeys("TPUVFSMJKWB", 0) for _ in (H, L)]
    histograms = [{}, {}]
    pairs = 0
    qs = []
    cutoff = divisor_cutoff(p)
    for qi, q in enumerate(primes):
        if q**u1.denominator >= p**u1.numerator:
            break
        if not in_box(q, u0, u1, p):
            continue
        smalls = primes[:qi]
        terms = small_divisors(smalls)
        used_q = False
        for b in range(q+1, len(flags)):
            if b**v1.denominator >= p**v1.numerator:
                break
            if not in_box(b, v0, v1, p):
                continue
            prime_b = bool(flags[b])
            if not prime_b:
                least_b = next(t for t in primes if b % t == 0)
                if least_b**(3*v1.denominator) <= p**v1.numerator:
                    continue
            d = q*b
            left = p//d
            right_ends = [(p+length)//d for length in (H, L)]
            if prime_b:
                pairs += 1
                used_q = True
                least = cofactor_least(left, right_ends[-1], primes)
                high = [t for t in smalls if d*t > cutoff]
                high_terms = [(e, (-1)**k) for e, k in terms if d*e > cutoff]
                if audit_crossings:
                    crossings = list(first_crossings(smalls, cutoff//d))
            for row, hist, right in zip(rows, histograms, right_ends):
                rough = sum((-1)**k * (right//e-left//e) for e, k in terms)
                row["U"] += rough
                if not prime_b:
                    row["V"] += rough
                    continue
                row["T"] += rough
                row["F"] += right-left
                singles = sum(right//t-left//t for t in smalls)
                row["S"] += singles
                row["J"] += sum(right//t-left//t for t in high)
                section = least[:right-left]
                one_cross = int(np.count_nonzero((section > cutoff//d) & (section < q)))
                row["B"] += one_cross
                signed_tail = sum(sign*(right//e-left//e) for e, sign in high_terms)
                row["W"] += signed_tail
                if audit_crossings:
                    regrouped = sum(sign*sum((-1)**k*(right//(f*e)-left//(f*e)) for e, k in tail)
                                    for f, sign, tail in crossings)
                    assert regrouped == signed_tail
                    first_level = sum(sum((-1)**k*(right//(f*e)-left//(f*e)) for e, k in tail)
                                      for f, sign, tail in crossings if f in high)
                    assert first_level == one_cross
                row["M"] += rough-(right-left)+singles
                row["K"] += sum((-1)**(k-3)*comb(k-1, 2)*(right//e-left//e)
                                for e, k in terms if k >= 3)
                factors, multiplicities = np.unique(section, return_counts=True)
                counted = 0
                for factor, multiplicity in zip(factors.tolist(), multiplicities.tolist()):
                    if factor == 0:
                        row["P"] += multiplicity
                    elif factor >= q:
                        hist[factor] = hist.get(factor, 0) + multiplicity
                    else:
                        continue
                    counted += multiplicity
                assert counted == rough
        if used_q:
            qs.append(q)
    for row, hist in zip(rows, histograms):
        assert row["T"] == row["U"]-row["V"] == row["P"]+sum(hist.values())
        assert row["T"] == row["F"]-row["S"]+row["M"]
        assert 2*row["K"] <= row["M"]
    return rows, histograms, pairs, qs


def metrics(p, H, L, rows, hists):
    # Integer numerators preserve exact directions and ties.
    a, b = rows
    diff = {k: L*a[k]-H*b[k] for k in a}
    neg = lambda x: max(0, -x)
    direct = neg(diff["P"])+neg(diff["T"]-diff["P"])
    reverse = neg(diff["U"])+max(0, diff["V"])
    sep = neg(diff["P"]) + sum(neg(L*hists[0].get(k, 0)-H*hists[1].get(k, 0))
                               for k in hists[0].keys() | hists[1].keys())
    assert sep >= direct
    scale = log(p)/(L*H)
    return (diff["T"]*scale, (diff["M"]-diff["J"])*scale, diff["W"]*scale,
            direct*scale, sep*scale, reverse*scale, (direct > reverse)-(direct < reverse))


def next_prime(x, primes):
    k = x+1 if x % 2 == 0 else x+2
    while True:
        for t in primes:
            if t*t > k:
                return k
            if not k % t:
                break
        else:
            raise ValueError("extend prime table")
        k += 2


def main():
    flags = primes_through(1_001_000)
    primes = np.flatnonzero(flags).tolist()
    for x in (1327, 31397, 1357201):
        h = isqrt(4*x)+1
        for box in BOXES:
            row = get_box(x, h, 8*h, box, primes, flags, audit_crossings=True)[0][0]
            ref = audit_directly(x, h, box)
            assert all(row[k] == ref[k] for k in row.keys() & ref.keys())

    print("p box pairs qs short_T short_M short_J short_three net remainder mobius_tail direct direct_by_least reverse winner short_one_cross")
    for e in range(8, 13):
        base = 10**e
        for offset in (0, 32, 64):
            p = next_prime(base+offset*isqrt(base), primes)
            H = isqrt(4*p)+1
            L = 8*H
            boxes = []
            for i, box in enumerate(BOXES, 1):
                rows, hists, pairs, qs = get_box(p, H, L, box, primes, flags, audit_crossings=(offset == 0))
                boxes.append((rows, hists))
                vals = metrics(p, H, L, rows, hists)
                print(p, i, pairs, ",".join(map(str,qs)), *(rows[0][k] for k in "TMJK"),
                      *(f"{v:.8f}" for v in vals[:-1]), vals[-1], rows[0]["B"])
            rows = [{k: boxes[0][0][j][k]+boxes[1][0][j][k] for k in boxes[0][0][j]}
                    for j in (0, 1)]
            hists = []
            for j in (0, 1):
                a, b = (h[j] for _, h in boxes)
                hists.append({k:a.get(k, 0)+b.get(k, 0) for k in a.keys() | b.keys()})
            vals = metrics(p, H, L, rows, hists)
            print(p, "pooled - -", *(rows[0][k] for k in "TMJK"),
                  *(f"{v:.8f}" for v in vals[:-1]), vals[-1], rows[0]["B"], flush=True)


if __name__ == "__main__":
    main()

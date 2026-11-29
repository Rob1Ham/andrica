"""Frozen-box cofactor comparisons. Run with Python 3.10+ and NumPy."""
from bisect import bisect_right
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import isqrt, prod
import json

import numpy as np


BOXES = (
    (F(1, 30), F(2, 25), F(1, 6), F(1, 3)),
    (F(2, 25), F(3, 25), F(1, 5), F(7, 25)),
)
RECORDS = (7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733)
LIMIT = 10_000_000
# T is the prime-r rough sum. P treats only prime cofactors. U sieves the
# medium variable; V is its composite part. F, S and M count multiples,
# individual small-prime hits and the overlap correction. A is parity-weighted T.
# J restricts S to q*r*t > p**(37/75). W is the signed sum over all
# squarefree small-prime divisors e for which q*r*e > p**(37/75).
FIELDS = "TPUVFSMAJW"


def small_divisors(smalls):
    terms = [(1, 0)]
    for t in smalls:
        terms += [(e*t, k+1) for e, k in terms]
    return terms


def primes_through(n):
    flags = np.ones(n + 1, dtype=bool)
    flags[:2] = False
    for x in range(2, isqrt(n) + 1):
        if flags[x]:
            flags[x*x::x] = False
    return flags


def prime_factors(n):
    factors = []
    k = 2
    while k*k <= n:
        while n % k == 0:
            factors.append(k)
            n //= k
        k += 1
    if n > 1:
        factors.append(n)
    return factors


def prefix(values):
    return np.cumsum(values, dtype=np.int32)


def tally(limit):
    prime = primes_through(limit)
    prime_list = np.flatnonzero(prime).tolist()
    starts = [p for p in prime_list if p >= 1000 or p in RECORDS]
    p = np.array(starts, dtype=np.int64)
    H = np.array([isqrt(4*x) + 1 for x in starts])
    medium = np.maximum(H, [isqrt(isqrt(x**3)) for x in starts])
    lengths = (H, p, medium)
    endpoints = [p + length for length in lengths]

    # No q<b pair has product below six in either orientation.
    max_s = 2*limit//6
    pi = prefix(prime[:max_s+1])
    liouville = np.ones(max_s + 1, dtype=np.int8)
    for t in prime_list[:bisect_right(prime_list, max_s)]:
        power = t
        while power <= max_s:
            liouville[power::power] *= -1
            power *= t

    @lru_cache(None)
    def rough_prefix(q):
        rough = np.ones(max_s + 1, dtype=bool)
        rough[0] = False
        for t in prime_list:
            if t >= q:
                break
            rough[t::t] = False
        return prefix(rough), prefix(rough*liouville)

    @lru_cache(None)
    def cutoff(base, exponent, strict):
        # First prime start with p**exponent > base (or >= base).
        lo, hi = 0, len(starts)
        target = base ** exponent.denominator
        while lo < hi:
            mid = (lo + hi)//2
            val = starts[mid] ** exponent.numerator
            if val < target or (strict and val == target):
                lo = mid+1
            else:
                hi = mid
        return lo

    output = []
    for u0, u1, v0, v1 in BOXES:
        counts = {key: np.zeros((3, len(p)), dtype=np.int32) for key in FIELDS}
        active = np.zeros(len(p), dtype=np.int32)
        for q in prime_list:
            if cutoff(q, u1, True) == len(p):
                break
            low_q, high_q = cutoff(q, u1, True), cutoff(q, u0, False)
            rough, signed = rough_prefix(q)
            for b in range(q+1, limit+1):
                low_b = cutoff(b, v1, True)
                if low_b == len(p):
                    break
                lo = max(low_q, low_b)
                hi = min(high_q, cutoff(b, v0, False))
                if lo >= hi:
                    continue
                is_prime = bool(prime[b])
                if not is_prime:
                    factors = prime_factors(b)
                    if len(factors) != 2:
                        continue
                    # In the reversed sum, every prime factor of b exceeds p**(v1/3).
                    hi = min(hi, cutoff(factors[0], v1/3, False))
                    if lo >= hi:
                        continue
                group = slice(lo, hi)
                if is_prime:
                    active[group] += 1
                d = q*b
                high_prefixes = [(e, (-1)**k, min(hi, cutoff(d*e, F(37, 75), False)))
                                 for e, k in small_divisors(prime_list[:bisect_right(prime_list, q-1)])
                                 if is_prime and k]
                left = p[group]//d
                rough_left = rough[left]
                for j, end in enumerate(endpoints):
                    right = end[group]//d
                    good = rough[right] - rough_left
                    counts["U"][j, group] += good
                    if not is_prime:
                        counts["V"][j, group] += good
                        continue
                    counts["T"][j, group] += good
                    counts["P"][j, group] += pi[right] - pi[left]
                    counts["A"][j, group] += good + signed[right] - signed[left]
                    counts["F"][j, group] += right-left
                    for e, sign, stop in high_prefixes:
                        if lo < stop:
                            num = stop-lo
                            counts["W"][j, lo:stop] += sign*(right[:num]//e-left[:num]//e)
                    for t in prime_list:
                        if t >= q:
                            break
                        counts["S"][j, group] += right//t-left//t
                        end_high = min(hi, cutoff(t*d, F(37, 75), False))
                        if lo < end_high:
                            n_high = end_high-lo
                            counts["J"][j, lo:end_high] += right[:n_high]//t-left[:n_high]//t
                    # At this finite cap only q=2,3,5 occur. For q=5 the
                    # simultaneous hits are precisely the multiples of 2*3.
                    assert q <= 5
                    if q == 5:
                        counts["M"][j, group] += right//6-left//6
        assert np.array_equal(counts["T"], counts["U"]-counts["V"])
        assert np.array_equal(counts["T"], counts["F"]-counts["S"]+counts["M"])
        assert np.all(counts["P"] <= counts["T"])
        output.append((counts, active))
    return p, lengths, output


def audit_directly(p, length, box):
    """Independent trial factorization, including square cofactors and square medium factors."""
    u0, u1, v0, v1 = box

    def inside(k, low, high):
        return (p**low.numerator < k**low.denominator
                and k**high.denominator < p**high.numerator)

    result = {k: 0 for k in FIELDS}
    for q in range(2, p+1):
        if q**u1.denominator >= p**u1.numerator:
            break
        if prime_factors(q) != [q] or not inside(q, u0, u1):
            continue
        for b in range(q+1, p+1):
            if b**v1.denominator >= p**v1.numerator:
                break
            if not inside(b, v0, v1):
                continue
            fs = prime_factors(b)
            if fs[0]**(3*v1.denominator) <= p**v1.numerator:
                continue
            for s in range(p//(q*b)+1, (p+length)//(q*b)+1):
                sc = prime_factors(s)
                hits = len({t for t in sc if t < q})
                good = hits == 0
                result["U"] += good
                if len(fs) > 1:
                    result["V"] += good
                    continue
                result["F"] += 1
                result["S"] += hits
                result["J"] += sum((q*b*t)**75 > p**37 for t in set(sc) if t < q)
                small = sorted(t for t in set(sc) if t < q)
                result["W"] += sum((-1)**k for k in range(1, len(small)+1)
                                   for subset in combinations(small, k) if (q*b*prod(subset))**75 > p**37)
                result["M"] += max(hits-1, 0)
                result["T"] += good
                result["P"] += len(sc) == 1
                result["A"] += good * (1+(-1)**len(sc))
    return result


def summarize(p, lengths, counts, active, j):
    H, L = lengths[0], lengths[j]
    # Numerators for short - H/L * reference. Exact integer comparisons
    # determine the winning grouping, including ties.
    def delta(key):
        a = counts[key]
        return L*a[0] - H*a[j]
    t, pr, un, v = (delta(key) for key in "TPUV")
    direct = np.maximum(0, -pr) + np.maximum(0, pr-t)
    reverse = np.maximum(0, -un) + np.maximum(0, v)
    assert np.all(un-v == t)
    assert np.all(direct+t == np.maximum(0, pr) + np.maximum(0, t-pr))
    assert np.all(reverse+t == np.maximum(0, un) + np.maximum(0, -v))
    norm = np.log(p)/(H*L)
    live = active > 0
    if not np.any(live):
        return {}
    def worst(nums):
        i = np.argmax(np.where(live, nums*norm, -np.inf))
        return [round(float(nums[i]*norm[i]), 8), int(p[i])]
    def compare(mask):
        return dict(zip(("direct", "reverse", "tie"),
                        (int(np.sum(mask & x)) for x in
                         (direct < reverse, reverse < direct, direct == reverse))))
    scores = t*norm
    parity_scores = delta("A")*norm
    assert np.min(abs(scores[live]+0.1)) > 1e-12
    assert np.min(abs(parity_scores[live]+0.1)) > 1e-12
    return {
        "active": int(np.sum(live)), "reversed_composite_active": int(np.sum(counts["V"][j]>0)),
        "wins": compare(live), "wins_with_composite_medium": compare(live & (counts["V"][j]>0)),
        "net_down": worst(-t), "net_up": worst(t),
        "direct_down": worst(direct), "reversed_down": worst(reverse),
        "direct_up": worst(direct+t), "reversed_up": worst(reverse+t),
        "down_fail_at_0.1": int(np.sum(live & (scores < -0.1))),
        "test_distance": float(np.min(abs(scores[live]+0.1))),
        "parity_down_fail_at_0.1": int(np.sum(live & (parity_scores < -0.1))),
        "overlap_down": worst(-delta("M")), "overlap_up": worst(delta("M")),
        "high_single_reference_active": int(np.sum(live & (counts["J"][j]>0))),
        "remainder_down": worst(delta("J")-delta("M")), "remainder_up": worst(delta("M")-delta("J")),
        "high_mobius_down": worst(-delta("W")), "high_mobius_up": worst(delta("W")),
        "high_mobius_down_fail_at_0.1": int(np.sum(live & (delta("W")*norm < -0.1))),
        "absolute_net_q95": float(np.quantile(np.abs(scores[live]), .95)),
    }


def check_fixed_pair_witness():
    # Both measures live in the genuine interval at a required record start.
    p, q, r = 1357201, 5, 47
    d, h = q*r, isqrt(4*p)+1
    u0, u1, v0, v1 = BOXES[1]
    for a, lo, hi in ((q, u0, u1), (r, v0, v1)):
        assert p**lo.numerator < a**lo.denominator and a**hi.denominator < p**hi.numerator
    assert (3*d)**75 <= p**37 < (6*d)**75
    rows = []
    for cofactors in ((5777, 5778), (5776, 5781)):
        assert all(p < d*k <= p+h for k in cofactors)
        rows.append([sum(k % e == 0 for k in cofactors) for e in (1, 2, 3, 6)])
    assert rows == [[2, 1, 1, 1], [2, 1, 1, 0]]
    assert [a-b-c+d for a, b, c, d in rows] == [1, 0]


def main():
    check_fixed_pair_witness()
    p, lengths, output = tally(LIMIT)
    print("Scanned", len(p), "starts")
    for k, (counts, active) in enumerate(output):
        # Exhaustive independently enumerated short windows, plus nested and
        # dyadic references at smaller starts. Validate every channel.
        for x in (*RECORDS, 65537, int(p[-1])):
            i = int(np.searchsorted(p, x))
            for j in ([0, 1, 2] if x < 100_000 else [0]):
                ref = audit_directly(x, int(lengths[j][i]), BOXES[k])
                assert all(counts[key][j, i] == ref[key] for key in FIELDS), (j, x)
        print("Box", k+1)
        for j, name in ((1, "dyadic"), (2, "three_quarters")):
            print(name, json.dumps(summarize(p, lengths, counts, active, j), sort_keys=True))
        print("Record starts, pair exposures, short T/P/V/M")
        for x in RECORDS:
            i = np.searchsorted(p, x)
            print(x, int(active[i]), *(int(counts[key][0, i]) for key in "TPVM"))
    pooled = {key: output[0][0][key] + output[1][0][key] for key in FIELDS}
    total_active = output[0][1] + output[1][1]
    print("Boxes pooled before taking positive parts")
    for j in (1, 2):
        print(j, json.dumps(summarize(p, lengths, pooled, total_active, j), sort_keys=True))


if __name__ == "__main__":
    main()

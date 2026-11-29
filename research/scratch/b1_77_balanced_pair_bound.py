"""Check the two-coordinate upper bound and transfers on balanced semiprimes.

Run from the repository root with python3 -B research/scratch/b1_77_balanced_pair_bound.py.
Use --details for both widths and bands at every start.
"""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from math import isqrt

from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import LARGE, RECORDS, S, divisors, lg
from b1_42_reciprocal_sample import mangoldt_sieve
from b1_62_quarter_divisors import integer_root


def constants():
    k, ell = F(11, 30), F(8, 15)
    theta = (k + ell) / (2 + 2 * k)
    level = (F(1, 2) - theta) / (1 - theta)
    cost = 8 / level**2
    assert (theta, level, cost) == (F(27, 82), F(14, 55), F(6050, 49))
    d = F(117, 800)
    low, high = (F(55, 100) / d) ** 2, (F(57, 100) / d) ** 2
    right = F(494, 1000)
    for left, narrow in [(F(480, 1000), False), (F(485, 1000), True)]:
        width = right - left
        # C >= 4*width because t*(1-t) <= 1/4. Bound the
        # maximum added density using monotonicity up to 1/2.
        extra = 1 / (4 * width * left * (1 - left))
        assert high + extra < 128
        assert F(342, 100) + 1 / (4 * width * (1 - right)) < 2 / (1 - 2 * left)
        if narrow:
            assert 1 + low * width > cost * width
        else:
            assert high + extra < cost and high + extra < 2 / d**2
    print("theta, summed level, coefficient", theta, level, cost)
    return cost


def compare(count, p, width, per_exponent, length):
    lower = F(count * lg(p), S * width)
    upper = F(count * (lg(p) + 1), S * width)
    assert upper - lower < F(1, 10**15)
    limit = per_exponent * length
    if lower > limit:
        return True
    assert upper <= limit, (p, lower, upper, limit)
    return False


def panel():
    flags, _ = mangoldt_sieve(10_000_000)
    sample = {
        flags.find(b"\x01", 10**d + 9 * i * 10**d // 32)
        for d in range(3, 7)
        for i in range(32)
    }
    starts = (
        sample
        | set(RECORDS)
        | {flags.rfind(b"\x01", 0, 10_000_001), 10_000_019, 1_300_000_003, LARGE}
    )
    assert len(starts) == 141
    return sorted(starts)


def evaluate(p, cost):
    h = 1 + isqrt(4 * p)
    factors = factor_interval(p, h)
    gap = next(i for i, fs in enumerate(factors) if len(fs) == 1)
    rough = integer_root(p**117, 800)
    hi = integer_root(p**247, 500)
    for lo_exp, lower in [
        (480, integer_root(p**12, 25)),
        (485, integer_root(p**97, 200)),
    ]:
        length = F(494 - lo_exp, 1000)
        totals = Counter()
        for i, fs in enumerate(factors):
            if i == gap:
                interior = totals.copy()
            if len(fs) == 1:
                totals["primes"] += 1
            elif fs[0] > rough:
                n = p + i + 1
                ds = [q for q in divisors(fs, hi) if q > lower]
                assert all(n % q == 0 and q < n // q for q in ds)
                totals["pairs"] += len(ds)
                if len(fs) == 2 and lower < fs[0] <= hi:
                    assert ds == [fs[0]]
                    totals["recipients"] += 1
        for kind, width, c in [("full", h, totals), ("interior", gap, interior)]:
            moved = min(c["primes"], 30 * c["recipients"])
            genuine = c["pairs"]
            weighted = genuine + moved
            old = compare(weighted, p, width, 128, length)
            new = compare(weighted, p, width, cost, length)
            raw_new = compare(genuine, p, width, cost, length)
            raw_old = compare(genuine, p, width, 128, length)
            assert not old or new
            yield (
                (lo_exp, kind),
                Counter(
                    cases=1,
                    pairs=genuine,
                    recipients=c["recipients"],
                    moved=moved,
                    active=int(moved > 0),
                    fully_deleted=int(moved > 0 and moved == c["primes"]),
                    genuine_old_fail=int(raw_old),
                    genuine_new_fail=int(raw_new),
                    weighted_old_fail=int(old),
                    weighted_new_fail=int(new),
                    new_only=int(new and not old),
                ),
                (genuine, weighted, width, c["primes"]),
            )


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--details", action="store_true")
    details = parser.parse_args().details
    cost = constants()
    groups = {}
    for p in panel():
        for key, stats, row in evaluate(p, cost):
            groups.setdefault(key, Counter()).update(stats)
            if details or p in (*RECORDS, LARGE) or stats["new_only"]:
                print(
                    "start",
                    p,
                    *key,
                    "true/weighted pairs, length, primes",
                    *row,
                    "old/new failures",
                    stats["weighted_old_fail"],
                    stats["weighted_new_fail"],
                )
    for k, v in groups.items():
        print("total", *k, dict(v))


if __name__ == "__main__":
    main()

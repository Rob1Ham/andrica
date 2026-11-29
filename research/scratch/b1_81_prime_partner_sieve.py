"""Directed constants and genuine-window tests for the pooled prime-partner sieve.

Run python3 -B research/scratch/b1_81_prime_partner_sieve.py [--details].
The same factorization and logarithm routines are used in the B1_55 site identity.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import isqrt

from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import LARGE, RECORDS
from b1_55_pair_debit import G, add, flip, site
from b1_55_signed_balance import certify_margin, log_interval
from b1_62_quarter_divisors import integer_root
from b1_74_unmarked_triples import normalized
from b1_77_balanced_pair_bound import panel


LEVEL = F(3, 5)
HALF = F(1, 2)
JOIN = F(2, 5)
PAIR_JOIN = F(3, 8)
ZERO = (0, 0)


def mul(interval, value):
    v, w = interval
    return min(v * value, w * value), max(v * value, w * value)


def count_cap(left, right):
    # Integral of 2/[t(3/5-t)].
    return mul(
        log_interval(right * (LEVEL - left) / (left * (LEVEL - right))), 2 / LEVEL
    )


def weight_cap(left, right):
    # Integral of (2t)*2/[t(3/5-t)].
    return mul(log_interval((LEVEL - left) / (LEVEL - right)), 4)


def pair_ratio(x):
    if x < PAIR_JOIN:
        return (1 - 2 * x) / (HALF - 2 * x / 3)
    if x <= JOIN:
        return F(1)
    return (1 - 2 * x) / (LEVEL - x)


def constants():
    old = certify_margin(F(0))
    gain = add(mul(log_interval(F(5, 4)), F(-4, 3)), mul(log_interval(F(2)), F(2, 3)))
    linear_lower = add(old, gain)[0]
    upper = F(0)
    for a, b in [(F(1, 3), PAIR_JOIN), (PAIR_JOIN, JOIN), (JOIN, HALF)]:
        step = (b - a) / 1024
        for j in range(1024):
            left = a + j * step
            right = left + step
            upper += step * pair_ratio(left) * 2 / left * log_interval(6 * right - 1)[1]
    lower = linear_lower - upper
    strip = (F(48, 100), F(494, 1000))
    small = count_cap(*strip)[1]
    large = count_cap(1 - strip[1], 1 - strip[0])[1]
    debit = weight_cap(*strip)[1]
    tail = weight_cap(F(49, 100), HALF)[1]
    assert linear_lower > F(71626, 100000) and upper < F(1990, 10000)
    assert (
        lower > F(5173, 10000) and small < F(50935, 100000) and large < F(62854, 100000)
    )
    assert debit < F(49622, 100000) and lower - debit > F(210, 10000)
    assert lower - tail > F(136, 1000)
    z, v = F(1, 6), F(19, 100)
    reference = add(log_interval(HALF / v), mul(log_interval((1 - v) / HALF), 3))
    reference = add(reference, log_interval((1 - z) / (1 - v)))
    correction = ((1 - v) ** 42 + v**42 - (1 - z) ** 42 - z**42) / 42
    reference = add(reference, (correction, correction))
    assert F(2443254, 10**6) < reference[0] <= reference[1] < F(2443255, 10**6)
    assert F(305, 100) - reference[1] > F(6067, 10000)
    assert (lower - tail) / F(98, 100) > F(1389, 10000)
    edge_cost = weight_cap(F(499999, 10**6), HALF)[1]
    assert lower - edge_cost > F(5173, 10000)
    print(
        "integer-partner reference",
        float(reference[0]),
        "residual allowance",
        float(F(305, 100) - reference[1]),
    )
    print(
        "outward certificates as decimals, truncated for display",
        dict(
            B0_lower=float(linear_lower),
            K_upper=float(upper),
            P_plus_Z_lower=float(lower),
            small_label_upper=float(small),
            large_label_upper=float(large),
            strip_weight_upper=float(debit),
            exterior_lower=float(lower - debit),
            upper_tail_weight=float(tail),
            below_point49_lower=float(lower - tail),
        ),
    )
    return {
        "B0": (">=", F(71626, 100000)),
        "K": ("<=", F(199, 1000)),
        "P+Z": (">=", F(5173, 10000)),
        "strip": ("<=", F(50935, 100000)),
        "weighted_strip": ("<=", F(49622, 100000)),
        "outside+P-quartets": (">=", F(210, 10000)),
        "below_point49+P-quartets": (">=", F(136, 1000)),
    }


def evaluate(p, tests):
    H = 1 + isqrt(4 * p)
    factors = factor_interval(p, H)
    prefix = next(i for i, fs in enumerate(factors) if len(fs) == 1)
    small = integer_root(p**12, 25)
    large = integer_root(p**247, 500)
    tail = integer_root(p**49, 100)
    sums = dict.fromkeys(tests, ZERO)
    for i, fs in enumerate(factors, 1):
        n = p + i
        if len(set(fs)) == len(fs) and fs[0] ** 6 > p:
            scores, _ = site(n, fs, False)
            inside = len(fs) == 2 and small < fs[0] <= large
            beyond = len(fs) == 2 and fs[0] > tail
            strip_credit = scores["semi"] if inside else ZERO
            b0 = scores["T0"] if len(fs) % 2 == 0 else flip(scores["T0"])
            measured = {
                "B0": b0,
                "K": scores["K"],
                "P+Z": scores["credit_lower"],
                "strip": (G, G) if inside else ZERO,
                "weighted_strip": strip_credit,
                "outside+P-quartets": add(scores["credit_lower"], flip(strip_credit)),
                "below_point49+P-quartets": add(
                    scores["credit_lower"], flip(scores["semi"] if beyond else ZERO)
                ),
            }
            for key, x in measured.items():
                sums[key] = add(sums[key], x)
        if i == prefix or i == H:
            results = {}
            for key, (sign, threshold) in tests.items():
                lower, upper = normalized(sums[key], p, i)
                assert upper - lower < F(1, 10**14)
                assert upper < threshold or lower > threshold
                failed = upper < threshold if sign == ">=" else lower > threshold
                results[key] = (lower, upper, failed)
            yield ("full" if i == H else "interior"), results


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--details", action="store_true")
    show = parser.parse_args().details
    tests = constants()
    sets = defaultdict(Counter)
    special = {287347, 637883, 638159, 359761}
    for p in sorted(set(panel()) | special):
        for kind, values in evaluate(p, tests):
            groups = [kind] if p in special else []
            # Keep the historical 141-window panel distinct from the four stress starts.
            if p not in special:
                groups = [kind + "-panel"]
            for group in groups:
                sets[group]["windows"] += 1
                sets[group].update({key: int(v[2]) for key, v in values.items()})
            if show or p in set(RECORDS) | special | {LARGE}:
                print(
                    "case",
                    p,
                    kind,
                    {k: round(float(v[0]), 8) for k, v in values.items()},
                )
    for k, v in sets.items():
        print("failures", k, dict(v))


if __name__ == "__main__":
    main()

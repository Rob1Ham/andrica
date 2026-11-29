"""B1_83. Liouville row changes for the genuine larger-prime slab.

python3 -B research/scratch/b1_83_parity_partner.py [--details]
All thresholds use integer powers and directed logarithm intervals.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import isqrt

from b1_25_transfer_gate import factor_interval, primes_to
from b1_31_visible_cofactor_rows import LARGE, RECORDS, S, lg
from b1_55_pair_debit import add, site
from b1_55_signed_balance import log_interval
from b1_62_quarter_divisors import integer_root
from b1_63_marked_composites import classify
from b1_74_unmarked_triples import normalized
from b1_77_balanced_pair_bound import panel

PEAKS = {287347, 637883, 638159, 359761}


def scalar_bounds():
    z, v = F(1, 6), F(19, 100)
    rough = 2 * (log_interval(F(5))[0] + F(16, 243))
    credit = 2 * (2 * log_interval(F(5, 3))[0] - F(17, 108))
    triple = (1 - 4 * z) ** 2 / (12 * z**2 * (1 - v - 2 * z))
    mark = (
        2
        * (1 / (1 - v) + triple)
        * (1 + v + v * (1 - z) ** 42)
        * log_interval(v / z)[1]
    )
    lo, hi = F(480, 1000), F(494, 1000)
    balanced = 2 * log_interval(hi * (1 - lo) / (lo * (1 - hi)))[1]
    assert rough > F(33505, 10000) and credit > F(1728, 1000)
    assert triple < F(700, 1000) and mark < F(61, 100)
    assert credit + rough - mark > F(446, 100)
    assert balanced < F(113, 1000) and 4 * log_interval(F(51, 50))[1] < F(80, 1000)
    assert 2 * (F(17, 108) - F(16, 243)) < F(184, 1000)


def checks(p):
    H = 1 + isqrt(4 * p)
    fs = factor_interval(p, H)
    gap = next(i for i, f in enumerate(fs) if len(f) == 1)
    lo = integer_root(p**253, 500)
    hi = integer_root(p**13, 25)
    D = integer_root(p**39, 500)
    tau = [sum(d % e == 0 for e in range(1, d + 1)) for d in range(D + 1)]
    primes = [q for q in primes_to(hi) if q > lo]
    slab = set(primes)
    sixth, marked = integer_root(p, 6), integer_root(p**19, 100)
    delta = [0] * (D + 1)
    total = [0] * (D + 1)
    J, parity_J, parity_Z = (0, 0), (0, 0), (0, 0)
    for i, factors in enumerate(fs, 1):
        n = p + i
        sign = (-1) ** len(factors)
        for ell in set(factors) & slab:
            for d in range(1, D + 1):
                if (n // ell) % d == 0:
                    delta[d] += sign
                    total[d] += 1
        if factors[0] > sixth and len(factors) == len(set(factors)):
            marks = [q for q in factors if q <= marked]
            score = classify(n, factors, marks)
            J = add(J, score)
            if sign == 1:
                assert len(factors) in (2, 4)
                parity_J = add(parity_J, add(score, score))
                z = site(n, factors, False)[0]["credit_deleted"]
                parity_Z = add(parity_Z, add(z, z))
        if i not in (gap, H):
            continue

        local = 0
        for d in range(1, D + 1):
            # Independently enumerate actual multiples, retaining localized signs.
            pooled = 0
            for ell in primes:
                step = ell * d
                signed = sum(
                    (-1) ** len(fs[m - p - 1])
                    for m in range((p // step + 1) * step, p + i + 1, step)
                )
                local += abs(signed)
                pooled += signed
            assert pooled == delta[d]
        abs_sum = sum(map(abs, delta))
        weighted = sum(tau[d] * abs(delta[d]) for d in range(1, D + 1))
        assert abs_sum <= local <= sum(total)
        raw = {
            "A1": (abs_sum * lg(p), abs_sum * (lg(p) + 1), i * S),
            "A2_tau": (weighted * lg(p) ** 2, weighted * (lg(p) + 1) ** 2, i * S * S),
        }
        limits = {
            "A1": F(1),
            "A2_tau": F(1),
            "J": F(305, 100),
            "parity_J": F(305, 100),
            "parity_Z": F(5173, 10000),
        }
        norms = {k: (F(a, c), F(b, c)) for k, (a, b, c) in raw.items()}
        norms.update(
            {
                k: normalized(v, p, i)
                for k, v in [("J", J), ("parity_J", parity_J), ("parity_Z", parity_Z)]
            }
        )
        failures = set()
        for k, (a, b) in norms.items():
            assert b - a < F(1, 10**14)
            assert b < limits[k] or a > limits[k]
            failed = b < limits[k] if k == "parity_Z" else a > limits[k]
            if failed:
                failures.add(k)
        yield (
            "full" if i == H else "interior",
            D,
            i,
            sum(total),
            tuple(delta[1:]),
            local,
            {k: round(float((a + b) / 2), 8) for k, (a, b) in norms.items()},
            failures,
        )


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--details", action="store_true")
    details = parser.parse_args().details
    scalar_bounds()
    starts = set(panel())
    assert len(starts) == 141 and not (starts & PEAKS)
    counts = defaultdict(Counter)
    for p in sorted(starts | PEAKS):
        for kind, D, h, hits, rows, local, values, fail in checks(p):
            group = ("peaks" if p in PEAKS else "panel", kind)
            counts[group].update(fail)
            counts[group].update(windows=1, hits=hits, empty=int(hits == 0))
            if details or p in set(RECORDS) | PEAKS | {LARGE}:
                print(
                    "case",
                    p,
                    kind,
                    h,
                    "D",
                    D,
                    "hits",
                    hits,
                    "delta",
                    rows,
                    "absolute localized total",
                    local,
                    values,
                )
    for group, count in sorted(counts.items()):
        print("group", group, dict(count))


if __name__ == "__main__":
    main()

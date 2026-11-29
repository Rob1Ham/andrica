"""Certify the uniform sieve coefficient and measure the true folded prime-label term."""

from fractions import Fraction
from math import isqrt

from b1_25_transfer_gate import factor_interval
from b1_31_visible_cofactor_rows import S, lg
from b1_51_short_shifts import STARTS


def coefficient(t):
    return 1 - t - 6 * t**2 + 4 * t**3


def integral_upper():
    lower, upper = Fraction(7, 20), Fraction(2, 5)
    width = (upper - lower) / 2048
    # Round each upper rectangle outwards to keep the certificate small.
    grid = 10**14
    total = 0
    for i in range(2048):
        left = lower + i * width
        right = left + width
        maximum = max(abs(coefficient(left)), abs(coefficient(right)))
        area = 2 * width * maximum / (left * (Fraction(1, 2) - right))
        total += -(-area.numerator * grid // area.denominator)
    return Fraction(total, grid)


def score(p):
    height = 1 + isqrt(4 * p)
    factors = factor_interval(p, height)
    gap = next(i for i, row in enumerate(factors) if len(row) == 1)
    scores = {}
    for name, length in [("full", height), ("interior", gap)]:
        lower = upper = mass_lower = mass_upper = 0
        labels = 0
        grid = 10**19
        for offset, row in enumerate(factors[:length], 1):
            if len(row) != len(set(row)) or min(row) ** 6 <= p:
                continue
            sign = (-1) ** (len(row) - 1)
            for prime in row:
                if prime**20 <= p**7 or prime**5 > p**2:
                    continue
                # coefficient is decreasing throughout [0,1].
                ln_n = lg(p + offset)
                ln_r = lg(prime)
                low = coefficient(Fraction(ln_r + 1, ln_n))
                high = coefficient(Fraction(ln_r, ln_n + 1))
                a = low.numerator * grid // low.denominator
                b = -(-high.numerator * grid // high.denominator)
                lower += a if sign == 1 else -b
                upper += b if sign == 1 else -a
                mass_lower += max(0, a, -b)
                mass_upper += max(abs(a), abs(b))
                labels += 1
        normalization = grid * length * S
        endpoints = [m * l for m in (lower, upper) for l in (lg(p), lg(p) + 1)]
        signed = (
            Fraction(min(endpoints), normalization),
            Fraction(max(endpoints), normalization),
        )
        unsigned = (
            Fraction(mass_lower * lg(p), normalization),
            Fraction(mass_upper * (lg(p) + 1), normalization),
        )
        assert signed[1] - signed[0] < Fraction(1, 10**14)
        assert max(abs(v) for v in signed) <= unsigned[1]
        assert unsigned[1] - unsigned[0] < Fraction(1, 10**14)
        scores[name] = signed, unsigned, labels
    return scores


def main():
    ceiling = Fraction(106, 1000)
    bound = integral_upper()
    assert bound < ceiling
    print("Exact upper quadrature", bound, float(bound))
    passed = {"full": 0, "interior": 0}
    for p in STARTS:
        for name, (signed, unsigned, labels) in score(p).items():
            assert unsigned[1] <= ceiling or unsigned[0] > ceiling
            passed[name] += int(unsigned[1] <= ceiling)
            print(
                p,
                name,
                "labels",
                labels,
                "signed",
                float(signed[0]),
                "abs upper",
                float(unsigned[1]),
            )
    print("Unsigned mass at most 0.106", passed, "out of", len(STARTS), "per panel")


if __name__ == "__main__":
    main()

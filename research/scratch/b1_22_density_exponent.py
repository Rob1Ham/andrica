"""Check the Gafni–Tao exponent used for B1_22's prime-deficient flanks.

Theorem 1.3 and Tables 1 and 2 of Gafni and Tao,
https://arxiv.org/html/2505.24017v1 , Essent. Number Theory 5 (2026).
All bounds are rational. For theta = 1/2 - eta with 0 < eta <= 1/200,
the tables imply mu(theta) <= 183/260 + 7 eta. The conversion from
variable-length real intervals to fixed-width integer starts is in
the B1_22 research note.
"""

from fractions import Fraction as F
from math import isqrt


TARGET = F(183, 260)
SIGMA_CUT = F(79, 100)
DENSITY_CAP = F(39, 20)


def rational(x):
    return (x, x)


def radical_endpoint(a, sign, radicand, divisor):
    scale = 10**10
    root = isqrt(radicand * scale**2)
    assert root**2 <= radicand * scale**2 < (root + 1)**2
    bounds = ((a + sign * F(root + offset, scale)) / divisor for offset in (0, 1))
    return tuple(sorted(bounds))


def check_density_filter():
    # Table 1, restricted to sigma >= .79. Combine adjacent identical formulas.
    # Each row supplies numerator / (slope*sigma + constant).
    bounds = [
        (SIGMA_CUT, 9, 16, -8),
        (F(1867, 2347), 3, 2, 0),
        (F(7, 8), 3, 10, -7),
        (F(279, 314), 24, 30, -11),
        (F(9, 10), 3, 10, -7),
        (F(31, 34), 11, 48, -36),
        (F(14, 15), 391, 2493, -2014),
        (F(2841, 3016), 22232, 163248, -134765),
        (F(859, 908), 356, 2742, -2279),
        (F(23, 24), 3, 24, -20),
        (F(2211487, 2274732), 86152, 1447460, -1311509),
        (F(39, 40), 2, 15, -12),
        (F(41, 42), 3, 40, -35),
    ]
    assert F(7, 9) < SIGMA_CUT < bounds[1][0]
    assert [v[0] for v in bounds] == sorted(v[0] for v in bounds)
    assert bounds[-1][0] < F(59, 60)
    maxima = []
    for lo, num, slope, constant in bounds:
        assert slope > 0 and slope * lo + constant > 0
        maxima.append(num / (slope * lo + constant))
    # Final Table 1 family, n >= 6: at the lower endpoint sigma =
    # 1-1/(2n(n-1)), its maximum is 3/(n-1) <= 3/5.
    assert 1 - F(1, 2*6*5) == F(59, 60)
    maxima.append(F(3, 5))
    assert max(maxima) < DENSITY_CAP < 1 / (F(1, 2) + F(1, 200))
    return max(maxima)


def check_fourth_moment():
    # Table 2 breakpoints, with its final retained row cut at sigma=.79.
    edges = [
        rational(F(1, 2)), rational(F(2, 3)), rational(F(7, 10)),
        radical_endpoint(539, -1, 42121, 460), rational(F(165, 226)),
        radical_endpoint(5831, 1, 60001, 8240), rational(F(42, 55)),
        rational(F(97, 127)), rational(F(79, 103)), rational(F(33, 43)),
        rational(F(84, 109)), radical_endpoint(1273, -1, 128689, 1184),
        rational(SIGMA_CUT),
    ]
    # Each row bounds (1-sigma)A*(sigma) by (a+b*sigma)/(c+d*sigma).
    rows = [
        (10, -11, 2, -1), (18, -19, 4, -2), (90, -95, 6, 10),
        (90, -88, 15, 2), (457, -546, 122, -116), (90, -95, 6, 10),
        (18, -19, -66, 90), (54, -57, -4, 16), (18, -19, -54, 74),
        (90, -95, -6, 26), (18, -19, -18, 27), (40, -36, -5, 20),
    ]
    assert len(edges) == len(rows) + 1
    tight = []
    for i, (a, b, c, d) in enumerate(rows):
        lo, hi = edges[i][0], edges[i+1][1]
        assert edges[i][1] < edges[i+1][0]
        assert min(c+d*lo, c+d*hi) > 0
        # Enclose the full row and check max_s (4s-3 + (a+bs)/(2(c+ds))).
        # Equivalently the following quadratic has nonnegative minimum.
        def margin(sigma):
            return 2*(c+d*sigma)*(TARGET+3-4*sigma) - (a+b*sigma)

        vertex = (2*d*(TARGET+3) - 8*c - b) / (16*d)
        points = (lo, hi, vertex) if lo < vertex < hi else (lo, hi)
        assert min(margin(p) for p in points) >= 0
        tight.extend(p for p in points if margin(p) == 0)
    assert set(tight) == {F(7, 10)}
    # The eta perturbation in mu_4 is eta*(1-sigma)*A*. The article gives
    # A* <= 3A and A <= 30/13, hence 7*eta bounds this perturbation.
    assert 3 * F(30, 13) < 7
    # The separate sigma <= 1/2 term following Theorem 1.3 contributes 1-theta.
    assert F(1, 2) + F(1, 200) < TARGET
    return len(rows)


if __name__ == "__main__":
    print("Table 1 high-sigma cap:", check_density_filter())
    print("Table 2 rows checked:", check_fourth_moment())
    print("Endpoint exponent:", TARGET, "with equality at sigma = 7/10")

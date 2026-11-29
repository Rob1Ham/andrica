"""Exact enclosure of the B1_28 signed-excess cap for a full semiprime wedge.

Run python3 -B research/scratch/b1_28_packed_rectangles.py. Use v=x+y and
x=1/6+u*(v/2-1/6) on 1/3 <= v <= U and 0 <= u <= 1. With e at exponent w,
the maximal total exponent v+w is the best of the two Robert--Sargos orientations
for each single factor or its complement. The three fixed subsum exponents are
x, y and v. This calculator concerns the resulting sieve bound on full regions.
"""

from fractions import Fraction


def total_bounds(lo, hi, scale):
    """Enclose 6*scale times the best total exponent for r in [lo,hi]/scale."""
    # f(r)=min((1+r)/2, (3/2-r)/2), g(r)=min(1-r, 1/2+r/3).
    f_lo = min(3 * (scale + lo), 9 * scale // 2 - 3 * hi)
    f_hi = min(3 * (scale + hi), 9 * scale // 2 - 3 * lo)
    g_lo = min(6 * (scale - hi), 3 * scale + 2 * lo)
    g_hi = min(6 * (scale - lo), 3 * scale + 2 * hi)
    return max(f_lo, g_lo), max(f_hi, g_hi)


def certify(upper, n=256):
    a, b = upper.numerator, upper.denominator
    assert Fraction(1, 3) < upper <= Fraction(1, 2)
    # Common exact denominator for v,x,y at every corner.
    denom_v = 3 * b * n
    scale = 6 * n * denom_v
    fixed = 10**10
    lower_sum = upper_sum = reference_lower = reference_upper = 0
    for i in range(n):
        left = b * n + (3 * a - b) * i
        right = left + (3 * a - b)
        vl, vh = left * 6 * n, right * 6 * n
        tv_min, tv_max = total_bounds(vl, vh, scale)
        for j in range(n):
            # x increases in both coordinates; y increases in v and decreases in u.
            xl = denom_v * n + (3 * left - denom_v) * j
            xh = denom_v * n + (3 * right - denom_v) * (j + 1)
            yl = vl - (denom_v * n + (3 * left - denom_v) * (j + 1))
            yh = vh - (denom_v * n + (3 * right - denom_v) * j)
            tx_min, tx_max = total_bounds(xl, xh, scale)
            ty_min, ty_max = total_bounds(yl, yh, scale)
            level_min = max(tx_min, ty_min, tv_min) - 6 * vh
            level_max = max(tx_max, ty_max, tv_max) - 6 * vl
            assert level_min > 0 and 12 * (scale - vh) >= level_max
            # Integrand = (v/2-1/6) [2(1-v)/level - 1] / (xy).
            numer = scale * (3 * vl - scale) * (12 * (scale - vh) - level_max)
            denom = 6 * level_max * xh * yh
            lower_sum += fixed * numer // denom
            numer = scale * (3 * vh - scale) * (12 * (scale - vl) - level_min)
            denom = 6 * level_min * xl * yl
            upper_sum -= (-fixed * numer) // denom
            # The uncentered observed capacity is the signed cap plus this
            # reference integral, whose integrand is (v/2-1/6)/(xy).
            reference_lower += fixed * scale * (3 * vl - scale) // (6 * xh * yh)
            reference_upper -= (-fixed * scale * (3 * vh - scale)) // (6 * xl * yl)
    area = (upper - Fraction(1, 3)) / (n*n*fixed)
    return (lower_sum * area, upper_sum * area), (reference_lower * area, reference_upper * area)


def outward_millionths(bounds):
    lo, hi = bounds
    decimals = 10**6
    return (lo.numerator * decimals // lo.denominator,
            -(-hi.numerator * decimals // hi.denominator))


if __name__ == "__main__":
    for upper in (Fraction(41,100), Fraction(42,100), Fraction(46,100), Fraction(1,2)):
        grid = 512 if upper == Fraction(1,2) else 256
        (lo, hi), (ref_lo, ref_hi) = certify(upper, grid)
        print(f"U={upper}, n={grid}, signed, reference and raw bounds in millionths:",
              outward_millionths((lo, hi)), outward_millionths((ref_lo, ref_hi)),
              outward_millionths((lo + ref_lo, hi + ref_hi)), flush=True)
        if upper == Fraction(41,100):
            assert hi < Fraction(197,1000)
        if upper == Fraction(42,100):
            assert lo > Fraction(197,1000)
        if upper == Fraction(1,2):
            assert Fraction(197,1000) < lo < hi < Fraction(835,1000)
            assert hi + ref_hi < Fraction(983,1000)

"""One-sided certificates for the pooled Richert sieve and least-prime subtraction."""
from fractions import Fraction as F

from b1_23_richert_bounds import A, B, D, LAMBDA, LEFT, RIGHT, log_bounds
from b1_23_richert_bounds import reciprocal_exp_gamma_bounds


def affine_integral_upper(x, y, u, v, c, slope):
    """Upper bound on the integral of 2(u+vt)/(t(c+slope*t)) from x to y."""
    factors = ((u/c, y/x), (v/slope-u/c, (c+slope*y)/(c+slope*x)))
    return 2*sum(k*log_bounds(r)[int(k >= 0)] for k, r in factors)


def least_prime_credit_lower(x, y, ramp, steps=1024):
    """Lower right rectangles for a product of nonnegative decreasing functions."""
    step = (y-x)/steps
    total = F(0)
    for i in range(1, steps+1):
        t = x+i*step
        h = 4*log_bounds((1-3*t)/(2*t))[0]/(t*(1-t))
        discount = (A-t)/(A-B) if ramp else 1
        total += step*max(0, h)*discount
    return total


def main():
    slabs = (
        (D, F(1, 4), F(1, 2), F(-1, 2)),
        (F(1, 4), F(3, 10), F(3, 4), F(-3, 2)),
        (F(3, 10), F(3, 8), F(1, 2), F(-2, 3)),
        (F(3, 8), A, F(1), F(-2)),
    )
    shell = F(0)
    for x, y, c, slope in slabs:
        assert 0 < c+slope*y <= c+slope*x < 3*D
        # The Robert–Sargos exponent constraints are affine on each piece.
        # Lowering the level makes both weak endpoint inequalities strict.
        for t in (x, y):
            level = c+slope*t
            beta = t+level
            distinguished = t if y <= F(3, 10) else level
            assert 2*beta-1 <= distinguished <= F(3, 2)-2*beta
            assert beta < F(3, 4)
        shell += affine_integral_upper(x, y, F(1), -1/A, c, slope)
    small = affine_integral_upper(B, LEFT, -B/(A-B), 1/(A-B), F(1, 2), F(-1, 2))
    high = 128*(F(1, 2)-RIGHT)
    exp_lo, exp_hi = reciprocal_exp_gamma_bounds()
    rough_lo = F(39, 40)*exp_lo/D
    middle_lo = rough_lo-shell/LAMBDA-small-high
    narrow_left, narrow_right = F(1, 5), F(999, 2000)
    extra_small = affine_integral_upper(LEFT, narrow_left, -B/(A-B), 1/(A-B),
                                        F(1, 2), F(-1, 2))
    # Replace the entire previous upper-end charge by the new upper-end cap.
    narrow_lo = middle_lo + high - extra_small - 128*(F(1, 2)-narrow_right)
    assert narrow_lo > F('.0762') and narrow_right+F(2, 5000) < F(1, 2)
    credit = (least_prime_credit_lower(D, LEFT, False)
              + least_prime_credit_lower(LEFT, F(1, 5), True))
    upper = F(41, 40)*exp_hi/D-credit
    assert shell < F('2.25037148') and small < F('.01218945')
    assert middle_lo > F('.2417') and upper < F('3.438')
    assert upper-4*F('.803') < F('.23') and upper-4*F('.8') < F('.24')
    assert F(2)*A+B > 1 and (1-3*B)/(A-B) < 2
    for label, value in (
        ('rough lower', rough_lo), ('shell upper before division', shell),
        ('small weighted upper', small), ('high weighted upper', high),
        ('middle lower', middle_lo), ('narrow lower', narrow_lo),
        ('least-prime credit lower', credit),
        ('prime plus middle upper', upper),
        ('signed upper at density .803', upper-4*F('.803')),
    ):
        print(f'{label}: {float(value):.12f}')


if __name__ == '__main__':
    main()

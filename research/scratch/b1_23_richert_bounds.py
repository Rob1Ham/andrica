"""One-sided rational certificates for the B1_23 weighted Richert estimates."""
from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import factorial, isqrt

D = F(117, 800)
A = F(117, 274)
B = F(8307, 54800)
LAMBDA = F(645, 1000)
LEFT = F(1, 6)
RIGHT = F(499999, 1000000)


def log_bounds(x):
    """ln(n/d) from correctly rounded Decimal logs of exact integers."""
    x = F(x)
    assert x > 0
    with localcontext() as ctx:
        ctx.prec = 60
        n = Decimal(x.numerator).ln()
        d = Decimal(x.denominator).ln()
        nlo, nhi = (F(n.next_minus()), F(n.next_plus())) if n else (F(0), F(0))
        dlo, dhi = (F(d.next_minus()), F(d.next_plus())) if d else (F(0), F(0))
        return nlo-dhi, nhi-dlo


def ramp_integral(h, lo, hi):
    """Bounds on the integral of (t-B)/((A-B)t(h-t)) on [lo,hi]."""
    assert B <= lo <= hi <= A < h
    l0, l1 = log_bounds(hi / lo)
    r0, r1 = log_bounds((h-lo) / (h-hi))
    slope = B/h
    return ((-slope*l1 + (1-slope)*r0)/(A-B),
            (-slope*l0 + (1-slope)*r1)/(A-B))


def reciprocal_exp_gamma_bounds():
    # H_n - log(n+1) < gamma < H_n - log(n). Enclose the harmonic sum.
    n, scale = 20_000, 10**12
    harmonic_hi = F(sum((scale+i-1)//i for i in range(1, n+1)), scale)
    harmonic_lo = F(sum(scale//i for i in range(1, n+1)), scale)
    gamma_lo = harmonic_lo - log_bounds(n+1)[1]
    gamma_hi = harmonic_hi - log_bounds(n)[0]
    assert 0 < gamma_lo < gamma_hi < 1
    return (sum((-gamma_hi)**j / factorial(j) for j in range(14)),
            sum((-gamma_lo)**j / factorial(j) for j in range(15)))


def check_parity_example():
    """At this genuine start parity deletion meets both endpoint debits exactly."""
    def prime(n):
        return n > 1 and all(n % k for k in range(2, isqrt(n)+1))

    p = 2003
    h = 1+isqrt(4*p)
    assert all(prime(n) for n in (p, 2011, 43, 47))
    assert p < 2011 <= p+h and p < 43*47 <= p+h
    lp_lo, lp_hi = log_bounds(p)
    assert log_bounds(3)[1] < B*lp_lo and LEFT*lp_hi < log_bounds(4)[0]
    assert log_bounds(44)[1] < RIGHT*lp_lo and isqrt(p+h) == 45 and not prime(45)
    assert A*lp_hi < log_bounds(43)[0] and log_bounds(43)[1] < RIGHT*lp_lo
    assert lp_lo/h > F('.019677')
    print('parity example: p=2003, H=', h, 'retained semiprime', 43*47,
          'removed prime', 2011)


def verify():
    assert B == A*(1-LAMBDA) and D < B < LEFT < A < RIGHT < F(1,2)
    u = F(137, 100)
    integral_hi = u*log_bounds(4/u)[1] - (u-1)*log_bounds(3/(u-1))[0]
    bracket_lo = (log_bounds(3)[0] - F('.015')
                  - F('1.0006')*(integral_hi+F('.0008'))/LAMBDA)
    assert bracket_lo > 0
    net_lo = F('3.58')/4*bracket_lo - F('.0004')/LAMBDA
    assert net_lo > 0
    exp_lo, exp_hi = reciprocal_exp_gamma_bounds()
    full_lo = exp_lo*net_lo/D
    ri_rough_hi = F(41,40)*exp_hi/D
    assert ri_rough_hi < F(4)*F('.984')
    small_hi = 2*ramp_integral(F(1,2), B, LEFT)[1]
    large_hi = 128*(F(1,2)-RIGHT)
    middle_lo = full_lo-small_hi-large_hi
    assert full_lo > F('.019676') and small_hi < F('.01510030')
    assert large_hi == F('.000128') and middle_lo > F('.004447')
    raw_mean = log_bounds((1-B)/B)
    full_ramp = ramp_integral(F(1), B, A)
    upper_half = log_bounds((1-A)/A)
    full_mean = (full_ramp[0]+upper_half[0], full_ramp[1]+upper_half[1])
    middle_ramp = ramp_integral(F(1), LEFT, A)
    middle_flat = log_bounds(RIGHT*(1-A)/(A*(1-RIGHT)))
    middle_mean = (middle_ramp[0]+middle_flat[0], middle_ramp[1]+middle_flat[1])
    g_lower = F(1,2)-B-F(1,4)*log_bounds(1/(4*B))[1]
    assert g_lower > 0 and 1/g_lower < F('4.478')
    for name, value in (
            ('total weighted lower', full_lo), ('small-factor upper', small_hi),
            ('large-factor upper', large_hi), ('middle weighted lower', middle_lo),
            ('elementary rough upper coefficient', 1/g_lower),
            ('product-sieve rough upper certificate', ri_rough_hi)):
        print(name, format(float(value), '.12f'))
    for name, (lo, hi) in (
            ('raw mean', raw_mean), ('full weighted mean', full_mean),
            ('middle weighted mean', middle_mean)):
        assert 0 <= hi-lo < F(1,10**52)
        print(name, format(float(lo), '.12f'))


if __name__ == '__main__':
    verify()
    check_parity_example()

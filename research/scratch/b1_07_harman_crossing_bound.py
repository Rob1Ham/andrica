"""Check constants and the box-2 one-prime crossing majorant, using Python 3."""
from fractions import Fraction as F
from functools import cache
from math import isqrt, log


BASE = F(37, 75)
RAISED = F(499, 1000)
Q_MAX, R_MAX = F(3, 25), F(7, 25)


def log_bounds(x):
    z = (x - 1) / (x + 1)
    assert 0 < z < 1
    terms = 12
    subtotal = 2 * sum(z**(2*k+1)/(2*k+1) for k in range(terms))
    return subtotal, subtotal + 2*z**(2*terms+1)/((2*terms+1)*(1-z*z))


def constant_bounds(eta):
    c, b = eta - R_MAX, Q_MAX
    return tuple(2*(v/c+1/b-2/c) for v in log_bounds(b/(c-b)))


def sieve(n):
    flags = bytearray(b"\x01")*(n+1)
    flags[:2] = b"\x00\x00"
    for t in range(2, isqrt(n)+1):
        if flags[t]:
            flags[t*t::t] = bytes((n-t*t)//t+1)
    return [i for i, v in enumerate(flags) if v]


def next_prime(x, primes):
    k = x+1 if x % 2 == 0 else x+2
    while True:
        for t in primes:
            if t*t > k:
                return k
            if k % t == 0:
                break
        else:
            raise ValueError("prime table too short")
        k += 2


def floor_power(p, a):
    target = p**a.numerator
    lo, hi = 1, isqrt(p)+1
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**a.denominator <= target:
            lo = mid
        else:
            hi = mid
    return lo


@cache
def mobius_divisors(primes):
    terms = [(1, 1)]
    for t in primes:
        terms += [(e*t, -sign) for e, sign in terms]
    return terms


def tally(p, eta, primes):
    h, d = isqrt(4*p)+1, floor_power(p, eta)
    q_lo, q_hi = floor_power(p, F(2, 25)), floor_power(p, Q_MAX)
    r_lo, r_hi = floor_power(p, F(1, 5)), floor_power(p, R_MAX)
    # All p are prime, and every box exponent is strictly between zero and one.
    medium = [r for r in primes if r_lo < r <= r_hi]
    total, bound = 0, 0
    for i, q in enumerate(primes):
        if q > q_hi:
            break
        if q <= q_lo:
            continue
        for j, t in enumerate(primes[:i]):
            if q*t*r_hi <= d:
                continue
            divisors = mobius_divisors(tuple(primes[:j]))
            def rough(m):
                return sum(sign*((p+h)//(m*e)-p//(m*e)) for e, sign in divisors)
            candidates = rough(q*t)
            actual = sum(rough(q*t*r) for r in medium if q*t*r > d)
            assert actual <= 2*candidates, (p, q, t)
            total += actual
            bound += 2*candidates
    return total, bound, total*log(p)/h


def main():
    # For the original cutoff the crossing wedge in the (u,v) plane is triangular.
    c = BASE-R_MAX
    triangle_area = (Q_MAX-c/2)**2
    least_denominator = (c/2)*(BASE-2*Q_MAX)*(1-Q_MAX-R_MAX)
    wedge_upper = triangle_area/least_denominator
    safe_lower = F(1013000693, 10**9)-wedge_upper
    assert wedge_upper == F(5, 456) and safe_lower > F(1002, 1000)
    print(f"wedge <= {wedge_upper}, safe mass >= {float(safe_lower):.11f}")
    for eta, cap in ((BASE, F(273, 1000)), (RAISED, F(159, 1000)), (F(49999, 100000), F(143, 1000))):
        lower, upper = constant_bounds(eta)
        assert upper < cap and upper-lower < F(1, 10**15)
        print(f"eta={eta}  C={float(lower):.11f}  certified below {cap}")
    primes = sieve(1_001_000)
    starts = [7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733]
    for e in range(8, 13):
        x = 10**e
        starts.extend(next_prime(x+j*isqrt(x), primes) for j in (0, 32, 64))
    for eta in (BASE, RAISED):
        for p in starts:
            value, bound, score = tally(p, eta, primes)
            print(f"{eta} {p} {value} {bound} {score:.8f}")


if __name__ == "__main__":
    main()

"""Verify the stopped Buchstab identity, its seeded form, and the shrinking margins."""

from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, prod

from b1_23_richert_gate import primes_to


@lru_cache(maxsize=None)
def divisors_with_primes(value):
    n = value
    primes = []
    factor = 2
    while factor * factor <= n:
        if n % factor == 0:
            primes.append(factor)
            while n % factor == 0:
                n //= factor
        factor += 1
    if n > 1:
        primes.append(n)
    return tuple(primes)


def rough(n, cutoff):
    return all(q >= cutoff for q in divisors_with_primes(n))


def stopped(n, seed, bottom, top, cap):
    """For fixed shell label n with seed|n, enumerate the collapsed squarefree nodes."""
    choices = [q for q in divisors_with_primes(n // seed) if bottom <= q < top]
    total = stopped_count = 0
    for mask in range(1 << len(choices)):
        factors = [q for i, q in enumerate(choices) if mask & (1 << i)]
        modulus = seed * prod(factors)
        if modulus >= cap and modulus // min(factors) >= cap:
            continue
        crossed = modulus >= cap
        if crossed:
            assert modulus < cap * top
            stopped_count += 1
        cutoff = min(factors) if crossed else bottom
        # Repeated factors are retained in n // modulus, including an equal smallest prime.
        total += (-1) ** len(factors) * rough(n // modulus, cutoff)
    return total, stopped_count


def check_identity():
    bottom, top, cap = 3, 11, 31
    seeds = [q for q in primes_to(cap - 1) if q >= top]
    nodes = planted = paired = stopped_nodes = 0
    for n in range(2, 25001):
        for seed in (1, *seeds):
            if n % seed:
                continue
            total, crossed = stopped(n, seed, bottom, top, cap)
            assert total == rough(n // seed, top)
            nodes += 1
            stopped_nodes += crossed
            if seed == 1:
                continue
            planted += 1
            small = [q for q in divisors_with_primes(n // seed) if top <= q < seed]
            correction = sum(rough(n // (seed*q), q) for q in small)
            assert total - correction == rough(n // seed, seed)
            paired += len(small)
    assert planted > 0 and stopped_nodes > 0 and paired > 0
    # At a Bonferroni leaf the next nonnegative sum bounds the signed error.
    for k, u in product(range(40), range(12)):
        partial = sum((-1)**i * comb(k, i) for i in range(u + 1))
        assert abs(partial - (k == 0)) <= comb(k, u + 1)
    print("shell and seed tests", nodes, "seeded", planted, "stopped nodes", stopped_nodes,
          "paired corrections", paired)


def check_margins():
    F = Fraction
    # With all inequalities affine, endpoints suffice for every intermediate choice.
    for mu in (F(1, 100000), F(1, 20000), F(1, 10000)):
        for beta, s in product((F(3,5), F(3,5)+mu/20), (F(1,5)+mu,F(3,10)-mu)):
            rho = mu / 1000
            exponents = ((2*beta-1-s)/4+rho, (2*beta-F(3,2)+s)/4+3*rho/4,
                         beta-F(1,2)-s/2+rho, beta-F(3,4)+rho/2)
            assert max(exponents) < -mu/5
        low, high = F(1,5)+mu, F(3,10)-mu
        for beta in (F(3,5), F(3,5)+mu/20):
            for exponent in (F(3,10)+4*mu, F(2,5)-6*mu):
                assert low < beta-exponent < high
            for exponent in (F(1,5)+10*mu,F(3,10)-4*mu):
                assert low < exponent < high
            for exponent in (F(3,10)+4*mu,F(2,5)-40*mu):
                assert low < beta-exponent < high
    print("bilinear margins, stopped and paired products verified at the vertices")


def check_row_model():
    # One missing terminal unit is redistributed among prime indices exceeding the
    # divisor level. All modeled subintervals use the same constant row densities.
    primes = [q for q in primes_to(3000) if q > 10]
    harmonic = sum(Fraction(1, q) for q in primes)
    shifts = {q: 1 / (q*harmonic) for q in primes}
    shifts[1] = -1
    for d in range(1, 11):
        assert sum(v for j, v in shifts.items() if j % d == 0) == 0
    coprime_product = 1 - sum(shift**2 for q, shift in shifts.items() if q > 1)
    assert coprime_product > Fraction(9,10)
    print("all ten modeled divisor sums zero, proper coprime product", float(coprime_product))


if __name__ == "__main__":
    check_identity()
    check_margins()
    check_row_model()

"""Check triple and four-prime budgets for the two B1_38 transfer families."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import isqrt, prod

from b1_31_visible_cofactor_rows import LARGE, RECORDS, S, lg, power, segment


def coefficient(kappa, top):
    delta = top - kappa
    assert 0 < 2*delta < kappa and 3*delta < Fraction(1, 2)
    prime_upper = 2*(1-3*delta)/(Fraction(1, 2)-3*delta)
    triple_charge = kappa*(kappa-delta)*(kappa-2*delta)
    return prime_upper * delta**3 / (2*triple_charge)


def finite_budget(p, delta, charge):
    h = 1 + isqrt(4*p)
    maximum_factor = power(p, delta.numerator, delta.denominator)
    bound_lo = bound_hi = covered = 0
    for n, factors in enumerate(segment(p, h), p+1):
        assert prod(factors) == n
        if len(factors) != 4:
            continue
        for r in set(factors):
            others = list(factors)
            others.remove(r)
            if max(others) > maximum_factor or len(set(others)) != 3:
                continue
            covered += 1
            logs = [lg(q) for q in others] + [lg(r)]
            bound_lo += prod(logs)
            bound_hi += prod(v+1 for v in logs)
    denom_lo = h*S*lg(p)**3
    denom_hi = h*S*(lg(p)+1)**3
    lower = 3*Fraction(bound_lo, denom_hi)/charge
    upper = 3*Fraction(bound_hi, denom_lo)/charge
    assert lower <= upper and upper-lower < Fraction(1, 10**14)
    return covered, lower, upper


def four_factor_coefficient(kappa, top):
    delta = top-kappa
    assert 0 < delta/2 < kappa and 2*delta < Fraction(1, 2)
    prime_upper = 2*(1-2*delta)/(Fraction(1, 2)-2*delta)
    # All pair sums are at most delta. Select the largest exponent to obtain
    # the four-coordinate volume (delta/2)^4 + 4*integral_0^(delta/2) t^3 dt.
    volume = 2*(delta/2)**4
    return prime_upper*volume/(kappa**3*(kappa-delta/2))


def cross_pattern_witness():
    p = LARGE
    width = 1+isqrt(4*p)
    cutoff = power(p, 17, 100)
    primes = (3, 17, 19, 23)
    step = 4
    assert min(q*s for q, s in combinations(primes, 2)) > cutoff
    tops = [prod(qs) for qs in combinations(primes, 3)] + [prod(primes)]
    amounts = [step]*4 + [-step]
    bins = {}
    for size in range(5):
        for subset in combinations(primes, size):
            d = prod(subset)
            base = (size-1)*(-1)**size
            from_tops = sum(a*base for a, top in zip(amounts, tops) if top%d == 0)
            assert from_tops == step*(size-1)*(3-size)*(-1)**size
            bins[d] = from_tops
    assert all(sum(value for d, value in bins.items() if d%k == 0) == 0
               for k in range(1, cutoff+1))
    assert all(bins[prod(qs)] == 0 for qs in combinations(primes, 3))
    assert bins[1] == bins[prod(primes)] == -12
    partners = {d: [] for d, value in bins.items() if value}
    for n, ff in enumerate(segment(p, width), p+1):
        for r in set(ff):
            d = n//r
            if d in partners:
                assert r > width
                partners[d].append(r)
    changed = [r for labels in partners.values() for r in labels]
    assert len(changed) == len(set(changed))
    for d, labels in partners.items():
        assert 2*abs(bins[d])*S <= sum(lg(r) for r in labels)
    print('Signed pattern witness: cutoff, terminal loss, four-factor bin, partner labels',
          cutoff, -bins[1], prod(primes), partners[prod(primes)])


if __name__ == '__main__':
    kappa, top = Fraction(41, 100), Fraction(1, 2)
    delta = top-kappa
    charge = kappa*(kappa-delta)*(kappa-2*delta)
    value = coefficient(kappa, top)
    assert value < Fraction(77, 1000)
    print('Uniform asymptotic upper coefficient', value, float(value))
    constrained = coefficient(kappa, Fraction(9, 19))
    print('At the smaller top exponent 9/19', constrained, float(constrained))
    # Ordered distinct triples satisfy the elementary symmetric lower bound,
    # also when exponents differ. Equal exponents can represent different primes.
    tested = 0
    for size in range(5, 10):
        for heights in combinations_with_replacement(range(3, 10), size):
            if sum(heights)-max(heights) <= 41 or sum(heights) > 50:
                continue
            e3 = sum(prod(triple) for triple in combinations(heights, 3))
            assert 6*e3 >= 41*(41-9)*(41-18)
            tested += 1
    assert tested > 0
    print('Admissible rational exponent multisets checked', tested)
    for p in (*RECORDS, LARGE):
        covered, low, high = finite_budget(p, delta, charge)
        assert high < Fraction(77, 1000) or low > Fraction(77, 1000)
        print(p, 'eligible triple incidences', covered, 'empirical deletion cap/H',
              f'{float(low):.7f}', 'exceeds .077', low > Fraction(77, 1000), flush=True)
    quartic = four_factor_coefficient(kappa, top)
    assert quartic < Fraction(17, 10000)
    print('Four-prime upper coefficient', quartic, float(quartic))
    cross_pattern_witness()

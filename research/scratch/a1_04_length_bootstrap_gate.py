"""Check the length bootstrap and square-to-nonsquare comparison for I_+.

All energies printed or compared are I/T. Single-frequency integrals use the
outward rational sine/cosine enclosures of a1_03_tent_gate. Frequencies with
the same integer product are combined before any integration.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt

from a1_03_tent_gate import PI, RECORDS, ZERO, add, exp_band, log_int, scale, sin_kernel


UNIT = (1,0)
widths = []


def product_coefficients(left,right):
    coefficients = {}
    for m,(a,b) in left.items():
        for n,(c,d) in right.items():
            x,y = coefficients.get(m*n,(0,0))
            coefficients[m*n] = (x+a*c-b*d,y+a*d+b*c)
    return {k:v for k,v in coefficients.items() if v!=(0,0)}


def ones(labels):
    return dict.fromkeys(labels,UNIT)


@lru_cache(None)
def integrated_phase(t,ratio):
    assert ratio >= 1
    u = add(log_int(ratio.numerator),scale(log_int(ratio.denominator),-1))
    return sin_kernel(scale(u,t))


def energy(coefficients,t):
    labels = sorted(coefficients)
    value = ZERO
    for i,k in enumerate(labels):
        a,b = coefficients[k]
        value = add(value,(a*a+b*b,a*a+b*b))
        for l in labels[:i]:
            c,d = coefficients[l]
            cosine,sine = integrated_phase(t,F(k,l))
            # Re[(a+ib)(c-id) exp(-it log(k/l))].
            value = add(value,add(scale(cosine,2*(a*c+b*d)),scale(sine,2*(b*c-a*d))))
    widths.append(value[1]-value[0])
    assert 0 <= value[0] <= value[1]
    return value


def near_count(weights,t):
    """Absolute near-pair majorant with nonnegative integer weights."""
    lo,hi = exp_band(t)
    ans = 0
    for k,a in weights.items():
        for l,b in weights.items():
            p,q = max(k,l),min(k,l)
            assert (p <= q*lo) == (p <= q*hi)
            ans += a*b*(p <= q*lo)
    return ans


def counts(left,right):
    out = Counter()
    for m,a in left.items():
        for n,b in right.items():
            out[m*n] += a*b
    return out


def tau(k):
    return sum((1 if d*d==k else 2) for d in range(1,isqrt(k)+1) if k%d==0)


def display(value):
    return f'{float((value[0]+value[1])/2):.12f}'


def cutoff_gate():
    M = (7,14)
    left = ones(M)
    w4 = counts(dict.fromkeys(M,1),dict.fromkeys(range(1,5),1))
    w5 = counts(dict.fromkeys(M,1),dict.fromkeys(range(1,6),1))
    failures = []
    for t in range(15,24):
        old = energy(product_coefficients(left,ones(range(1,5))),t)
        new = energy(product_coefficients(left,ones(range(1,6))),t)
        if new[1] < old[0]:
            failures.append(t)
        else:
            assert old[1] <= new[0]
        j4,j5 = near_count(w4,t),near_count(w5,t)
        assert j4 <= j5 and old[1] <= 13*j4 and j5 <= PI[0]**2*new[0]
        if t == 19:
            assert new[1] < old[0] and isqrt(5)**2 == 4
            print('square witness M, T, I4/T, I5/T, J4, J5',
                  M,t,display(old),display(new),j4,j5)
    print('T=15..23, 4 to 5: failed raw monotonicity at',failures,
          '; count and fixed-factor failures 0/9')


def run_case(M,t,n,weighted):
    assert n >= 1 and len(set(M)) == len(M) and all(1 <= m <= t for m in M)
    outer = ((1,0),(-1,0),(F(3,5),F(4,5)),(0,-1))
    inner = ((1,0),(0,1),(F(-1,2),0),(F(3,5),F(-4,5)))
    a = {m:(outer[i%len(outer)] if weighted else UNIT) for i,m in enumerate(M)}
    b = {k:(inner[(k-1)%len(inner)] if weighted else UNIT) for k in range(1,n+1)}
    assert all(x*x+y*y<=1 for x,y in (*a.values(),*b.values()))
    mu = counts(dict.fromkeys(b,1),dict.fromkeys(b,1))
    divisors = {k:tau(k) for k in range(1,n*n+1)}
    D = max(divisors.values())
    beta = product_coefficients(b,b)
    for k,d in divisors.items():
        x,y = beta.get(k,(0,0))
        assert x*x+y*y <= mu[k]**2 and mu[k] <= d <= D

    weighted_square = product_coefficients(a,beta)
    majorant = counts(dict.fromkeys(M,1),mu)
    unit_square = counts(dict.fromkeys(M,1),dict.fromkeys(range(1,n*n+1),1))
    for k,number in unit_square.items():
        x,y = weighted_square.get(k,(0,0))
        assert x*x+y*y <= majorant[k]**2 and majorant[k] <= D*number
    j_mu,j_unit = near_count(majorant,t),near_count(unit_square,t)
    unit_energy = energy({k:(v,0) for k,v in unit_square.items()},t)
    sparse_energy = energy(a,t)
    short_energy = energy(product_coefficients(a,b),t)
    fourth = energy(weighted_square,t)
    # Cauchy-Schwarz on |A| and |A||B|². Constant B gives equality.
    if n == 1 or not M:
        assert sparse_energy == short_energy == fourth
    else:
        assert short_energy[1]**2 <= sparse_energy[0]*fourth[0]
    # Forward comparison with the multiplicity majorant, reverse on all ones.
    assert fourth[1] <= 13*j_mu and j_mu <= D**2*j_unit
    assert j_unit <= PI[0]**2*unit_energy[0]
    # Mean-value theorem at length floor(T): (T+20 floor(T)) R <= 21RT.
    assert sparse_energy[1] <= 21*len(M)
    assert short_energy[1]**2 <= 21*len(M)*13*PI[0]**2*D**2*unit_energy[0]
    return (short_energy,sparse_energy,fourth,unit_energy),D,j_mu,j_unit


def main():
    cutoff_gate()
    cases = [((),1,(1,2)),((1,),3,(1,2,3)),((7,14),19,(2,3,4)),
             ((1,3,8),16,(2,3)),((2,7,23),32,(2,3)),(RECORDS,2010733,(2,))]
    total = equal = divisor_checks = 0
    for M,t,lengths in cases:
        for n in lengths:
            for weighted in (False,True):
                rates,D,j_mu,j_unit = run_case(M,t,n,weighted)
                total += 1
                equal += int(n==1 or not M)
                divisor_checks += n*n
                if (M==(7,14) and n==3) or M==RECORDS:
                    print('M, T, n, weighted',M,t,n,weighted,
                          'I_short/T, I_M/T, I_fourth/T, I_unit_square/T',
                          *(display(rate) for rate in rates),'D, J_mu, J_unit',D,j_mu,j_unit)
    assert max(widths) < F(1,10**15)
    print('bootstrap cases / exact Cauchy equalities / divisor-index checks',
          total,equal,divisor_checks,'failures 0; max normalized energy width',float(max(widths)),
          'cached distinct nonzero frequency integrals',integrated_phase.cache_info().currsize)


if __name__ == '__main__':
    main()

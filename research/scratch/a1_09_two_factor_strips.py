"""Rational exponent gates and finite arithmetic controls for the two A1_09 strips."""
from collections import Counter
from fractions import Fraction as F
from math import isqrt

from a1_03_tent_gate import add, log_int, positive_sincos, scale, sq
from b1_31_visible_cofactor_rows import RECORDS, S, lg, power, primes


def exponent_gate():
    # A1_05 supports end at N_A>=A, N_B>=B. Larger N improves the
    # off-diagonal / diagonal ratio. Subpower upper endpoints are put
    # back only after each diagonal square root is taken.
    dense = Counter()
    powers = Counter()
    for tau in map(lambda n: F(n, 1000), range(500, 502)):
        for rho in map(lambda n: F(n, 1000), range(70, 81)):
            assert 3*rho < tau
            for b_int in range(445, 456):
                b = F(b_int, 1000)
                mean_B = tau-b-rho+(b+tau)/1000
                assert mean_B <= -F(13, 1000)
                for a_int in range(510, 521):
                    a = F(a_int, 1000)
                    c = 1-a-b
                    mean_A = tau-a+(a+tau)/1000
                    assert mean_A <= -F(79, 10000) and F(25, 1000) <= c <= F(45, 1000)
                    dense['cases'] += 1
                for a_int in range(445, 456):
                    a = F(a_int, 1000)
                    c = 1-a-b
                    mean_A = tau-a+(a+tau)/1000
                    gain = (c-max(F(0), mean_A)-max(F(0), mean_B))/2
                    assert F(9, 100) <= c <= F(11, 100) and gain >= F(21, 1000)
                    powers['cases'] += 1
    print('exponent grid', dict(dense), dict(powers))
    # Removing either the asymmetric barrier or the sparse third factor
    # gives an explicit positive exponent debit at the balanced midpoint.
    a = b = F(45, 100)
    assert F(1, 2)-a == F(1, 20)
    assert (F(1, 2)-a)/2 == F(1, 40)


def power_terms(n):
    """Two independent exact descriptions of proper prime powers in (n,2n]."""
    xmax = 2*n
    prime_bases = primes(isqrt(xmax))
    direct = {}
    for q in prime_bases:
        v = q*q
        while v <= xmax:
            if v > n:
                assert v not in direct
                direct[v] = q
            v *= q
    by_exponent = {}
    for e in range(2, xmax.bit_length()):
        lo = power(n, 1, e)
        hi = power(xmax, 1, e)
        for q in prime_bases:
            if q > hi:
                break
            if q > lo:
                by_exponent[q**e] = q
    assert direct == by_exponent
    return direct


def arithmetic_gate():
    count = Counter()
    for x in (*RECORDS, 10**30, 10**45, 10**60):
        c = power(x, 1, 10)
        powers = power_terms(c)
        re = []
        for z in (2, 3, 5, 17):
            entries = [q for q in powers.values() if q >= z]
            # In the short-factor branch xi_0 is the rough indicator.
            count['power mass cases'] += 1
            count['empty power supports'] += not entries
            count['weighted power incidences'] += len(entries)
            upper_count = isqrt(2*c)*((2*c).bit_length()-2)
            assert len(entries) <= upper_count
            fixed = sum(lg(q) for q in entries)
            assert fixed+len(entries) <= upper_count*(lg(2*c)+1)
            re.append(len(entries))
        print('proper powers', x, c, re)
    # At the nine records the length N=floor(x^.035) is usually one.
    # Add macroscopic x as factor parameters, enumerating only the short block.
    # A fixed-frequency diagnostic tests actual complex sums, not an onset.
    for x in (*RECORDS, 10**30, 10**60, 10**90):
        n = power(x, 7, 200)
        pts = [q for q in primes(2*n) if q > n]
        assert pts
        for t in (2**30, 2**31, 2**32):
            sin = cos = (F(0), F(0))
            for q in pts:
                s, c = positive_sincos(scale(log_int(q), t))
                sin, cos = add(sin, s), add(cos, c)
            norm2 = add(sq(sin), sq(cos))
            norm2 = scale(norm2, F(1, len(pts)**2))
            assert norm2[1]-norm2[0] < F(1, 10**20)
            threshold = F(9, 16)
            assert norm2[1] <= threshold or norm2[0] > threshold
            count['prime Fourier probes'] += 1
            count['amplitude exceeds .75'] += norm2[0] > threshold
            if x in (10**30, 10**60, 10**90):
                print('prime factor',x,n,len(pts),t,'squared normalized amplitude',float(norm2[0]))
        # Modulating the same prime indices by q^(it*) gives, exactly at t*,
        # the number of those indices. Every tested support fails a .75 cap.
        count['aligned prime supports'] += 1
    print('arithmetic gates', dict(count))


if __name__ == '__main__':
    exponent_gate()
    arithmetic_gate()

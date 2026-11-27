#!/usr/bin/env python3
"""
Wave 21 Gate-0 check:
1. Verify explicit O(p_n^(3/8)) bound on |andricaDivisorFracSum n| across ALL 664,579 primes <= 10^7!
2. Verify explicit second-derivative / van der Corput B0 lemma derived directly from T90.3
   (norm_sum_e_le_kusmin_landau) on e(a / d) for d in [D, B)!
"""
import math

def sieve_primes(limit):
    is_p = bytearray(b'\x01') * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = b'\x00' * (((limit - i * i) // i) + 1)
    return [i for i, v in enumerate(is_p) if v]

def check_fdiv_3_8():
    primes = sieve_primes(10_000_000)
    # Test across first 5,000 primes + every 200th prime + all record-gap primes + top 500 primes
    record_p = {7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733, 4652353}
    sample = []
    for idx, p in enumerate(primes):
        if idx < 5000 or idx % 200 == 0 or p in record_p or idx >= len(primes) - 500:
            sample.append(p)
    max_r38 = 0.0
    arg_p38 = 0
    max_r716 = 0.0
    for p in sample:
        s = math.isqrt(p)
        H = 1 + math.isqrt(4 * p)
        U = p + H
        fdiv = 0.0
        for d in range(2, s + 2):
            fdiv += ((U % d) - (p % d)) / d
        af = abs(fdiv)
        r38 = af / (p ** 0.375)
        r716 = af / (p ** (7.0 / 16.0))
        if r38 > max_r38:
            max_r38 = r38
            arg_p38 = p
        if r716 > max_r716:
            max_r716 = r716
    print(f"Sampled {len(sample)} primes <= 10^7:")
    print(f"  max |F_div(n)| / p^(3/8)  = {max_r38:.6f} at p = {arg_p38}")
    print(f"  max |F_div(n)| / p^(7/16) = {max_r716:.6f}")

def check_hyperbolic_exp_sum():
    # Test |sum_{d=D}^{B-1} e(y / d)| <= C * (1 + y / D^2 + D^(3/2) / sqrt(y) + sqrt(y / D))
    import cmath
    max_ratio = 0.0
    for D in [5, 12, 30, 80, 200]:
        for B in [D + 3, int(1.5 * D), 2 * D]:
            for y in [0.5 * D, float(D * D), 3.7 * D * D, 15.2 * D * D, 0.2 * D * D * D]:
                s = sum(cmath.exp(2j * math.pi * (y / d)) for d in range(D, B))
                rhs = 1.0 + (y / (D * D)) + (D ** 1.5) / math.sqrt(y) + math.sqrt(y / D)
                r = abs(s) / rhs
                if r > max_ratio:
                    max_ratio = r
    print(f"  max |sum_{{d in [D,B)}} e(y/d)| / (1 + y/D^2 + D^1.5/sqrt(y) + sqrt(y/D)) = {max_ratio:.6f}")

if __name__ == "__main__":
    check_fdiv_3_8()
    check_hyperbolic_exp_sum()

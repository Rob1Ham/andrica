#!/usr/bin/env python3
"""Gate-0 check for T106: Division-free IsSquare discriminant primality equivalence & AndricaAt equivalence."""
import math

def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True

def is_sq(x):
    if x < 0:
        return False
    s = math.isqrt(x)
    return s * s == x

# 1. Exhaustive check of prime_iff_forall_not_isSquare_discriminant across ALL A in [8, 450], 1 <= r <= 2*A
viol = 0
checked = 0
for A in range(8, 451):
    k_max = A // 7
    c_max = A // 4 + 2
    for r in range(1, 2 * A + 1):
        m = A * A + r
        if m % 2 == 0 or m % 3 == 0 or m % 5 == 0 or m % 7 == 0:
            continue
        checked += 1
        pr = is_prime(m)
        has_sq = False
        for k in range(1, k_max + 1):
            for c in range(1, c_max + 1):
                disc = (2 * A * k + c) ** 2 - 4 * (k ** 2) * m
                if is_sq(disc):
                    has_sq = True
                    break
            if has_sq:
                break
        if pr != (not has_sq):
            viol += 1
            print(f"VIOL A={A} r={r} m={m} pr={pr} has_sq={has_sq}")

print(f"[Gate-0 T106.2] Exhaustive (A in [8, 450], 1 <= r <= 2A, gcd(m,210)=1): checked={checked}, viol={viol}")
assert viol == 0

# 2. Check full counterexampleInterval n equivalence for all primes 67 <= p <= 100000
viol_andrica = 0
primes_checked = 0
for p in range(67, 100000):
    if not is_prime(p):
        continue
    primes_checked += 1
    s = math.isqrt(p)
    H = 1 + math.isqrt(4 * p)
    U = p + H
    found_witness = False
    for m in range(p + 1, U + 1):
        if m == (s + 1) ** 2:
            continue
        if m % 2 == 0 or m % 3 == 0 or m % 5 == 0 or m % 7 == 0:
            continue
        A = s if m < (s + 1) ** 2 else s + 1
        r = m - A * A
        assert 1 <= r <= 2 * A, f"Out of range: p={p} m={m} A={A} r={r}"
        has_sq = False
        for k in range(1, A // 7 + 1):
            for c in range(1, A // 4 + 2 + 1):
                if is_sq((2 * A * k + c) ** 2 - 4 * k * k * m):
                    has_sq = True
                    break
            if has_sq:
                break
        if not has_sq:
            assert is_prime(m)
            found_witness = True
            break
    if not found_witness:
        viol_andrica += 1

print(f"[Gate-0 T106.4] Primes in [67, 100000] checked = {primes_checked}, Andrica discriminant witness violations = {viol_andrica}")
assert viol_andrica == 0
print("ALL T106 GATE-0 CHECKS PASSED (0 VIOLATIONS)!")

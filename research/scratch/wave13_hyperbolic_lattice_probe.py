#!/usr/bin/env python3
"""
Wave 13 Hyperbolic Lattice & Fractional-Part Cancellation Probe:
Tests:
1. K_frac(p) = sum_{k=2}^D Lambda(k) * (U//k - p//k - H/k) across primes up to 1.36e6
2. Smooth divisor counts & truncated divisor sums sum_{m in I} tau_D(m)
3. Van der Corput / Kuzmin-Landau convexity on {U/d} - {p/d}
"""
import math


def sieve_basic(limit: int):
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0:2] = b"\x00\x00"
    for p in range(2, int(limit**0.5) + 1):
        if is_p[p]:
            is_p[p * p : limit + 1 : p] = b"\x00" * (((limit - p * p) // p) + 1)
    primes = [i for i, v in enumerate(is_p) if v]
    lam = [0.0] * (limit + 1)
    for p in primes:
        lp = math.log(p)
        pk = p
        while pk <= limit:
            lam[pk] = lp
            pk *= p
    return primes, lam


def run_probe():
    primes, lam = sieve_basic(1_360_000)
    record_ps = [113, 1327, 31397, 370261, 492113, 1357201]
    print("=== Fractional-Part Sum K_frac(p) in Symmetric Hyperbola (D = isqrt(U)) ===")
    for p in record_ps:
        H = 1 + math.isqrt(4 * p)
        U = p + H
        D = math.isqrt(U)
        k_frac = sum(
            lam[k] * ((U // k - p // k) - H / k)
            for k in range(2, D + 1)
        )
        # Also unweighted fractional jump sum_{d=2}^D ((U//d - p//d) - H/d)
        d_frac = sum((U // d - p // d) - H / d for d in range(2, D + 1))
        print(
            f"p={p:7d} H={H:4d} p^(1/3)={p**(1/3):6.2f}: "
            f"K_frac={k_frac:+8.3f} ({k_frac/H:+.4f} H), "
            f"D_frac={d_frac:+8.3f} ({d_frac/H:+.4f} H)"
        )


if __name__ == "__main__":
    run_probe()

#!/usr/bin/env python3
"""
Stage II Deep Endgame Experiment (`research/scratch/stage2_deep_endgame.py`):
Tests Gelfond-Schnirelman / shifted-Jacobi orthogonal polynomials on [0, 1] with weight x^p
against the composite-only LCM L_comp(p+1 .. p+H) to check whether archimedean height vs
smooth-interval LCM integrality can force |N_k| < 1 (contradicting N_k in Z \ {0}).
"""
import math


def sieve_spf(limit: int):
    spf = list(range(limit + 1))
    for i in range(2, int(math.isqrt(limit)) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    primes = [i for i in range(2, limit + 1) if spf[i] == i]
    return spf, primes


def log_lcm_composites(p: int, H: int, spf) -> float:
    max_e = {}
    for m in range(p + 1, p + H + 1):
        if spf[m] == m:
            # Skip primes to simulate a hypothetical Andrica counterexample!
            continue
        x = m
        while x > 1:
            q = spf[x]
            e = 0
            while x % q == 0:
                x //= q
                e += 1
            if e > max_e.get(q, 0):
                max_e[q] = e
    return sum(e * math.log(q) for q, e in max_e.items())


def log_lcm_all(p: int, H: int, spf) -> float:
    max_e = {}
    for m in range(p + 1, p + H + 1):
        x = m
        while x > 1:
            q = spf[x]
            e = 0
            while x % q == 0:
                x //= q
                e += 1
            if e > max_e.get(q, 0):
                max_e[q] = e
    return sum(e * math.log(q) for q, e in max_e.items())


def main():
    spf, primes = sieve_spf(2_020_000)
    print("=== Gelfond-Schnirelman / Shifted-Beta Integrality Budget on (p, p + H] ===")
    print("Note: int_0^1 x^p (1 - x)^(H - 1) dx = p! (H - 1)! / (p + H)!")
    print("      -log(int_0^1 x^p (1 - x)^(H - 1) dx) = log(H * C(p + H, H))")
    print(f"{'p':>9} {'H':>5} {'log(L_all)/Hlogp':>17} {'log(L_comp)/Hlogp':>18} {'-log(Beta)/Hlogp':>17}")
    for p in [113, 1327, 9551, 31397, 155921, 370261, 492113, 1357201, 2010733]:
        H = 1 + int(math.floor(2.0 * math.sqrt(p)))
        la = log_lcm_all(p, H, spf)
        lc = log_lcm_composites(p, H, spf)
        neg_log_beta = math.lgamma(p + H + 1) - math.lgamma(p + 1) - math.lgamma(H)
        denom = H * math.log(p)
        print(f"{p:9d} {H:5d} {la/denom:17.5f} {lc/denom:18.5f} {neg_log_beta/denom:17.5f}")


if __name__ == "__main__":
    main()

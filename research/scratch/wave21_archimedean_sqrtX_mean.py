#!/usr/bin/env python3
"""
Compare at X0 = 10,000,000 (where sqrt(X0) = 3162):
  R = 3163 (full R = sqrt(X0) + 1!) on [10_000_000, 10_300_000) vs R = 1000 vs R = 3162 on [100_000_000, 100_300_000)!
"""
import math

def test_archimedean_R_eq_sqrtX():
    M = 200_000
    for X0 in [1_000_000, 4_000_000, 10_000_000, 25_000_000]:
        R = math.isqrt(X0 + M) + 1
        mu = [0] * (R + 1)
        mu[1] = 1
        primes = []
        comp = [False] * (R + 1)
        for i in range(2, R + 1):
            if not comp[i]:
                primes.append(i)
                mu[i] = -1
            for p in primes:
                if i * p > R:
                    break
                comp[i * p] = True
                if i % p == 0:
                    mu[i * p] = 0
                    break
                else:
                    mu[i * p] = -mu[i]
        div_cnt = [0] * M
        for d in range(1, R + 1):
            start = ((-X0) % d)
            for idx in range(start, M, d):
                div_cnt[idx] += 1
        lR = math.log(R + 1.0)
        sqf = [d for d in range(1, R + 1) if mu[d] != 0]
        print(f"\n=== X0 = {X0:,}, R = {R} (FULL R = sqrt(X0+M)+1, so tau_R(m) == tau(m)/2!) ===")
        for k in [1.0, 1.4, 1.6, 1.85, 2.0, 2.5]:
            w_lin = [0.0] * M
            for d in sqf:
                lam = mu[d] * ((math.log((R + 1.0) / d) / lR) ** k)
                start = ((-X0) % d)
                for idx in range(start, M, d):
                    w_lin[idx] += lam
            num = sum((2 - div_cnt[idx]) * (w_lin[idx] ** 2) for idx in range(M))
            den = sum(w_lin[idx] ** 2 for idx in range(M))
            print(f"  k = {k:4.2f} | mean((2 - tau/2) W_R) / mean(W_R) = {num / den:+.6f} | mean = {num / M:+.6e}")

if __name__ == "__main__":
    test_archimedean_R_eq_sqrtX()

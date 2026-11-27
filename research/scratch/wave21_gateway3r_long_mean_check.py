#!/usr/bin/env python3
"""
Direct empirical check of the long-interval CRT/asymptotic mean of Gateway 3R:
  f_R(m) = (2 - #{d <= R : d | m}) * (sum_{d | m, d <= R} mu(d) * ((log((R+1)/d)/log(R+1))^k))^2
across a long interval of length M = 300,000 for R in [50, 150, 400, 1000] and k in [1.0, 1.6, 1.85, 2.0]!
"""
import math

def long_mean_test():
    M = 300_000
    X0 = 10_000_000
    # Compute mu up to 1005
    R_max = 1000
    mu = [0] * (R_max + 1)
    mu[1] = 1
    primes = []
    comp = [False] * (R_max + 1)
    for i in range(2, R_max + 1):
        if not comp[i]:
            primes.append(i)
            mu[i] = -1
        for p in primes:
            if i * p > R_max:
                break
            comp[i * p] = True
            if i % p == 0:
                mu[i * p] = 0
                break
            else:
                mu[i * p] = -mu[i]

    for R in [50, 150, 400, 1000]:
        div_cnt = [0] * M
        for d in range(1, R + 1):
            start = ((-X0) % d)
            for idx in range(start, M, d):
                div_cnt[idx] += 1
        lR = math.log(R + 1.0)
        sqf = [d for d in range(1, R + 1) if mu[d] != 0]
        print(f"\n=== R = {R} (long interval [{X0}, {X0 + M})) ===")
        for k in [1.0, 1.6, 1.85, 2.0]:
            w_lin = [0.0] * M
            for d in sqf:
                lam = mu[d] * ((math.log((R + 1.0) / d) / lR) ** k)
                start = ((-X0) % d)
                for idx in range(start, M, d):
                    w_lin[idx] += lam
            num = 0.0
            den = 0.0
            for idx in range(M):
                w2 = w_lin[idx] * w_lin[idx]
                den += w2
                num += (2 - div_cnt[idx]) * w2
            print(f"  k = {k:4.2f} | E[(2 - tau_R) W_R] / E[W_R] = {num / den:+.6f} | mean(f_R) = {num / M:+.6e}")

if __name__ == "__main__":
    long_mean_test()

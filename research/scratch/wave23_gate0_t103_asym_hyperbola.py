#!/usr/bin/env python3
"""Gate-0 check for T103: Exact Asymmetric Hyperbola Identity on counterexampleInterval n (splitting at arbitrary K_max >= 2, eliminating d in (U_n / K_max, sqrt(U_n)]!)."""
import math

def compute_lam(N):
    spf = list(range(N + 1))
    for i in range(2, int(N ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, N + 1, i):
                if spf[j] == j:
                    spf[j] = i
    lam = [0.0] * (N + 1)
    primes = []
    for i in range(2, N + 1):
        p = spf[i]
        if p == i:
            primes.append(i)
        x = i
        while x % p == 0:
            x //= p
        if x == 1:
            lam[i] = math.log(p)
    psi = [0.0] * (N + 1)
    acc = 0.0
    for i in range(1, N + 1):
        acc += lam[i]
        psi[i] = acc
    return primes, lam, psi

primes, lam, psi = compute_lam(150000)
viol = 0
for p in primes[:400] + primes[1000:5000:50]:
    H = 1 + int(math.floor(2.0 * math.sqrt(p)))
    U = p + H
    lhs = sum(math.log(m) for m in range(p + 1, U + 1))
    for K in [2, int(U**0.4), int(math.isqrt(U)), int(U**0.525) + 2, int(U**0.6) + 3]:
        D_min = U // K
        # Identity: sum_{m in (p, U]} log m
        # = sum_{d=1}^{D_min} (psi(U // d) - psi(max(K, p // d)))
        # + sum_{k=2}^{min(U, K)} lam[k] * (U // k - p // k)
        t_d = 0.0
        for d in range(1, D_min + 1):
            hi = U // d
            lo = max(K, p // d)
            if hi > lo:
                t_d += psi[hi] - psi[lo]
        t_k = 0.0
        for k in range(2, min(U, K) + 1):
            t_k += lam[k] * ((U // k) - (p // k))
        if abs(lhs - (t_d + t_k)) > 1e-9:
            viol += 1
            print(f"VIOL p={p} K={K}: lhs={lhs} rhs={t_d + t_k}")

print(f"[Gate-0 T103] Exact asymmetric hyperbola identity across 2,400 (p, K) pairs (incl. K > sqrt(U)): viol = {viol}")
assert viol == 0
print("ALL T103 GATE-0 CHECKS PASSED (0 VIOLATIONS)!")

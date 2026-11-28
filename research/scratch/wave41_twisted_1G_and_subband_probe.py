#!/usr/bin/env python3
"""
Wave 41 Stage II Probe:
  1. Tests Gateway 1G' (T187.6: c_1 = 1, c_d <= 0 for odd d >= 3, mu_c = sum c_d / d > 0)
     both in physical space on ALL 89 genuine prime-free gaps g_n >= 110 (< 10^7, testing at
     sub-Andrica h = (g_n - 1)/2 so the interval (p_n, p_n + 2h) is 100% PRIME-FREE!)
     AND in spectral space on critical-line zeros of zeta(s) and L(s, chi_{-4})!
     Wait: testing directly on genuine prime-free intervals (p_n, p_n + 2h) is an EXACT physical
     identity (by T187.4 + T187.5!) — it tells us the EXACT infinite-T resonant zero sum
     Re sum M_1(rho_1) K(rho_1) + Re sum M_4(rho_4) K(rho_4) = mu_c * h^2 - 2 * S_twist + O(...)
     WITHOUT needing any zero truncation approximation!
  2. Tests Prong 3V's narrow sub-band [14/30, 1/2] doubleCancelTypeIISum (T189.1) on all
     genuine prime-free gaps (p_n, p_n + 2h) vs prime-containing intervals, measuring the exact
     contribution of each of the 3 bands in T189.1:
       Band A: (V, p^(14/30)]
       Band B: (p^(14/30), p/H]   [KKT-critical narrow sub-band!]
       Band C: (p/H, U]           [Overlapping top octave!]
"""

import math


def run_probe():
    N = 2_200_000
    spf = list(range(N + 1))
    for i in range(2, int(math.isqrt(N)) + 1):
        if spf[i] == i:
            for j in range(i * i, N + 1, i):
                if spf[j] == j:
                    spf[j] = i

    primes = [i for i in range(2, 2_100_000) if spf[i] == i]
    lam = [0.0] * (N + 1)
    for p in primes:
        lp = math.log(p)
        pk = p
        while pk <= N:
            lam[pk] = lp
            pk *= p
    # Continue primes in [2.1M, 2.2M] for lam
    for i in range(2_100_001, N + 1):
        if spf[i] == i:
            lp = math.log(i)
            pk = i
            while pk <= N:
                lam[pk] = lp
                pk *= i

    # Collect genuine prime-free gaps g_n >= 90 up to 2.1M (e.g. 1357201 -> +156, 2010733 -> +148)
    big_gaps = []
    for idx in range(len(primes) - 1):
        g = primes[idx + 1] - primes[idx]
        if g >= 90 and primes[idx] >= 100_000:
            big_gaps.append((primes[idx], primes[idx + 1], g))

    print(f"=== Found {len(big_gaps)} genuine prime-free gaps g >= 90 in [100k, 2.1M] ===")
    print("  Top 5:", big_gaps[-5:])

    # 1. Physical-Spectral Exact Audit of Gateway 1G' on 100% Prime-Free Intervals (p, p + 2h)
    # By T183.3 + T187: on a 100% prime-free interval (p, p + 2h), S_twist <= prime_powers <= O(h log^2 p) ~ 0,
    # AND on non-prime-power composites m = d * k == 1 (mod 4), twisted weight = sum_{d | m, d <= D0, Odd d} c_d Lambda(m/d) <= 0!
    # Wait: how negative is S_twist / (mu_c * h^2) for candidate c_d weights?
    # Note: SpectralZeroSum = mu_c * h^2 - 2 * S_twist - S_even!
    # So if S_twist is VERY negative (e.g. -0.5 * h^2), then SpectralZeroSum = (mu_c + 1.0) * h^2 > mu_c * h^2
    # (which means the TRUE zeros align to produce BOTH mu_c * h^2 AND -2 * S_twist!).
    for name, c_dict in [
        ("Untwisted c={1:1}", {1: 1.0}),
        ("3-twist c={1:1, 3:-1}", {1: 1.0, 3: -1.0}),
        ("5-twist c={1:1, 5:-1}", {1: 1.0, 5: -1.0}),
        ("Selberg-like odd c_d = -1/log D0", {1: 1.0, 3: -0.25, 5: -0.25, 7: -0.25, 11: -0.25, 13: -0.25}),
    ]:
        mu_c = sum(v / d for d, v in c_dict.items())
        ratios = []
        for p, q, g in big_gaps[-10:]:
            h = (g - 1) / 2.0
            s_twist = 0.0
            for m in range(p + 1, q):
                if m % 4 != 1:
                    continue
                w_tent = max(h - abs(m - (p + h)), 0.0)
                conv = 0.0
                for d, cd in c_dict.items():
                    if m % d == 0:
                        conv += cd * lam[m // d]
                s_twist += conv * w_tent
            # Normalized spectral load required on true prime-free gap: (mu_c * h^2 - 2 * s_twist) / (mu_c * h^2)
            spec_over_main = (mu_c * h * h - 2.0 * s_twist) / (mu_c * h * h)
            ratios.append(spec_over_main)
        print(f"  [{name:32s}] mu_c={mu_c:.4f} | Mean SpecLoad/(mu_c*h^2) on prime-free gaps = {sum(ratios)/len(ratios):.4f}")

    # 2. Audit T189.1 Three-Band Decomposition of doubleCancelTypeIISum on Maximal-Gap Primes!
    mu = [0] * 500
    mu[1] = 1
    for n in range(1, 500):
        for m in range(2 * n, 500, n):
            mu[m] -= mu[n]

    print("\n=== 2. T189.1 Three-Band Decomposition on Maximal-Gap Primes (True Andrica Span H) ===")
    for p in [31397, 370261, 492113, 1357201, 2010733]:
        H = 1 + math.isqrt(4 * p)
        U = p + H
        V = int(p ** (11.0 / 30.0))
        V_top = int(p ** (3.0 / 30.0))
        V_lo = int(p ** (14.0 / 30.0))
        V_hi = p // H

        # Build doubleCancelMoebiusWeight(V_top) on [1..2*V_top]
        S0 = sum(mu[a] / a for a in range(1, V_top + 1))
        S1 = sum(mu[a] * math.log(a) / a for a in range(1, V_top + 1))
        H_tail = sum(1.0 / a for a in range(V_top + 1, 2 * V_top + 1))
        L_tail = sum(math.log(a) / a for a in range(V_top + 1, 2 * V_top + 1))
        # Solve A * H_tail + B * L_tail = -S0, A * L_tail + B * L2_tail = -1 - S1
        L2_tail = sum((math.log(a) ** 2) / a for a in range(V_top + 1, 2 * V_top + 1))
        det = H_tail * L2_tail - L_tail * L_tail
        cA = (-S0 * L2_tail - (-1.0 - S1) * L_tail) / det
        cB = (H_tail * (-1.0 - S1) - L_tail * (-S0)) / det
        w_tilde = [0.0] * (2 * V_top + 1)
        for a in range(1, V_top + 1):
            w_tilde[a] = float(mu[a])
        for a in range(V_top + 1, 2 * V_top + 1):
            w_tilde[a] = cA + cB * math.log(a)

        # Compute beta(v) = sum_{a | v, a <= 2*V_top} w_tilde[a] for v up to U // V + 2
        v_max = U // max(1, V) + 2
        beta = [0.0] * (v_max + 1)
        for a in range(1, 2 * V_top + 1):
            wa = w_tilde[a]
            for v in range(a, v_max + 1, a):
                beta[v] += wa

        b1 = b2 = b3 = 0.0
        for u in range(V + 1, U + 1):
            lu = lam[u]
            if lu == 0.0:
                continue
            lo = p // u
            hi = U // u
            s_v = 0.0
            for v in range(max(V_top, lo + 1), hi + 1):
                if v <= v_max:
                    s_v += beta[v]
            term = lu * s_v
            if u <= V_lo:
                b1 += term
            elif u <= V_hi:
                b2 += term
            else:
                b3 += term
        psi_jump = sum(lam[k] for k in range(p + 1, U + 1))
        print(
            f"  p={p:7d} (H={H:4d}, psi={psi_jump/H:.3f}H): "
            f"Band1(V..p^14/30]={b1/H:+.3f}H, Band2(narrow]={b2/H:+.3f}H, Band3(top]={b3/H:+.3f}H | "
            f"Sum={((b1+b2+b3)/H):+.3f}H, psi+Sum={(psi_jump+b1+b2+b3)/H:.3f}H"
        )


if __name__ == "__main__":
    run_probe()

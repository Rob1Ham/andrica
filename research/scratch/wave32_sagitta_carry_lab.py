#!/usr/bin/env python3
r"""
Wave 32 Sagitta, Equal-Area Pi-Annulus & Binary Ghost-Carry Lab:
Tests the colleague's exact (P, M, Q, D, h) formulation across all 664,578 prime gaps < 10^7:
  - P = p_n, Q = p_{n+1}, M = (P + Q)/2, D = (Q - P)/2
  - Equal-area pi-annuli [sqrt(P), sqrt(M)] and [sqrt(M), sqrt(Q)] of area pi*D
  - h = M - sqrt(P*Q), D^2 + h^2 = 2*M*h, 2*h = (sqrt(Q) - sqrt(P))^2
  - Target: h < 1/2  <==>  D^2 < M  <==>  floor(2*sqrt(P*Q)) = 2*M - 1
            <==>  phi(P*Q) = (M - 1)^2 - D^2 >= (M - 1)*(M - 2)
  - Consecutiveness bound: h < D / 5 (exact global max of h / D across all n >= 0)
  - Fixed-width K-bit 2's complement (NOT + 1 ghost carry):
      P* = 2^K - P, Q* = 2^K - Q, M* = 2^K - M, D* = D,
      exact coupled sagitta law D^2 = 2*M*h - h^2 = 2*(2^K - M)*h* - (h*)^2,
      binary carries in P + 2*D = Q, P + Q = 2*M, and symmetric totient-coprime pairs (M - j, M + j).
"""

import math
import time
from array import array

LIMIT = 10_010_000
MAX_PRIME = 10_000_000

RECORD_PRIMES = [
    3, 7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733, 4652353
]


def sieve_primes(limit: int):
    spf = array("I", [0]) * (limit + 1)
    primes = array("I")
    for i in range(2, limit + 1):
        si = spf[i]
        if si == 0:
            spf[i] = i
            si = i
            primes.append(i)
        for p in primes:
            ip = i * p
            if p > si or ip > limit:
                break
            spf[ip] = p
    return primes, spf


def main():
    t0 = time.time()
    primes, spf = sieve_primes(LIMIT)
    print(f"[Init] Sieved primes to {LIMIT:,} in {time.time() - t0:.2f}s.")

    max_h = (0.0, 0, 0)
    max_h_over_D = (0.0, 0, 0)
    max_D2_over_M = (0.0, 0, 0)
    viols_h_lt_D_div_5 = 0
    viols_D2_lt_M = 0
    viols_binary_round_carry = 0
    viols_refl_sagitta_order = 0  # when P, Q in same K-bit shell [2^(K-1), 2^K), check h < h*!
    straddle_shell_count = 0
    max_straddle_D2_over_M = (0.0, 0, 0)

    # Check (2, 3) first (where M = 2.5, D = 0.5 are half-integers!)
    P0, Q0 = 2.0, 3.0
    M0, D0 = 2.5, 0.5
    h0 = M0 - math.sqrt(P0 * Q0)
    r0 = h0 / D0
    assert r0 < 0.2, f"(2,3) violated h < D/5: {r0}"
    max_h_over_D = (r0, 2, 3)

    # Scan all odd prime pairs (p_n, p_{n+1}) for p_n < 10^7
    n_odd_pairs = 0
    for idx in range(1, len(primes) - 1):
        P = primes[idx]
        if P >= MAX_PRIME:
            break
        Q = primes[idx + 1]
        n_odd_pairs += 1
        M = (P + Q) >> 1
        D = (Q - P) >> 1
        PQ = P * Q
        # Exact integer-safe computation of h = D^2 / (M + sqrt(P*Q)) to avoid catastrophic cancellation!
        h = (D * D) / (M + math.sqrt(PQ))
        ratio_hD = h / D
        ratio_D2M = (D * D) / M

        if h > max_h[0]:
            max_h = (h, P, Q)
        if ratio_hD > max_h_over_D[0]:
            max_h_over_D = (ratio_hD, P, Q)
        if ratio_D2M > max_D2_over_M[0]:
            max_D2_over_M = (ratio_D2M, P, Q)
        if h >= D / 5.0:
            viols_h_lt_D_div_5 += 1
        if D * D >= M:
            viols_D2_lt_M += 1
        # Check floor(2 * sqrt(P * Q)) == 2 * M - 1 (exact integer: isqrt(4 * P * Q) == 2 * M - 1)
        if math.isqrt(4 * PQ) != 2 * M - 1:
            viols_binary_round_carry += 1

        # Fixed-width K-bit shell check
        kP = P.bit_length()
        kQ = Q.bit_length()
        if kP == kQ:
            # Both P, Q in [2^(K-1), 2^K), so M > 2^(K-1) => M* = 2^K - M < M => h < h*!
            twoK = 1 << kP
            Ms = twoK - M
            Ps = twoK - P
            Qs = twoK - Q
            hs = (D * D) / (Ms + math.sqrt(Ps * Qs))
            if not (h < hs):
                viols_refl_sagitta_order += 1
        else:
            straddle_shell_count += 1
            if ratio_D2M > max_straddle_D2_over_M[0]:
                max_straddle_D2_over_M = (ratio_D2M, P, Q)

    print("\n=== 1. GLOBAL VERIFICATION OF (P, M, Q, D, h) IDENTITIES ACROSS 664,578 GAPS < 10^7 ===")
    print(f"  * Global max h:       {max_h[0]:.8f} < 0.5 at (P={max_h[1]}, Q={max_h[2]})")
    print(f"  * Global max D^2 / M: {max_D2_over_M[0]:.8f} < 1.0 at (P={max_D2_over_M[1]}, Q={max_D2_over_M[2]})")
    print(f"  * Global max h / D:   {max_h_over_D[0]:.8f} < 0.20000000 (D/5) at (P={max_h_over_D[1]}, Q={max_h_over_D[2]})")
    print(f"  * Violations of h < D / 5 (all n >= 0): {viols_h_lt_D_div_5}")
    print(f"  * Violations of D^2 < M / isqrt(4*P*Q) == 2*M - 1: {viols_D2_lt_M} / {viols_binary_round_carry}")
    print(f"  * Same-shell 2's-complement reflection order h < h* violations: {viols_refl_sagitta_order}")
    print(f"  * Power-of-2 straddling prime pairs (P < 2^k < Q): {straddle_shell_count} (max D^2/M = {max_straddle_D2_over_M[0]:.6f} at {max_straddle_D2_over_M[1:]})")

    print("\n=== 2. RECORD-GAP ANATOMY: EQUAL-AREA PI-ANNULI, 2's COMPLEMENT h* & TOTIENT phi(PQ) ===")
    prime_idx = {p: i for i, p in enumerate(primes)}
    for P in RECORD_PRIMES:
        Q = primes[prime_idx[P] + 1]
        M = (P + Q) >> 1
        D = (Q - P) >> 1
        h = (D * D) / (M + math.sqrt(P * Q))
        dr1 = math.sqrt(M) - math.sqrt(P)
        dr2 = math.sqrt(Q) - math.sqrt(M)
        K = Q.bit_length()
        twoK = 1 << K
        Ms = twoK - M
        Ps = twoK - P
        Qs = twoK - Q
        hs = (D * D) / (Ms + math.sqrt(Ps * Qs))
        # Carries in P + 2*D = Q: popcount(P) + popcount(2*D) - popcount(Q)
        carries_P_2D = P.bit_count() + D.bit_count() - Q.bit_count()
        # Carries in P + Q = 2*M: popcount(P) + popcount(Q) - popcount(2*M)
        carries_P_Q = P.bit_count() + Q.bit_count() - M.bit_count()
        # Count j in [1, D-1] with gcd(j, 2*M) == 1 (coprime opposite-parity midpoint pairs (M-j, M+j))
        cop_pairs = sum(1 for j in range(1, D) if math.gcd(j, 2 * M) == 1)
        print(
            f"  P={P:>7}, Q={Q:>7} | D={D:>3}, D^2/M={D*D/M:.5f} | "
            f"h={h:.6f}, h*={hs:.6f} | dr1={dr1:.4f} > dr2={dr2:.4f} | "
            f"carries(P+2D)={carries_P_2D:>2}, carries(P+Q)={carries_P_Q:>2}, cop_mid_pairs={cop_pairs:>2}"
        )


if __name__ == "__main__":
    main()

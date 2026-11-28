#!/usr/bin/env python3
r"""
Wave 34 Directions 2, 3 & 4 Exhaustive Audit:
  - Direction 2: Midpoint 2M-Complement Cosine Phase Linearization on Exponential/Sawtooth Sums
    and Symmetrized Double-Cancellation Vaughan Type-II Sum on (M - D, M + D).
  - Direction 3: Contextual Bit-Length ULP Collars (Top 111...1_2 & Bottom 100...01_2 Collars)
    and Multi-Bit Sub-Register Inductive Cofactor Forcing (m = 2^a * c in (P, Q)).
  - Direction 4: Equal-Wing Midpoint Witnesses vs Landau-Prime Collapse + Coupled (M - j, M + j)
    Cototient & Smoothness Audit.

File: research/scratch/wave34_dir234_midpoint_bitcollar_audit.py
Pure Python 3 stdlib only.
"""

import cmath
import math
import time
from array import array

LIMIT = 10_010_000
MAX_PRIME = 10_000_000
RECORD_PRIMES = [7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733, 4652353]


def build_sieve(limit: int):
    t0 = time.time()
    spf = array("I", [0]) * (limit + 1)
    phi = array("I", [0]) * (limit + 1)
    primes = array("I")
    phi[1] = 1
    for i in range(2, limit + 1):
        si = spf[i]
        if si == 0:
            spf[i] = i
            si = i
            primes.append(i)
            phi[i] = i - 1
        for p in primes:
            ip = i * p
            if p > si or ip > limit:
                break
            spf[ip] = p
            if p == si:
                phi[ip] = phi[i] * p
                break
            else:
                phi[ip] = phi[i] * (p - 1)
    print(f"[Init Dir234] Built sieve & phi to {limit:,} in {time.time() - t0:.2f}s.")
    return primes, spf, phi


def audit_dir2_midpoint_cosine_linearization():
    print("\n" + "=" * 78)
    print("DIR 2: MIDPOINT 2M-COMPLEMENT COSINE PHASE LINEARIZATION AUDIT")
    print("=" * 78)
    # Test exact identity / approximation error for S(M, D; y) = sum_{j=1}^{D-1} (e(y/(M-j)) + e(y/(M+j)))
    # vs S_lin(M, D; y) = 2 * e(y/M) * sum_{j=1}^{D-1} cos(2*pi*y*j / M^2)
    # and S_quad(M, D; y) = 2 * sum_{j=1}^{D-1} e(y/M + y*j^2/M^3) * cos(2*pi*y*j / M^2)
    # at the critical Andrica radius D = isqrt(M) + 1 across M = 10^4, 10^5, 10^6, 10^7!
    two_pi = 2.0 * math.pi
    for M in [10_000, 100_000, 1_000_000, 4_652_430]:
        D = math.isqrt(M) + 1
        # Test y = h * M (corresponding to sawtooth harmonic h at d = 1, i.e. y ~ M^{3/2} for h ~ sqrt(M),
        # and y = h * (M / d) for d ~ M^{7/16}, h ~ d * M^{1/2} / M = M^{7/16 - 1/2}? Wait:
        # In sawtooth Vaaler expansion of {X / u} for u ~ X^alpha, frequency is h / u, i.e. y = h * X with u in [U0, 2U0]!
        #Wait: in Type-I sum over u ~ U0, phase is e(h * M / u); in short-interval sum over m = M +- j,
        # writing m = u * v, for fixed u, v runs over ((M-D)/u, (M+D)/u] (already linear in v!), WHEREAS
        # for smooth contour / Voronoi / Poisson in m = M +- j, phase is e(y / (M +- j)) or (M +- j)^{it}!)
        # Let's check BOTH e(y / (M +- j)) at y = M^{3/2} AND critical-line zero phase (M +- j)^{i*gamma} at gamma = M^{1/2}, M^{3/4}!
        y = M ** 1.5
        s_true = 0j
        s_lin = 0j
        s_quad = 0j
        for j in range(1, D):
            s_true += cmath.exp(1j * two_pi * (y / (M - j))) + cmath.exp(1j * two_pi * (y / (M + j)))
            c = math.cos(two_pi * y * j / (M * M))
            s_lin += 2.0 * cmath.exp(1j * two_pi * (y / M)) * c
            s_quad += 2.0 * cmath.exp(1j * two_pi * (y / M + y * j * j / (M ** 3))) * c
        # Also test critical-line Riemann zeta phase: (M - j)^{i*gamma} + (M + j)^{i*gamma} at gamma = M^{3/4}!
        gam = M ** 0.75
        z_true = 0j
        z_quad = 0j
        for j in range(1, D):
            z_true += cmath.exp(1j * gam * math.log(M - j)) + cmath.exp(1j * gam * math.log(M + j))
            # log(M - j) + log(M + j) = 2 log M + log(1 - j^2/M^2) = 2 log M - j^2/M^2 + O(j^4/M^4)
            # log(M + j) - log(M - j) = 2 j / M + O(j^3 / M^3)
            z_quad += 2.0 * cmath.exp(1j * gam * (math.log(M) - 0.5 * j * j / (M * M))) * math.cos(gam * j / M)
        print(
            f"  M={M:>7} (D={D:>4}): at y=M^1.5, |S_true-S_lin|/D={abs(s_true-s_lin)/D:.5f}, "
            f"|S_true-S_quad|/D={abs(s_true-s_quad)/D:.2e} | "
            f"at gamma=M^0.75, |Z_true-Z_quad|/D={abs(z_true-z_quad)/D:.2e}"
        )


def audit_dir3_bit_collars_and_dyadic_subregister(primes, spf):
    print("\n" + "=" * 78)
    print("DIR 3: CONTEXTUAL BIT-LENGTH COLLARS & MULTI-BIT SUB-REGISTER INDUCTION")
    print("=" * 78)
    # 1. Verify Top & Bottom K-bit Collar Theorems across all 664,578 odd gaps < 10^7:
    #    - Top collar: Q < 2^K and (2^K - M - 1)^2 < M  ==>  D <= 2^K - M - 1  ==>  D^2 < M (0 violations!)
    #    - Bottom collar: 2^{K-1} < P and (M - 2^{K-1} - 1)^2 < M  ==>  D <= M - 2^{K-1} - 1  ==>  D^2 < M (0 violations!)
    #    - Fixed-point ULP equivalence: u_K = 2^{-K}, u_{K+1} = 2^{-(K+1)}, check m - sqrt(pq) < u_{K+1} <==> D^2 < M!
    collar_errs = 0
    top_collar_hits = 0
    bot_collar_hits = 0
    for idx in range(1, len(primes) - 1):
        P = primes[idx]
        if P >= MAX_PRIME:
            break
        Q = primes[idx + 1]
        M = (P + Q) >> 1
        D = (Q - P) >> 1
        K = Q.bit_length()
        twoK = 1 << K
        twoK1 = 1 << (K - 1)
        if (twoK - M - 1) ** 2 < M:
            top_collar_hits += 1
            if not (D <= twoK - M - 1 and D * D < M):
                collar_errs += 1
        if twoK1 < P and (M - twoK1 - 1) ** 2 < M:
            bot_collar_hits += 1
            if not (D <= M - twoK1 - 1 and D * D < M):
                collar_errs += 1
    print(f"  * K-bit Top/Bottom Collar Theorem violations across 664,578 gaps < 10^7: {collar_errs}")
    print(f"    (Automatically discharges {top_collar_hits:,} top-collar + {bot_collar_hits:,} bottom-collar prime gaps purely by bit-width!)")

    # 2. Multi-Bit Sub-Register Inductive Cofactor Audit:
    #    Suppose a hypothetical minimal counterexample has D = isqrt(M) + 1 around M ~ P, and AndricaAt holds for ALL primes < P!
    #    At binary shift a >= 1, m = 2^a * c in (M - D, M + D) has c in ((M - D)/2^a, (M + D)/2^a), width 2D / 2^a, height M / 2^a.
    #    Wait: for individual a >= 1, width 2*sqrt(M) / 2^a vs inductive Andrica threshold 2*sqrt(M / 2^a) = 2*sqrt(M) / 2^{a/2}:
    #    Notice 2^{-a} < 2^{-a/2} by a factor of 2^{-a/2} <= 1/sqrt(2) = 0.7071 < 1!
    #    SO SINGLE POWERS OF 2 ALONE HAVE SUB-CRITICAL WIDTH (0.7071x of inductive Andrica span at a=1, 0.50x at a=2)!
    #    Verify empirically whether ((M - D)/2, (M + D)/2) EVER contains 0 primes even at D = isqrt(M) + 1!
    zero_half_primes = 0
    for idx in range(10, len(primes) - 1):
        P = primes[idx]
        if P >= 1_000_000:
            break
        M = P + math.isqrt(P) + 1
        D = math.isqrt(M) + 1
        lo = (M - D) // 2 + 1
        hi = (M + D - 1) // 2
        has_p = any(spf[c] == c for c in range(lo, hi + 1))
        if not has_p:
            zero_half_primes += 1
    print(f"  * Sub-register a=1 check: intervals ((M-D)/2, (M+D)/2) at D=ceil(sqrt(M)) with 0 primes (P < 10^6): {zero_half_primes}")
    print("    (Diagnostic: width D ~ sqrt(M) is 1/sqrt(2) = 0.707x of inductive span sqrt(2M), so a=1 alone cannot force a prime by pure 1-step induction!)")


def audit_dir4_equal_wings_and_coupled_cototient(primes, spf, phi):
    print("\n" + "=" * 78)
    print("DIR 4: EQUAL-WING MIDPOINT WITNESSES vs LANDAU PRIMES & COUPLED COTOTIENT SUM")
    print("=" * 78)
    # 1. Contrast (s+1)^2 wing minimum width vs Midpoint M wing width on Landau primes p_n = s^2 + 1!
    landau_primes = []
    for s in range(2, 3162):
        cand = s * s + 1
        if cand < MAX_PRIME and spf[cand] == cand:
            landau_primes.append(cand)
    min_sq_right_wing = 10**9
    for p in landau_primes:
        s = math.isqrt(p)
        U = p + 1 + math.isqrt(4 * p)
        sq = (s + 1) * (s + 1)
        rw = U - sq
        if rw < min_sq_right_wing:
            min_sq_right_wing = rw
    print(f"  * Found {len(landau_primes)} Landau primes p_n = s^2 + 1 < 10^7: right wing above (s+1)^2 collapses to width {min_sq_right_wing}!")
    print("    Whereas around Midpoint M = (P + Q)/2, BOTH wings [P+1, M-1] and [M+1, Q-1] have EXACT equal width D - 1!")

    # 2. Exact Coupled Midpoint Pair Cototient Theorem Check:
    #    For EVERY n >= 2 (p_n >= 5, wait: check p_n >= 11!) and EVERY j in [1, D - 1] with Odd(M - j) and gcd(j, M) = 1:
    #    Since M - j and M + j are BOTH odd composites in (P, Q), can BOTH M - j and M + j equal squares?!
    #    WAIT A SECOND!!
    #    If D^2 < M (true primes), at most ONE square lies in (P, Q). What if we DON'T assume D^2 < M (only Bertrand Q < 2P, or even NO bound)?!
    #    Check: if a = M - j = x^2 and b = M + j = y^2 were BOTH odd squares, then x < y are BOTH odd => y >= x + 2 =>
    #    2*j = y^2 - x^2 >= (x + 2)^2 - x^2 = 4*x + 4, while 2*M = x^2 + y^2 >= 2*x^2 + 4*x + 4, wait: if D ~ sqrt(M),
    #    2*D ~ 2*sqrt(M) < 4*x + 4 ~ 4*sqrt(M) — SO EVEN AT D = ceil(sqrt(M)), AT MOST ONE OF {M - j, M + j} CAN EVER BE A SQUARE!!
    #    Even better: on ANY odd square k^2 > 9 (k >= 5):
    #      - if k is composite, k^2 - phi(k^2) >= 2s + 1 anyway!
    #      - if k is an odd prime, k^2 - phi(k^2) = k >= s + 1!
    #    So for EVERY pair (a, b) = (M - j, M + j) in (P, Q) (11 <= P, assuming D <= M / 2 from Bertrand M > 3D!):
    #      AT MOST ONE of {a, b} is a square, hence (a - phi(a)) + (b - phi(b)) >= (2 * isqrt(P) + 1) + (isqrt(P) + 1) = 3 * isqrt(P) + 2
    #      (and >= 4 * isqrt(P) + 2 whenever neither a nor b is a prime-square)!!
    pair_cotot_viols = 0
    for idx in range(4, 15_000):  # p_4 = 11 up to p_15000 = 163,841
        P = primes[idx]
        Q = primes[idx + 1]
        s = math.isqrt(P)
        M = (P + Q) >> 1
        D = (Q - P) >> 1
        for j in range(1, D):
            if ((M - j) & 1) == 1 and math.gcd(j, M) == 1:
                a, b = M - j, M + j
                ca = a - phi[a]
                cb = b - phi[b]
                if ca + cb < 3 * s + 2:
                    pair_cotot_viols += 1
    print(f"  * Coupled Midpoint Pair Cototient (a - phi(a)) + (b - phi(b)) >= 3s + 2 violations (n=4..14,999): {pair_cotot_viols}")


def main():
    primes, spf, phi = build_sieve(LIMIT)
    audit_dir2_midpoint_cosine_linearization()
    audit_dir3_bit_collars_and_dyadic_subregister(primes, spf)
    audit_dir4_equal_wings_and_coupled_cototient(primes, spf, phi)


if __name__ == "__main__":
    main()

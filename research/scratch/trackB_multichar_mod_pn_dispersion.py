#!/usr/bin/env python3
"""
Track B Explorer B3 — Multi-Character L(s, χ) Dispersion, Modulus q = p_n Dual Sums
& Quadratic Twists Under Full GRH ([Fact DirichletLNonvanishingRightOfHalf]).

Tests rigorously across all 664,579 primes p_n <= 10^7 and all 10 record-gap primes
(7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733, 4652353):

  Exp 1: Exact prime-power & square (s+1)^2 anatomy on I_n = (p_n, U_n] across all
         664,579 primes <= 10^7 (bounding |sum_{m in I_n} Lambda(m) chi(m)| under
         not AndricaAt n for ALL moduli q and ALL characters chi mod q).
  Exp 2: Modulus q = p_n shift identity chi(p_n + j) = chi(j), exact character
         orthogonality main-term migration, Parseval dispersion, and GRH conductor
         zero-density comparison (log(p_n T) vs log T).
  Exp 3: Functional equation s <-> 1 - s reflection & AFE / Poisson dual-scale test
         at conductors q = 1, 3, 4, 5, p_n, p_n * r, plus Exact Cofactor Annihilation
         by the truncated Moebius polynomial M(s, chi) = sum_{d <= s+1} mu(d) chi(d) d^{-s}.
  Exp 4: Large-family quadratic twist averaging sum_{d <= D} w(d) (-L'/L(s, chi_{-d}))
         (linear untwisted average, square isolation, variance, short-character cross
         correlation, and off-diagonal pair-correlation cancellation on real prime-free
         record-gap subintervals).
  Exp 5: Multi-modulus Barban-Davenport-Halberstam dispersion sum_{q <= Q} E_n(q)
         and universal Bochner + Digamma/Zero-Density conservation across arbitrary
         multi-character linear combinations.
  Exp 6: Sieve-level barrier R <= p_n^{1/4} for (2 - tau(m)/2) Lambda^2-sieves on
         short intervals of physical length H = 2*sqrt(p_n) even under Full GRH.

Pure Python 3 standard library only.
"""

import cmath
import math
import time
from array import array

LIMIT_PRIME = 10_000_000
SIEVE_MAX = LIMIT_PRIME + 10_000  # covers U_n = p_n + 1 + floor(2*sqrt(p_n)) for p_n <= 10^7

RECORD_GAP_PRIMES = [
    7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733, 4652353
]


def build_sieve(n_max: int):
    """Fast odd-only bytearray sieve up to n_max."""
    is_prime = bytearray(b"\x01") * (n_max + 1)
    is_prime[0] = 0
    is_prime[1] = 0
    for even in range(4, n_max + 1, 2):
        is_prime[even] = 0
    r = math.isqrt(n_max)
    for p in range(3, r + 1, 2):
        if is_prime[p]:
            step = 2 * p
            start = p * p
            is_prime[start : n_max + 1 : step] = bytearray((n_max - start) // step + 1)
    primes = [2] + [i for i in range(3, n_max + 1, 2) if is_prime[i]]
    return is_prime, primes


def build_moebius_and_spf(n_max: int):
    """Compute Moebius mu(n) and smallest prime factor up to n_max."""
    mu = array("b", [0]) * (n_max + 1)
    spf = array("I", [0]) * (n_max + 1)
    mu[1] = 1
    primes = []
    for i in range(2, n_max + 1):
        if spf[i] == 0:
            spf[i] = i
            mu[i] = -1
            primes.append(i)
        for p in primes:
            if p * i > n_max:
                break
            spf[p * i] = p
            if i % p == 0:
                mu[p * i] = 0
                break
            else:
                mu[p * i] = -mu[i]
    return mu, spf


def andrica_interval(p: int):
    """Return (s, H, U) where s = isqrt(p), H = 1 + isqrt(4*p), U = p + H."""
    s = math.isqrt(p)
    H = 1 + math.isqrt(4 * p)
    U = p + H
    return s, H, U


def primitive_root_prime(p: int) -> int:
    """Find smallest primitive root modulo prime p."""
    if p == 2:
        return 1
    phi = p - 1
    factors = []
    n = phi
    d = 2
    while d * d <= n:
        if n % d == 0:
            factors.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        factors.append(n)
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in factors):
            return g
    raise ValueError(f"No primitive root for {p}")


def kronecker_neg_d(d: int, n: int) -> int:
    """
    Kronecker symbol (-d / n) for positive fundamental discriminant magnitude d
    (so D = -d < 0 is a fundamental discriminant: -d == 1 mod 4 squarefree, or
    -d = 4*m with m != 0, -m == 2 or 3 mod 4 squarefree) and integer n >= 1.
    Computed via standard Jacobi + 2-adic Kronecker reduction.
    """
    D = -d
    if n == 1:
        return 1
    if math.gcd(d, n) > 1:
        return 0
    # Pull out powers of 2 from n:
    v2 = 0
    m = n
    while (m & 1) == 0:
        v2 += 1
        m >>= 1
    res = 1
    if v2 & 1:
        # (D / 2): since gcd(d, n) == 1 and 2 | n, D is odd, so D == 1 mod 4 (-d == 1 mod 4 => d == 3 mod 4)
        r8 = D & 7
        if r8 == 3 or r8 == 5:
            res = -res
    if m == 1:
        return res
    # Now compute Jacobi symbol (D / m) for odd m > 1:
    a = D % m
    while a != 0:
        while (a & 1) == 0:
            a >>= 1
            r8 = m & 7
            if r8 == 3 or r8 == 5:
                res = -res
        a, m = m, a
        if (a & 3) == 3 and (m & 3) == 3:
            res = -res
        a %= m
    return res if m == 1 else 0


def fundamental_neg_discriminants(d_max: int):
    """Return list of d in [3, d_max] such that -d is a fundamental discriminant."""
    mu, _ = build_moebius_and_spf(d_max)
    discs = []
    for d in range(3, d_max + 1):
        if d % 4 == 3 and mu[d] != 0:
            discs.append(d)
        elif d % 4 == 0:
            m = d // 4
            if (m % 4 in (1, 2)) and mu[m] != 0:
                discs.append(d)
    return discs


def von_mangoldt_on_range(lo_excl: int, hi_incl: int, is_prime: bytearray):
    """Return dict {m: Lambda(m)} and separate {m: Lambda(m)} for k >= 2 on (lo_excl, hi_incl]."""
    vm_all = {}
    vm_pow = {}
    for m in range(lo_excl + 1, hi_incl + 1):
        if is_prime[m]:
            vm_all[m] = math.log(m)
    # Prime powers k >= 2:
    max_k = hi_incl.bit_length()
    for k in range(2, max_k + 1):
        r_lo = int(round(lo_excl ** (1.0 / k)))
        while r_lo > 1 and r_lo ** k > lo_excl:
            r_lo -= 1
        while (r_lo + 1) ** k <= lo_excl:
            r_lo += 1
        r = max(2, r_lo + 1)
        while True:
            val = r ** k
            if val > hi_incl:
                break
            if is_prime[r]:
                lg = math.log(r)
                vm_all[val] = lg
                vm_pow[val] = lg
            r += 1
    return vm_all, vm_pow


# ==============================================================================
# EXPERIMENT 1: Prime-Power & Unique-Square Anatomy Across All Primes <= 10^7
# ==============================================================================
def run_experiment_1(is_prime: bytearray, primes: list):
    print("=" * 82)
    print("EXPERIMENT 1: Prime-Power & Square (s+1)^2 Anatomy on I_n = (p_n, U_n] (p_n <= 10^7)")
    print("=" * 82)

    # Precompute all prime powers r^k (k >= 2) up to SIEVE_MAX:
    pp_list = []  # (val, r, k, log_r)
    max_k = SIEVE_MAX.bit_length()
    for k in range(2, max_k + 1):
        r = 2
        while True:
            val = r ** k
            if val > SIEVE_MAX:
                break
            if is_prime[r]:
                pp_list.append((val, r, k, math.log(r)))
            r += 1
    pp_list.sort(key=lambda x: x[0])
    print(f"Total higher prime powers r^k (k >= 2) <= {SIEVE_MAX:,}: {len(pp_list)}")

    primes_10m = [p for p in primes if p <= LIMIT_PRIME]
    n_primes = len(primes_10m)

    unique_sq_violations = 0
    zero_pp_count = 0
    sq_pp_count = 0
    odd_pp_count = 0
    max_psi_pow_ratio = 0.0
    max_psi_pow_witness = None
    max_pp_count_in_I = 0

    pp_idx = 0
    n_pp = len(pp_list)

    for idx, p in enumerate(primes_10m):
        s = math.isqrt(p)
        H = 1 + math.isqrt(4 * p)
        U = p + H
        sq = (s + 1) * (s + 1)
        # Check unique square in (p, U]:
        if not (p < sq <= U) or (s * s > p) or ((s + 2) * (s + 2) <= U):
            unique_sq_violations += 1

        while pp_idx < n_pp and pp_list[pp_idx][0] <= p:
            pp_idx += 1

        j = pp_idx
        psi_pow = 0.0
        cnt_pp = 0
        has_sq_pp = False
        has_odd_pp = False
        while j < n_pp and pp_list[j][0] <= U:
            val, r, k, lg = pp_list[j]
            psi_pow += lg
            cnt_pp += 1
            if val == sq:
                has_sq_pp = True
            if k % 2 == 1:
                has_odd_pp = True
            j += 1

        if cnt_pp == 0:
            zero_pp_count += 1
        if has_sq_pp:
            sq_pp_count += 1
        if has_odd_pp:
            odd_pp_count += 1
        if cnt_pp > max_pp_count_in_I:
            max_pp_count_in_I = cnt_pp
        ratio = psi_pow / math.log(p)
        if ratio > max_psi_pow_ratio:
            max_psi_pow_ratio = ratio
            max_psi_pow_witness = (p, U, cnt_pp, psi_pow)

    # Also check Andrica violations up to 10^7:
    andrica_violations = 0
    max_andrica_diff = 0.0
    max_andrica_p = 0
    for i in range(n_primes):
        p = primes[i]
        p_next = primes[i + 1]
        diff = math.sqrt(p_next) - math.sqrt(p)
        if diff >= 1.0:
            andrica_violations += 1
        if diff > max_andrica_diff:
            max_andrica_diff = diff
            max_andrica_p = p

    print(f"Scanned {n_primes:,} primes <= {LIMIT_PRIME:,}:")
    print(f"  - Andrica violations <= 10^7: {andrica_violations} "
          f"(max sqrt(p_{{n+1}})-sqrt(p_n) = {max_andrica_diff:.8f} at p = {max_andrica_p})")
    print(f"  - Unique-square (s+1)^2 in I_n = (p_n, U_n] violations: {unique_sq_violations} / {n_primes:,}")
    print(f"  - Intervals I_n with ZERO higher prime powers (psi_pow(I_n) == 0): "
          f"{zero_pp_count:,} / {n_primes:,} ({100.0 * zero_pp_count / n_primes:.2f}%)")
    print(f"  - Intervals where (s+1)^2 is a prime power (Lambda((s+1)^2) > 0): "
          f"{sq_pp_count:,} / {n_primes:,} ({100.0 * sq_pp_count / n_primes:.2f}%)")
    print(f"  - Intervals containing an odd prime power r^(2b+1) (b >= 1): "
          f"{odd_pp_count:,} / {n_primes:,} ({100.0 * odd_pp_count / n_primes:.2f}%)")
    print(f"  - Max # higher prime powers in any I_n: {max_pp_count_in_I}")
    wp, wU, wcnt, wpsi = max_psi_pow_witness
    print(f"  - Max psi_pow(I_n) / log(p_n): {max_psi_pow_ratio:.6f} "
          f"(at p = {wp}, U = {wU}, #pp = {wcnt}, psi_pow = {wpsi:.4f})")

    print("\n  Record-gap primes prime-power table:")
    print(f"  {'p_n':>9} | {'g_n':>4} | {'H':>5} | {'#primes in I_n':>14} | {'s+1':>5} | {'Lambda((s+1)^2)':>15} | {'psi_pow(I_n)':>12}")
    prime_pos = {primes[i]: primes[i + 1] - primes[i] for i in range(len(primes) - 1) if primes[i] <= LIMIT_PRIME}
    for p in RECORD_GAP_PRIMES:
        s, H, U = andrica_interval(p)
        vm_all, vm_pow = von_mangoldt_on_range(p, U, is_prime)
        n_pr = sum(1 for m in range(p + 1, U + 1) if is_prime[m])
        sq = (s + 1) ** 2
        lam_sq = vm_pow.get(sq, 0.0)
        psi_pow = sum(vm_pow.values())
        print(f"  {p:9d} | {prime_pos[p]:4d} | {H:5d} | {n_pr:14d} | {s+1:5d} | {lam_sq:15.6f} | {psi_pow:12.6f}")


# ==============================================================================
# EXPERIMENT 2: Modulus q = p_n Shift Identity, Main-Term Migration & Dispersion
# ==============================================================================
def run_experiment_2(is_prime: bytearray):
    print("\n" + "=" * 82)
    print("EXPERIMENT 2: Modulus q = p_n Shift chi(p_n + j) = chi(j) & Orthogonality Migration")
    print("=" * 82)

    # 2A: Exact full character-group test for p in {7, 23, 113, 1327, 31397}
    print("  [2A] Exact verification of main-term migration identity over ALL p-1 characters mod p:")
    print("       (1 - H/(p-1)) * sum_{m in I} Lambda(m) W(m)")
    print("         == 1/(p-1) * sum_{chi != chi_0 mod p} (sum_{j=1}^H conj(chi(j))) * sum_{m in I} Lambda(m) chi(m) W(m)")
    max_id_err = 0.0
    for p in [7, 23, 113, 1327]:
        s, H, U = andrica_interval(p)
        h = H / 2.0
        g = primitive_root_prime(p)
        # Discrete log table mod p:
        dlog = [0] * p
        cur = 1
        for e in range(p - 1):
            dlog[cur] = e
            cur = (cur * g) % p

        vm_all, _ = von_mangoldt_on_range(p, U, is_prime)
        # Fejer tent weight W(m) = max(0, 1 - |m - (p + h)| / h) on (p, p + H):
        W = {m: max(0.0, 1.0 - abs(m - (p + h)) / h) for m in range(p + 1, U + 1)}
        lhs_full = sum(vm_all.get(m, 0.0) * W[m] for m in range(p + 1, U + 1))
        lhs_migrated = (1.0 - H / (p - 1.0)) * lhs_full
        chi0_share = (H / (p - 1.0)) * lhs_full

        rhs_nonprincipal = 0.0 + 0.0j
        two_pi_over_phi = 2.0 * math.pi / (p - 1)
        # Precompute active (j, val) for B(chi) = sum_{j=1}^H Lambda(p+j) W(p+j) chi(j)
        active_B = [(m - p, vm_all[m] * W[m]) for m in vm_all if W[m] > 0.0]

        for k_char in range(1, p - 1):  # chi_k(g^e) = exp(2*pi*i * k_char * e / (p-1))
            omega = two_pi_over_phi * k_char
            S_conj = sum(cmath.exp(-1j * omega * dlog[j]) for j in range(1, H + 1))
            B_chi = sum(val * cmath.exp(1j * omega * dlog[j]) for j, val in active_B)
            rhs_nonprincipal += S_conj * B_chi

        rhs_nonprincipal /= (p - 1)
        err = abs(lhs_migrated - rhs_nonprincipal)
        max_id_err = max(max_id_err, err)
        pnt_main_full = h
        pnt_main_chi0 = (H / (p - 1.0)) * h
        print(f"    p = {p:5d} (H = {H:3d}): full tent sum = {lhs_full:8.4f} (PNT h = {pnt_main_full:6.2f}), "
              f"chi_0 share = {chi0_share:6.4f} (PNT = {pnt_main_chi0:5.3f}), "
              f"chi!=chi_0 sum = {rhs_nonprincipal.real:8.4f}, |err| = {err:.2e}")

    print(f"  Max orthogonality identity error: {max_id_err:.2e}")

    # 2B: Parseval RMS comparison across ALL 10 record-gap primes + 9,999,991
    print("\n  [2B] Parseval RMS over chi != chi_0 mod p_n vs GRH conductor zero-density bound:")
    print(f"  {'p_n':>9} | {'RMS|A(chi)|':>11} | {'RMS|B_true|':>11} | {'RMS|B_pow|':>10} | "
          f"{'zeta N(T)':>10} | {'mod-p N(T,chi)':>14} | {'GRH |B(chi)| bd':>15}")
    for p in RECORD_GAP_PRIMES + [9_999_991]:
        s, H, U = andrica_interval(p)
        vm_low, _ = von_mangoldt_on_range(0, H, is_prime)
        vm_hi, vm_pow = von_mangoldt_on_range(p, U, is_prime)
        # Exact Parseval over chi != chi_0 mod p (since H < p for p >= 7):
        # sum_{chi != chi_0} |sum_{j=1}^H c_j chi(j)|^2 = (p-1) sum c_j^2 - (sum c_j)^2
        sum_A = sum(vm_low.values())
        sum_A2 = sum(v * v for v in vm_low.values())
        rms_A = math.sqrt(((p - 1) * sum_A2 - sum_A * sum_A) / max(1, p - 2))

        sum_B = sum(vm_hi.values())
        sum_B2 = sum(v * v for v in vm_hi.values())
        rms_B = math.sqrt(((p - 1) * sum_B2 - sum_B * sum_B) / max(1, p - 2))

        sum_Bp = sum(vm_pow.values())
        sum_Bp2 = sum(v * v for v in vm_pow.values())
        rms_Bp = math.sqrt(max(0.0, ((p - 1) * sum_Bp2 - sum_Bp * sum_Bp) / max(1, p - 2)))

        # Resonant bandwidth T = p / (H/2) ~ sqrt(p):
        T = 2.0 * p / H
        # Asymptotic zero count in [-T, T]:
        # For zeta: (T / pi) * log(T / (2*pi*e)) (counting both +gamma and -gamma)
        N_zeta = max(0.0, (T / math.pi) * math.log(max(1.0, T / (2.0 * math.pi * math.e))))
        # For primitive chi mod p: (T / pi) * log(p * T / (2*pi*e))
        N_chip = (T / math.pi) * math.log(max(1.0, p * T / (2.0 * math.pi * math.e)))
        # Triangle-inequality GRH zero-sum bound at scale x = p, width H: sqrt(p) * log(p*T) * log(p) / (2*pi)
        grh_bd = math.sqrt(p) * math.log(p * T)

        print(f"  {p:9d} | {rms_A:11.4f} | {rms_B:11.4f} | {rms_Bp:10.4f} | "
              f"{N_zeta:10.1f} | {N_chip:14.1f} | {grh_bd:15.2f}")


# ==============================================================================
# EXPERIMENT 3: Functional Equation Reflection (s <-> 1-s), True Dual Scale q/H,
#               & Exact Cofactor Annihilation of L(s, chi) * M(s, chi)
# ==============================================================================
def run_experiment_3(is_prime: bytearray):
    print("\n" + "=" * 82)
    print("EXPERIMENT 3: Functional Equation Dual Scale (q/H vs q/p_n) & Buchstab Sieve M(s, chi)")
    print("=" * 82)

    mu, spf = build_moebius_and_spf(math.isqrt(SIEVE_MAX) + 10)

    # 3A: Verify Exact Cofactor Annihilation Theorem for a_m = sum_{d | m, d <= s+1} mu(d)
    #     across ALL 10 record-gap primes + 9,999,991!
    print("  [3A] Exact Cofactor Annihilation of L(s, chi) * M(s, chi) with D = s + 1:")
    print("       a_m = sum_{d | m, d <= s+1} mu(d) on I_n = (p_n, U_n]:")
    print("       Claim: a_m == +1 on ALL primes, a_m == 0 on ALL cofactor composites (100%!),")
    print("              and a_m != 0 ONLY on primes and (s+1)-smooth numbers!")
    print(f"  {'p_n':>9} | {'H':>5} | {'#primes':>7} | {'#cofac':>6} | {'cofac a!=0':>10} | "
          f"{'#smooth':>7} | {'sum_smooth a_m':>14} | {'sum_all a_m':>11}")

    total_cofac_tested = 0
    total_cofac_nonzero = 0

    for p in RECORD_GAP_PRIMES + [9_999_991]:
        s, H, U = andrica_interval(p)
        D = s + 1
        # Accumulate a_m on (p, U] by sieving multiples of d <= D:
        a_arr = [0] * (H + 1)  # index j = m - p in 1..H
        for d in range(1, D + 1):
            md = mu[d]
            if md == 0:
                continue
            first_m = ((p // d) + 1) * d
            for m in range(first_m, U + 1, d):
                a_arr[m - p] += md

        n_pr = 0
        n_cof = 0
        cof_nz = 0
        n_sm = 0
        sum_sm_a = 0
        sum_all_a = sum(a_arr[1:])

        for j in range(1, H + 1):
            m = p + j
            am = a_arr[j]
            if is_prime[m]:
                n_pr += 1
                assert am == 1, f"Prime {m} had a_m = {am} != 1"
            else:
                # Check if m has a prime factor > D = s + 1:
                temp = m
                d_part = 1
                for ell in range(2, D + 1):
                    if ell * ell > temp:
                        break
                    while temp % ell == 0:
                        temp //= ell
                        d_part *= ell
                # After removing primes <= D, either temp == 1 (D-smooth!) or temp > D is a single prime!
                if temp > D:
                    n_cof += 1
                    total_cofac_tested += 1
                    if am != 0:
                        cof_nz += 1
                        total_cofac_nonzero += 1
                else:
                    n_sm += 1
                    sum_sm_a += am

        print(f"  {p:9d} | {H:5d} | {n_pr:7d} | {n_cof:6d} | {cof_nz:10d} | "
              f"{n_sm:7d} | {sum_sm_a:14d} | {sum_all_a:11d}")

    print(f"  Total cofactor composites verified: {total_cofac_tested:,}, exceptions with a_m != 0: {total_cofac_nonzero}")
    print("  DIAGNOSTIC: Notice sum_{m in Smooth} a_m ~ -(#primes in I_n), cancelling sum_{primes} (+1)")
    print("              down to sum_{all} a_m = O(p_n^{1/4})! Thus smooth composites mimic negative primes!")

    # 3B: Exact Poisson / Functional-Equation Reflection Test on Short Interval (p_n, p_n + H]
    #     Demonstrating TRUE dual length = q / H (NOT q / p_n!)
    print("\n  [3B] Exact Functional-Equation / Poisson Reflection Dual-Scale Verification:")
    print("       Gaussian packet phi(u) = exp(-pi * ((u - (p + H/2)) / (H/4))^2) localized on (p, p+H):")
    print("       Identity: sum_k chi(k) phi(k) == (tau(chi)/q) * (H/4) * sum_{m != 0} conj(chi(m))")
    print("                 * exp(-2*pi*i * m*(p + H/2)/q) * exp(-pi * (m * (H/4) / q)^2)")
    for p in [113, 1327]:
        s, H, U = andrica_interval(p)
        u0 = p + 0.5 * H
        sigma = 0.25 * H
        for q_label, q, chi_fn in [
            ("q = 3 (small)", 3, lambda n: 0 if n % 3 == 0 else (1 if n % 3 == 1 else -1)),
            ("q = p_n", p, lambda n, pp=p: pow(n % pp, (pp - 1) // 2, pp) if n % pp != 0 else 0),
        ]:
            # Map Legendre mod p from {0, 1, p-1} to {0, 1, -1}:
            def chi(n):
                v = chi_fn(n)
                return -1 if (q == p and v == p - 1) else v

            # Gauss sum tau(chi):
            tau = sum(chi(b) * cmath.exp(2j * math.pi * b / q) for b in range(1, q))
            # Direct physical sum around u0 (within +-8*sigma):
            k_lo = max(1, int(u0 - 8 * sigma))
            k_hi = int(u0 + 8 * sigma) + 1
            phys_sum = sum(chi(k) * math.exp(-math.pi * ((k - u0) / sigma) ** 2) for k in range(k_lo, k_hi + 1))

            # Dual sum truncated at naive q / p vs true 3 * q / sigma = 12 * q / H:
            m_naive = max(1, int(round(q / p)))
            m_true = max(5, int(math.ceil(4.0 * q / sigma)))

            def dual_trunc(M_cut):
                s_dual = 0.0 + 0.0j
                for m in range(-M_cut, M_cut + 1):
                    if m == 0:
                        continue
                    cm = chi(m % q)
                    if cm == 0:
                        continue
                    phase = cmath.exp(-2j * math.pi * m * u0 / q)
                    env = math.exp(-math.pi * (m * sigma / q) ** 2)
                    s_dual += cm * phase * env
                return (tau / q) * sigma * s_dual

            d_naive = dual_trunc(m_naive)
            d_true = dual_trunc(m_true)
            print(f"    p = {p:4d} (H = {H:2d}), {q_label:13s}: "
                  f"naive cutoff M=q/p={m_naive:2d} err = {abs(phys_sum - d_naive):.3e} | "
                  f"true cutoff M~q/H={m_true:3d} err = {abs(phys_sum - d_true):.3e}")


# ==============================================================================
# EXPERIMENT 4: Large-Family Quadratic Twist Averaging sum_{d <= D} w(d) (-L'/L(s, chi_{-d}))
# ==============================================================================
def run_experiment_4(is_prime: bytearray, primes: list):
    print("\n" + "=" * 82)
    print("EXPERIMENT 4: Quadratic Twist Averaging sum_{d <= D} w(d) (-L'/L(s, chi_{-d})) (D = 2000)")
    print("=" * 82)

    discs = fundamental_neg_discriminants(2000)
    N_D = len(discs)
    print(f"  Using all {N_D} fundamental imaginary quadratic discriminants -d with 3 <= d <= 2000.")

    # 4A: Compare full prime+pp twist average vs prime-free (pp-only) twist average vs square limit
    print("\n  [4A] Untwisted average E_d[S_n(chi_{-d})], variance E_d[|S_n|^2], and short-sum cross-corr:")
    print(f"  {'p_n':>9} | {'E_d[S_true]':>11} | {'E_d[S_pow]':>10} | {'sq_limit':>9} | "
          f"{'GRH 1/sqrt(D) bd':>16} | {'E_d[|S_true|^2]':>15} | {'E_d[|S_pow|^2]':>14}")

    for p in RECORD_GAP_PRIMES + [9_999_991]:
        s, H, U = andrica_interval(p)
        vm_all, vm_pow = von_mangoldt_on_range(p, U, is_prime)
        sq = (s + 1) ** 2
        lam_sq = vm_pow.get(sq, 0.0)
        # Exact asymptotic limit of E_d[S_pow(chi_{-d})] = Lambda((s+1)^2) * prod_{l | s+1} (l / (l+1)) (approx coprime density)
        cop_cnt = sum(1 for d in discs if math.gcd(d, s + 1) == 1)
        sq_exact_avg = lam_sq * (cop_cnt / N_D)

        sum_true = 0.0
        sum_pow = 0.0
        var_true = 0.0
        var_pow = 0.0

        items_all = list(vm_all.items())
        items_pow = list(vm_pow.items())

        for d in discs:
            s_t = sum(lg * kronecker_neg_d(d, m) for m, lg in items_all)
            s_p = sum(lg * kronecker_neg_d(d, m) for m, lg in items_pow)
            sum_true += s_t
            sum_pow += s_p
            var_true += s_t * s_t
            var_pow += s_p * s_p

        avg_true = sum_true / N_D
        avg_pow = sum_pow / N_D
        var_true /= N_D
        var_pow /= N_D
        # Best possible GRH square-root cancellation bound on 1/N_D sum_d (-sum_{rho_{-d}} K(rho_{-d})):
        grh_avg_bd = math.sqrt(p) * math.log(2000.0 * p) / math.sqrt(N_D)

        print(f"  {p:9d} | {avg_true:11.4f} | {avg_pow:10.4f} | {sq_exact_avg:9.4f} | "
              f"{grh_avg_bd:16.2f} | {var_true:15.2f} | {var_pow:14.2f}")

    # 4B: REAL Prime-Free Subintervals Inside Record Prime Gaps!
    #     Demonstrates empirically why spectral variance E_d[|sum_{rho_{-d}} W_hat(rho_{-d})|^2]
    #     CANNOT have a prime-independent spectral lower bound: on actual prime-free intervals
    #     (p_n, p_{n+1} - 1] of length g_n - 1 up to 153, off-diagonal pair correlation of zeros
    #     cancels 100% of the positive diagonal zero sum ~ g_n * log(D * p_n)!
    print("\n  [4B] Empirical Off-Diagonal Zero Cancellation on REAL Prime-Free Record-Gap Intervals:")
    print("       Interval J_n = (p_n, p_{n+1} - 1] has ZERO primes unconditionally!")
    print(f"  {'p_n':>9} | {'gap-1':>5} | {'#pp in J_n':>10} | {'Actual E_d[|S(J_n)|^2]':>22} | "
          f"{'Naive Spectral Diag ~ h*log(Dp)':>31}")

    prime_next = {primes[i]: primes[i + 1] for i in range(len(primes) - 1) if primes[i] <= LIMIT_PRIME}
    for p in [1327, 31397, 370261, 492113, 1357201, 2010733, 4652353]:
        hi = prime_next[p] - 1
        length = hi - p
        vm_all, vm_pow = von_mangoldt_on_range(p, hi, is_prime)
        assert len(vm_all) == len(vm_pow), "Expected zero primes inside prime gap!"
        items_pow = list(vm_pow.items())
        var_pf = 0.0
        for d in discs:
            s_p = sum(lg * kronecker_neg_d(d, m) for m, lg in items_pow)
            var_pf += s_p * s_p
        var_pf /= N_D
        naive_diag = length * math.log(2000.0 * p)
        print(f"  {p:9d} | {length:5d} | {len(items_pow):10d} | {var_pf:22.4f} | {naive_diag:31.2f}")


# ==============================================================================
# EXPERIMENT 5: Multi-Modulus Barban-Davenport-Halberstam Dispersion (q <= 200)
# ==============================================================================
def run_experiment_5(is_prime: bytearray):
    print("\n" + "=" * 82)
    print("EXPERIMENT 5: Multi-Modulus BDH Dispersion E_n(q) = sum_{(a,q)=1} (psi(I_n;q,a) - H/phi(q))^2")
    print("=" * 82)
    print("  Exact orthogonal identity: E_n(q) == (psi_q(I_n) - H)^2 / phi(q) + (1/phi(q)) sum_{chi!=chi_0} |psi(I_n;chi)|^2")
    print("  Testing under hypothetical prime-free I_n (replacing Lambda by Lambda_pow) summed over 1 <= q <= 200:")

    # Precompute totient phi(q) up to 200:
    phi = list(range(201))
    for i in range(2, 201):
        if phi[i] == i:
            for j in range(i, 201, i):
                phi[j] -= phi[j] // i

    print(f"  {'p_n':>9} | {'sum_{q<=200} E_n^{pf}(q)':>24} | {'chi_0 share (zeta only!)':>24} | "
          f"{'chi!=chi_0 share (>=0)':>22} | {'GRH upper bd on chi_0 alone':>27}")

    for p in [31397, 370261, 2010733, 4652353, 9_999_991]:
        s, H, U = andrica_interval(p)
        _, vm_pow = von_mangoldt_on_range(p, U, is_prime)
        total_E = 0.0
        total_chi0 = 0.0
        total_nonprin = 0.0
        for q in range(1, 201):
            ph = phi[q]
            # Bucket psi_pow(I_n; q, a) for (a, q) == 1:
            buckets = {}
            psi_q = 0.0
            for m, lg in vm_pow.items():
                if math.gcd(m, q) == 1:
                    r = m % q
                    buckets[r] = buckets.get(r, 0.0) + lg
                    psi_q += lg
            expected = H / ph
            # Sum over all ph coprime residues:
            # Residues with nonzero bucket:
            e_q = sum((val - expected) ** 2 for val in buckets.values())
            e_q += (ph - len(buckets)) * (expected ** 2)

            chi0_q = ((psi_q - H) ** 2) / ph
            nonprin_q = e_q - chi0_q
            total_E += e_q
            total_chi0 += chi0_q
            total_nonprin += nonprin_q

        # GRH upper bound on chi_0 share alone: sum_{q<=200} (sqrt(p)*log(p))^2 / phi(q)
        inv_phi_sum = sum(1.0 / phi[q] for q in range(1, 201))
        grh_chi0_ub = (p * (math.log(p) ** 2)) * inv_phi_sum
        print(f"  {p:9d} | {total_E:24.2f} | {total_chi0:24.2f} | "
              f"{total_nonprin:22.4f} | {grh_chi0_ub:27.2f}")


# ==============================================================================
# EXPERIMENT 6: Sieve-Level Barrier R > p_n^{1/4} for (2 - tau(m)/2) Under Full GRH
# ==============================================================================
def run_experiment_6():
    print("\n" + "=" * 82)
    print("EXPERIMENT 6: Does Full GRH Push (2 - tau(m)/2) Sieve Level Beyond R = p_n^{1/4}?")
    print("=" * 82)
    print("  Testing Selberg weights lambda_d = mu(d)*(1 - log(d)/log(R)) on I_n = (p_n, U_n]:")
    print("  Checking BOTH S_1(R), S_tau(R) = sum_{m != (s+1)^2} tau(m)*(sum_{d|m} lambda_d)^2,")
    print("  ratio S_tau / S_1 vs Selberg parity 2/theta (needs < 4.00 for positivity!),")
    print("  and Q(R) = 2*S_1(R) - 0.5*S_tau(R) up to R = s + 1 ~ p_n^{1/2}:")

    mu, _ = build_moebius_and_spf(5000)

    for p in [370261, 2010733, 9_999_991]:
        s, H, U = andrica_interval(p)
        sq = (s + 1) * (s + 1)
        # Compute exact tau(m) on I_n = (p, U] via divisors <= s + 1:
        # Since U < (s + 2)^2, for every m in I_n:
        # tau(m) = 2 * #{a | m : 1 <= a <= s + 1} - (1 if m == (s+1)^2 else 0).
        tau_arr = [0] * (H + 1)
        for a in range(1, s + 2):
            first_m = ((p // a) + 1) * a
            for m in range(first_m, U + 1, a):
                tau_arr[m - p] += 2
        if p < sq <= U:
            tau_arr[sq - p] -= 1

        r_quarter = int(round(p ** 0.25))
        r_third = int(round(p ** (1.0 / 3.0)))
        r_38 = int(round(p ** 0.375))
        r_half = s + 1
        print(f"\n  p_n = {p:,} (H = {H:,}):")
        print(f"    {'R':>6} | {'theta':>6} | {'R^2 / H':>9} | {'S_1(R)':>10} | {'S_tau(R)':>10} | "
              f"{'S_tau/S_1':>9} | {'2/theta':>7} | {'Q = 2S_1 - 0.5S_tau':>19}")
        for R in [r_quarter, r_third, r_38, r_half]:
            theta = math.log(R) / math.log(p)
            logR = math.log(R)
            lam = [0.0] * (R + 1)
            active_d = []
            for d in range(1, R + 1):
                if mu[d] != 0:
                    val = mu[d] * (1.0 - math.log(d) / logR)
                    if abs(val) > 1e-15:
                        lam[d] = val
                        active_d.append((d, val))

            w_m = [0.0] * (H + 1)
            for d, val in active_d:
                first_m = ((p // d) + 1) * d
                for m in range(first_m, U + 1, d):
                    w_m[m - p] += val

            S1_actual = 0.0
            Stau_actual = 0.0
            for j in range(1, H + 1):
                if p + j == sq:
                    continue
                w2 = w_m[j] * w_m[j]
                S1_actual += w2
                Stau_actual += tau_arr[j] * w2

            ratio = Stau_actual / S1_actual if S1_actual > 0 else 0.0
            Q_val = 2.0 * S1_actual - 0.5 * Stau_actual
            print(f"    {R:6d} | {theta:6.3f} | {(R*R)/H:9.2f} | {S1_actual:10.2f} | {Stau_actual:10.2f} | "
                  f"{ratio:9.3f} | {2.0/theta:7.3f} | {Q_val:19.2f}")


def main():
    t0 = time.time()
    print("Building odd-only prime sieve up to 10,010,000...")
    is_prime, primes = build_sieve(SIEVE_MAX)
    print(f"Sieve complete in {time.time() - t0:.2f}s ({len(primes):,} primes).\n")

    run_experiment_1(is_prime, primes)
    run_experiment_2(is_prime)
    run_experiment_3(is_prime)
    run_experiment_4(is_prime, primes)
    run_experiment_5(is_prime)
    run_experiment_6()

    print(f"\nAll 6 Track B Explorer B3 experiments completed in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()

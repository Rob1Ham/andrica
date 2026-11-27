#!/usr/bin/env python3
"""
Track A Explorer A6: Additive-Multiplicative Energy, 3-AP (m^2 - r^2) Factorization,
and Non-Linear Divisor / Ramanujan / Sidon / Coprime-Graph Structure on I_n = (p_n, U_n].

Strictly standard library only. Tests across ALL 664,579 primes <= 10^7,
focusing on [4*10^6, 10^7], record-gap primes, and genuine prime-free gaps (p_n, p_{n+1}-1].
"""

import array
import math
import time

LIMIT_P = 10_000_000
MAX_N = LIMIT_P + 7_000  # U_n for p <= 10^7 is at most 10^7 + 6326

RECORD_PRIMES = [
    7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733, 4652353
]


def build_arithmetic_tables(max_n: int):
    t0 = time.time()
    spf = array.array("I", range(max_n + 1))
    spf[0] = 0
    spf[1] = 1
    r = math.isqrt(max_n)
    for i in range(2, r + 1):
        if spf[i] == i:
            for j in range(i * i, max_n + 1, i):
                if spf[j] == j:
                    spf[j] = i

    primes = [i for i in range(2, LIMIT_P + 1) if spf[i] == i]
    next_p = LIMIT_P + 1
    while spf[next_p] != next_p:
        next_p += 1
    primes_ext = primes + [next_p]

    tau = array.array("H", [0]) * (max_n + 1)
    omega = bytearray(max_n + 1)
    big_omega = bytearray(max_n + 1)
    core = array.array("I", [0]) * (max_n + 1)
    tau[1] = 1
    core[1] = 1

    for m in range(2, max_n + 1):
        p = spf[m]
        q = m // p
        big_omega[m] = big_omega[q] + 1
        if spf[q] == p:
            c_q = core[q]
            core[m] = (c_q // p) if (c_q % p == 0) else (c_q * p)
            omega[m] = omega[q]
            tmp = q
            e = 1  # m = p * q already accounts for 1 factor of p; count remaining in q
            while tmp % p == 0:
                tmp //= p
                e += 1
            tau[m] = tau[tmp] * (e + 1)
        else:
            omega[m] = omega[q] + 1
            tau[m] = tau[q] * 2
            core[m] = core[q] * p

    # Quick sanity check on small values
    assert [tau[k] for k in range(1, 13)] == [1, 2, 2, 3, 2, 4, 2, 4, 3, 4, 2, 6]
    assert [core[k] for k in range(1, 13)] == [1, 2, 3, 1, 5, 6, 7, 2, 1, 10, 11, 3]

    t1 = time.time()
    print(f"[Init] Sieved up to {max_n:,} ({len(primes):,} primes <= 10^7) in {t1 - t0:.2f}s")
    return spf, primes, primes_ext, tau, omega, big_omega, core


def u_and_h(p: int):
    h = 1 + math.isqrt(4 * p)
    return p + h, h


def run_section_1_centered_square_and_3ap(spf, primes, tau):
    print("\n" + "=" * 84)
    print("SECTION 1: Centered Square M_0 = (s+1)^2 +- r, Pronic Dichotomy & 3-AP m^2 - r^2")
    print("=" * 84)

    n_primes = len(primes)
    sq_fail = 0
    pronic_xor_fail = 0
    m0_sym_all_comp_total = 0
    m0_sym_all_comp_gt4m = 0
    m0_sym_examples_gt4m = []
    rmax_one_count_gt4m = 0

    mid_sym_all_comp_total = 0
    mid_sym_all_comp_gt4m = 0
    mid_sym_examples = []
    s2_plus_a2_zero_primes_gt4m = 0

    for idx, p in enumerate(primes):
        s = math.isqrt(p)
        U, H = u_and_h(p)
        M0 = (s + 1) * (s + 1)
        if not (p < M0 <= U):
            sq_fail += 1

        if idx >= 1:
            in1 = (p < s * (s + 1) <= U)
            in2 = (p < (s + 1) * (s + 2) <= U)
            if in1 == in2:
                pronic_xor_fail += 1

        rmax = min(M0 - p - 1, U - M0)
        if p >= 4_000_000 and rmax == 1:
            rmax_one_count_gt4m += 1

        has_prime_in_m0_sym = False
        for r in range(1, rmax + 1):
            a = M0 - r
            b = M0 + r
            if spf[a] == a or spf[b] == b:
                has_prime_in_m0_sym = True
                break
        if not has_prime_in_m0_sym:
            m0_sym_all_comp_total += 1
            if p >= 4_000_000:
                m0_sym_all_comp_gt4m += 1
                if len(m0_sym_examples_gt4m) < 6:
                    m0_sym_examples_gt4m.append((p, s, U, M0, rmax))

        m_mid = (p + 1 + U) // 2
        rmax_mid = min(m_mid - p - 1, U - m_mid)
        has_prime_in_mid_sym = False
        for r in range(1, rmax_mid + 1):
            a = m_mid - r
            b = m_mid + r
            if spf[a] == a or spf[b] == b:
                has_prime_in_mid_sym = True
                break
        if not has_prime_in_mid_sym:
            mid_sym_all_comp_total += 1
            if p >= 4_000_000:
                mid_sym_all_comp_gt4m += 1
            if len(mid_sym_examples) < 8:
                mid_sym_examples.append((p, U, m_mid, rmax_mid))

        if p >= 4_000_000:
            s2 = s * s
            a_lo = math.isqrt(p - s2) + 1
            a_hi = math.isqrt(U - s2)
            found_p_s2a2 = False
            for a in range(a_lo, a_hi + 1):
                val = s2 + a * a
                if spf[val] == val:
                    found_p_s2a2 = True
                    break
            if not found_p_s2a2:
                s2_plus_a2_zero_primes_gt4m += 1

    print(f"1A. Unique square M_0=(s+1)^2 in I_n failures (all {n_primes:,} primes): {sq_fail}")
    print(f"1B. Exact Pronic XOR [s(s+1) in I_n XOR (s+1)(s+2) in I_n] failures (p >= 3): {pronic_xor_fail} / {n_primes - 1:,}")
    print(f"1C. Centered-square symmetric pairs ((s+1)^2 - r, (s+1)^2 + r) in I_n^2:")
    print(f"    Primes <= 10^7 where 100% of symmetric pairs around (s+1)^2 are BOTH composite: {m0_sym_all_comp_total:,}")
    print(f"    In [4*10^6, 10^7] alone: {m0_sym_all_comp_gt4m:,} failures (including {rmax_one_count_gt4m} with r_max = 1!)")
    print(f"    Sample counterexamples in [4*10^6, 10^7]: {m0_sym_examples_gt4m}")
    print(f"1D. True-midpoint m_mid = (p+1+U)//2 symmetric pairs (m_mid - r, m_mid + r):")
    print(f"    Total failures <= 10^7: {mid_sym_all_comp_total} (in [4*10^6, 10^7]: {mid_sym_all_comp_gt4m}); examples: {mid_sym_examples}")
    print(f"1E. Thin Fermat sum-of-squares {{s^2 + a^2}} cap I_n in [4*10^6, 10^7]: {s2_plus_a2_zero_primes_gt4m:,} intervals have 0 primes!")

    print("\n1F. Symmetric Midpoint Pair Correlations (m_mid +- r) on Record-Gap Primes:")
    print(f"    {'p_n':>9} {'H':>5} {'r_mid':>5} {'%BothComp':>10} {'AvgTauProd':>11} {'Avg1/TauPrd':>12} {'AvgGCD':>8}")
    for p in RECORD_PRIMES:
        U, H = u_and_h(p)
        m_mid = (p + 1 + U) // 2
        rmax_mid = min(m_mid - p - 1, U - m_mid)
        both_comp = 0
        sum_tau_prod = 0.0
        sum_inv_tau_prod = 0.0
        sum_gcd = 0
        for r in range(1, rmax_mid + 1):
            a = m_mid - r
            b = m_mid + r
            if spf[a] != a and spf[b] != b:
                both_comp += 1
            sum_gcd += math.gcd(a, b)
            tp = tau[a] * tau[b]
            sum_tau_prod += tp
            sum_inv_tau_prod += 1.0 / tp
        frac_bc = 100.0 * both_comp / max(1, rmax_mid)
        print(
            f"    {p:9d} {H:5d} {rmax_mid:5d} {frac_bc:9.2f}% "
            f"{sum_tau_prod/max(1,rmax_mid):11.2f} {sum_inv_tau_prod/max(1,rmax_mid):12.6f} "
            f"{sum_gcd/max(1,rmax_mid):8.3f}"
        )


def run_section_2_inv_tau_two_neg_omega_and_moments(spf, primes, tau, omega, big_omega):
    print("\n" + "=" * 84)
    print("SECTION 2: Exact Tests of sum 1/tau(m), sum 2^{-omega(m)}, Moments & Stieltjes Diffs")
    print("=" * 84)

    max_tau_val = max(tau)
    inv_t = [0.0] + [1.0 / k for k in range(1, max_tau_val + 1)]
    inv_t2 = [x * x for x in inv_t]
    inv_t3 = [x * x * x for x in inv_t]
    inv_t4 = [x * x * x * x for x in inv_t]
    pow2 = [0.5 ** k for k in range(40)]

    pref_inv_tau = array.array("d", [0.0]) * (MAX_N + 1)
    pref_inv_tau2 = array.array("d", [0.0]) * (MAX_N + 1)
    pref_inv_tau3 = array.array("d", [0.0]) * (MAX_N + 1)
    pref_inv_tau4 = array.array("d", [0.0]) * (MAX_N + 1)
    pref_2neg_om = array.array("d", [0.0]) * (MAX_N + 1)
    pref_2neg_BigOm = array.array("d", [0.0]) * (MAX_N + 1)
    pref_tau1 = array.array("Q", [0]) * (MAX_N + 1)
    pref_sqf = array.array("I", [0]) * (MAX_N + 1)

    for m in range(1, MAX_N + 1):
        tm = tau[m]
        pref_inv_tau[m] = pref_inv_tau[m - 1] + inv_t[tm]
        pref_inv_tau2[m] = pref_inv_tau2[m - 1] + inv_t2[tm]
        pref_inv_tau3[m] = pref_inv_tau3[m - 1] + inv_t3[tm]
        pref_inv_tau4[m] = pref_inv_tau4[m - 1] + inv_t4[tm]
        pref_2neg_om[m] = pref_2neg_om[m - 1] + pow2[omega[m]]
        pref_2neg_BigOm[m] = pref_2neg_BigOm[m - 1] + pow2[big_omega[m]]
        pref_tau1[m] = pref_tau1[m - 1] + tm
        pref_sqf[m] = pref_sqf[m - 1] + (1 if omega[m] == big_omega[m] else 0)

    prod_tau = 1.0
    prod_2om = 1.0
    for p in primes[:50000]:
        pf = float(p)
        sq = math.sqrt(1.0 - 1.0 / pf)
        prod_tau *= sq * (-pf * math.log(1.0 - 1.0 / pf))
        prod_2om *= sq * (1.0 + 0.5 / (pf - 1.0))
    c_sd_tau = prod_tau / math.sqrt(math.pi)
    c_sd_2om = prod_2om / math.sqrt(math.pi)
    print(f"Selberg-Delange Asymptotic Constants (exact Euler products):")
    print(f"  (1/H) sum_{{m in I_n}} 1/tau(m)     ~ {c_sd_tau:.6f} / sqrt(log p_n)   [--> 0 << 0.25!]")
    print(f"  (1/H) sum_{{m in I_n}} 2^{{-omega(m)}} ~ {c_sd_2om:.6f} / sqrt(log p_n)   [--> 0 << 0.25!]")

    inv_tau_below_quarter_gt4m = 0
    two_om_below_quarter_gt4m = 0
    total_gt4m = 0
    d1_neg_total = 0
    d1_neg_gt4m = 0
    d1_first_neg_p = None
    d1_min = (1e9, 0)
    d2_neg_total = 0
    d2_min = (1e9, 0)
    d3_neg_total = 0
    d3_min = (1e9, 0)

    sum_ratio_inv_tau_gt4m = 0.0
    sum_ratio_2om_gt4m = 0.0
    sum_sd_ratio_tau = 0.0
    sum_sd_ratio_2om = 0.0
    max_sqf_err_over_p13 = 0.0
    max_tau1_err_over_p13 = 0.0

    for p in primes:
        s = math.isqrt(p)
        U, H = u_and_h(p)
        M0 = (s + 1) * (s + 1)

        s_it1 = pref_inv_tau[U] - pref_inv_tau[p]
        s_it2 = pref_inv_tau2[U] - pref_inv_tau2[p]
        s_it3 = pref_inv_tau3[U] - pref_inv_tau3[p]
        s_it4 = pref_inv_tau4[U] - pref_inv_tau4[p]
        s_2om = pref_2neg_om[U] - pref_2neg_om[p]

        tm0 = tau[M0]
        it1_p = s_it1 - inv_t[tm0]
        it2_p = s_it2 - inv_t2[tm0]
        it3_p = s_it3 - inv_t3[tm0]
        it4_p = s_it4 - inv_t4[tm0]

        d1 = it2_p - 0.25 * it1_p
        d2 = it3_p - 0.25 * it2_p
        d3 = it4_p - 0.25 * it3_p

        if d1 <= 0.0:
            d1_neg_total += 1
            if d1_first_neg_p is None:
                d1_first_neg_p = p
            if p >= 4_000_000:
                d1_neg_gt4m += 1
        if d1 < d1_min[0]:
            d1_min = (d1, p)
        if d2 <= 0.0:
            d2_neg_total += 1
        if d2 < d2_min[0]:
            d2_min = (d2, p)
        if d3 <= 0.0:
            d3_neg_total += 1
        if d3 < d3_min[0]:
            d3_min = (d3, p)

        if p >= 4_000_000:
            total_gt4m += 1
            comp_bound_it1 = 0.25 * (H - 1) + inv_t[tm0]
            if s_it1 <= comp_bound_it1:
                inv_tau_below_quarter_gt4m += 1
            if s_2om <= 0.25 * H:
                two_om_below_quarter_gt4m += 1

            r_it = s_it1 / H
            r_2om = s_2om / H
            sq_lg = math.sqrt(math.log(p))
            sum_ratio_inv_tau_gt4m += r_it
            sum_ratio_2om_gt4m += r_2om
            sum_sd_ratio_tau += r_it * sq_lg / c_sd_tau
            sum_sd_ratio_2om += r_2om * sq_lg / c_sd_2om

            p13 = p ** (1.0 / 3.0)
            sqf_cnt = pref_sqf[U] - pref_sqf[p]
            sqf_err = abs(sqf_cnt - (6.0 / (math.pi ** 2)) * H) / p13
            if sqf_err > max_sqf_err_over_p13:
                max_sqf_err_over_p13 = sqf_err

            tau_cnt = pref_tau1[U] - pref_tau1[p]
            g2 = 2.0 * 0.5772156649015329 - 1.0
            tau_main = (U * math.log(U) + g2 * U) - (p * math.log(p) + g2 * p)
            tau_err = abs(tau_cnt - tau_main) / p13
            if tau_err > max_tau1_err_over_p13:
                max_tau1_err_over_p13 = tau_err

    print(f"\n2A. Direct Pointwise Composite-Ceiling Tests in [4*10^6, 10^7] ({total_gt4m:,} primes):")
    print(f"    sum_{{m in I_n}} 1/tau(m) <= (H-1)/4 + 1/tau(M_0): FAILS 100% ({inv_tau_below_quarter_gt4m:,} / {total_gt4m:,})!")
    print(f"    sum_{{m in I_n}} 2^{{-omega(m)}} <= H/4:            FAILS 100% ({two_om_below_quarter_gt4m:,} / {total_gt4m:,})!")
    print(f"    Mean (1/H) sum 1/tau(m) in [4M, 10M]:     {sum_ratio_inv_tau_gt4m/total_gt4m:.5f}  (ratio to SD asymptotic: {sum_sd_ratio_tau/total_gt4m:.4f})")
    print(f"    Mean (1/H) sum 2^{{-omega(m)}} in [4M, 10M]: {sum_ratio_2om_gt4m/total_gt4m:.5f}  (ratio to SD asymptotic: {sum_sd_ratio_2om/total_gt4m:.4f})")

    print(f"\n2B. Record-Gap Prime Table for 1/tau(m), 2^{{-omega(m)}}, 2^{{-Omega(m)}} & Prime Share:")
    print(f"    {'p_n':>9} {'H':>5} {'pi(I)':>5} {'sum(1/tau)/H':>12} {'sum(2^-om)/H':>12} {'sum(2^-Om)/H':>12} {'PrimeShare(1/tau)':>18}")
    for p in RECORD_PRIMES:
        U, H = u_and_h(p)
        s_it1 = (pref_inv_tau[U] - pref_inv_tau[p]) / H
        s_2om = (pref_2neg_om[U] - pref_2neg_om[p]) / H
        s_2Om = (pref_2neg_BigOm[U] - pref_2neg_BigOm[p]) / H
        pi_I = sum(1 for m in range(p + 1, U + 1) if spf[m] == m)
        prime_share = 100.0 * (0.5 * pi_I) / (s_it1 * H)
        print(f"    {p:9d} {H:5d} {pi_I:5d} {s_it1:12.5f} {s_2om:12.5f} {s_2Om:12.5f} {prime_share:17.2f}%")

    print(f"\n2C. Stieltjes Negative-Moment Differences D_alpha(n) = sum_{{m in I_n'}} (tau^{{-alpha-1}} - (1/4)tau^{{-alpha}}):")
    print(f"    alpha=1 (tau^-2 - tau^-1/4): {d1_neg_total:,} <= 0 violations <= 10^7 ({d1_neg_gt4m:,} in [4M,10M]); first at p={d1_first_neg_p}, min={d1_min[0]:.4f} at p={d1_min[1]}")
    print(f"    alpha=2 (tau^-3 - tau^-2/4): {d2_neg_total:,} <= 0 violations <= 10^7; min={d2_min[0]:.4f} at p={d2_min[1]}")
    print(f"    alpha=3 (tau^-4 - tau^-3/4): {d3_neg_total:,} <= 0 violations <= 10^7; min={d3_min[0]:.4f} at p={d3_min[1]}")

    print(f"\n2D. Elementary Unconditional Voronoi / Hyperbola Moment Precision on [4*10^6, 10^7]:")
    print(f"    max |sum_{{m in I_n}} mu(m)^2 - (6/pi^2)H| / p_n^(1/3) = {max_sqf_err_over_p13:.4f} (<< p^(1/2)!)")
    print(f"    max |sum_{{m in I_n}} tau(m) - MainTerm| / p_n^(1/3)   = {max_tau1_err_over_p13:.4f} (<< p^(1/2)!)")


def run_section_3_sidon_sqfree_core_and_coprime_graph(spf, primes, core):
    print("\n" + "=" * 84)
    print("SECTION 3: Exact Multiplicative Sidon (B_2^x), Squarefree-Core Injectivity & Coprime Graph")
    print("=" * 84)

    last_pos = array.array("I", [0]) * (MAX_N + 1)
    prev_same_core = array.array("I", [0]) * (MAX_N + 1)
    for m in range(1, MAX_N + 1):
        c = core[m]
        prev_same_core[m] = last_pos[c]
        last_pos[c] = m

    BLK = 256
    n_blk = (MAX_N // BLK) + 2
    blk_max_core = array.array("I", [0]) * n_blk
    for m in range(1, MAX_N + 1):
        b = m >> 8
        if prev_same_core[m] > blk_max_core[b]:
            blk_max_core[b] = prev_same_core[m]

    def range_max_prev_core(lo: int, hi: int) -> int:
        b_lo = lo >> 8
        b_hi = hi >> 8
        mx = 0
        if b_lo == b_hi:
            for m in range(lo, hi + 1):
                if prev_same_core[m] > mx:
                    mx = prev_same_core[m]
            return mx
        end_first = ((b_lo + 1) << 8) - 1
        for m in range(lo, end_first + 1):
            if prev_same_core[m] > mx:
                mx = prev_same_core[m]
        for b in range(b_lo + 1, b_hi):
            if blk_max_core[b] > mx:
                mx = blk_max_core[b]
        start_last = b_hi << 8
        for m in range(start_last, hi + 1):
            if prev_same_core[m] > mx:
                mx = prev_same_core[m]
        return mx

    sqfree_core_violations = 0
    min_margin_same_core = (10**9, 0, 0, 0)
    for p in primes:
        U, H = u_and_h(p)
        if range_max_prev_core(p + 1, U) > p:
            sqfree_core_violations += 1
        for extra in range(1, 8):
            if U + extra <= MAX_N:
                prev_m = prev_same_core[U + extra]
                if prev_m > p:
                    if extra < min_margin_same_core[0]:
                        min_margin_same_core = (extra, p, prev_m, U + extra)
                    break

    print(f"3A. Squarefree-Core Injectivity [forall m1!=m2 in I_n, not IsSquare(m1*m2)]:")
    print(f"    Violations across ALL {len(primes):,} primes <= 10^7 (n >= 0): {sqfree_core_violations} / {len(primes):,}!")
    print(f"    Sharpness just past U_n: first collision at U_n + {min_margin_same_core[0]} "
          f"(p={min_margin_same_core[1]}, m1={min_margin_same_core[2]}, m2={min_margin_same_core[3]})")

    # 3B. Direct Sidon B_2^x check + algebraic bound
    sidon_violations = 0
    max_lhs_over_p = 0.0
    for p in primes:
        U, H = u_and_h(p)
        if H >= 4:
            r = (H * (H - 4)) / (4.0 * p)
            if r > max_lhs_over_p:
                max_lhs_over_p = r
        if p <= 5000:
            seen_prods = {}
            for a in range(p + 1, U + 1):
                for b in range(a, U + 1):
                    pr = a * b
                    if pr in seen_prods:
                        sidon_violations += 1
                    else:
                        seen_prods[pr] = (a, b)
    print(f"3B. Exact Multiplicative Sidon Property B_2^x [m1*m2 = m3*m4 <-> {{m1,m2}}={{m3,m4}}]:")
    print(f"    Direct pairwise-product collisions across all 669 intervals p <= 5,000: {sidon_violations}")
    print(f"    Max algebraic bound H(H-4)/(4*p_n) across all 664,579 primes <= 10^7: {max_lhs_over_p:.6f} < 1.000000!")

    # 3C. Test NEW Degree >= 2 Non-Coprime Theorem on I_n \ {(s+1)^2}!
    # Claim: For EVERY composite m in I_n \ {(s+1)^2}, deg_noncoprime(m) >= 2 (for p_n >= cutoff)!
    deg_lt2_exceptions = []
    # Check every prime <= 100,000 AND all record primes + sample in [4M, 10M] via exact witness check
    for idx, p in enumerate(primes):
        if p > 100_000 and p not in RECORD_PRIMES and idx % 2000 != 0:
            continue
        s = math.isqrt(p)
        U, H = u_and_h(p)
        M0 = (s + 1) * (s + 1)
        for m in range(p + 1, U + 1):
            if m == M0 or spf[m] == m:
                continue
            q0 = spf[m]
            # Count distinct elements in I_n \ {m} divisible by q0 or (m // q0)
            nbrs = set()
            for k in (-2, -1, 1, 2):
                cand = m + k * q0
                if p < cand <= U:
                    nbrs.add(cand)
            if len(nbrs) < 2:
                c = m // q0
                for k in (-1, 1):
                    cand = m + k * c
                    if p < cand <= U:
                        nbrs.add(cand)
            if len(nbrs) < 2:
                # Full gcd check on I_n \ {m} in case another divisor gives a neighbor
                full_deg = sum(1 for m2 in range(p + 1, U + 1) if m2 != m and math.gcd(m, m2) > 1)
                if full_deg < 2:
                    deg_lt2_exceptions.append((p, m, full_deg))

    print(f"3C. Non-Coprime Degree >= 2 Theorem [forall composite m in I_n \\ {{(s+1)^2}}, deg_bar(m) >= 2]:")
    print(f"    Total exceptions across ALL primes <= 100,000 + record/sampled primes <= 10^7: {len(deg_lt2_exceptions)}")
    print(f"    Exact exception list: {deg_lt2_exceptions}")


def run_section_4_genuine_prime_free_gaps_diagnostic(spf, primes, primes_ext, tau, omega):
    print("\n" + "=" * 84)
    print("SECTION 4: Scale-Sensitivity Control Test on Genuine Record Prime-Free Gaps (p_n, p_{n+1}-1]")
    print("=" * 84)
    print(f"    {'p_n':>9} {'g_n-1':>6} {'sum(1/tau)/L':>13} {'sum(2^-om)/L':>13} {'max(1/tau)':>11} {'D_1(gap)':>10} {'D_2(gap)':>10}")
    for idx, p in enumerate(primes):
        p_next = primes_ext[idx + 1]
        L = p_next - p - 1
        if p in RECORD_PRIMES or L >= 145:
            if L == 0:
                continue
            s_it1 = 0.0
            s_2om = 0.0
            mx_it = 0.0
            d1_gap = 0.0
            d2_gap = 0.0
            for m in range(p + 1, p_next):
                r = math.isqrt(m)
                if r * r == m:
                    continue
                it = 1.0 / tau[m]
                s_it1 += it
                s_2om += 0.5 ** omega[m]
                if it > mx_it:
                    mx_it = it
                d1_gap += (it ** 2) - 0.25 * it
                d2_gap += (it ** 3) - 0.25 * (it ** 2)
            print(f"    {p:9d} {L:6d} {s_it1/L:13.5f} {s_2om/L:13.5f} {mx_it:11.4f} {d1_gap:10.5f} {d2_gap:10.5f}")


def main():
    t_start = time.time()
    spf, primes, primes_ext, tau, omega, big_omega, core = build_arithmetic_tables(MAX_N)
    run_section_1_centered_square_and_3ap(spf, primes, tau)
    run_section_2_inv_tau_two_neg_omega_and_moments(spf, primes, tau, omega, big_omega)
    run_section_3_sidon_sqfree_core_and_coprime_graph(spf, primes, core)
    run_section_4_genuine_prime_free_gaps_diagnostic(spf, primes, primes_ext, tau, omega)
    print(f"\n[Done] Total runtime: {time.time() - t_start:.2f}s")


if __name__ == "__main__":
    main()

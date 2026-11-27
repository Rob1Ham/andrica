#!/usr/bin/env python3
"""
Track B Explorer B8: High-Frequency (T >= p_n) Integer-Resolving Vaaler Sawtooth,
Kuzmin-Landau / Van der Corput Exponential Sums, Vaughan's Identity & Voronoi Duality
on Gateways 3D / 3I across primes up to 10^7.

Strictly pure Python standard library only.
"""

import array
import itertools
import math
import time


N_PRIME_LIMIT = 10_000_000
N_SIEVE_MAX = 10_007_000  # > counterexampleUpper for all p_n <= 10^7

RECORD_GAP_PRIMES = [
    7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733, 4652353
]

EULER_GAMMA = 0.5772156649015328606
SIX_OVER_PI2 = 6.0 / (math.pi * math.pi)


def build_primes_and_von_mangoldt(limit: int):
    """Fast bytearray sieve for primes and von Mangoldt Lambda up to limit."""
    t0 = time.time()
    is_prime = bytearray(b"\x01") * (limit + 1)
    is_prime[0] = 0
    is_prime[1] = 0
    is_prime[4::2] = bytes((limit - 4) // 2 + 1)
    r = math.isqrt(limit)
    for p in range(3, r + 1, 2):
        if is_prime[p]:
            step = 2 * p
            start = p * p
            is_prime[start::step] = bytes((limit - start) // step + 1)

    primes = [2] + [p for p in range(3, limit + 1, 2) if is_prime[p]]

    # von Mangoldt Lambda array (float64) and prefix Chebyshev psi
    lam = array.array("d", [0.0]) * (limit + 1)
    for p in primes:
        lp = math.log(p)
        pk = p
        while pk <= limit:
            lam[pk] = lp
            pk *= p

    psi_prefix = array.array("d", itertools.accumulate(lam))
    t1 = time.time()
    print(f"[Sieve] Built primes ({len(primes)} <= {limit}) & psi_prefix in {t1 - t0:.2f}s")
    return is_prime, primes, lam, psi_prefix


def build_squarefree_and_mu_small(limit: int, d_max: int):
    """Fast C-slice squarefree indicator up to limit, plus Mobius mu up to d_max."""
    t0 = time.time()
    sqf = bytearray(b"\x01") * (limit + 1)
    sqf[0] = 0
    r = math.isqrt(limit)
    # Mobius mu up to d_max
    mu = array.array("b", [1]) * (d_max + 1)
    mu[0] = 0
    is_p = bytearray(b"\x01") * (r + 1)
    for p in range(2, r + 1):
        if is_p[p]:
            for mult in range(p * p, r + 1, p):
                is_p[mult] = 0
            p2 = p * p
            sqf[p2::p2] = bytes((limit - p2) // p2 + 1)
            if p <= d_max:
                for m in range(p, d_max + 1, p):
                    mu[m] = -mu[m]
                if p2 <= d_max:
                    for m in range(p2, d_max + 1, p2):
                        mu[m] = 0

    sqf_prefix = array.array("I", itertools.accumulate(sqf))
    t1 = time.time()
    print(f"[Sqf] Built squarefree prefix up to {limit} in {t1 - t0:.2f}s")
    return sqf, sqf_prefix, mu


def andrica_params(p: int):
    """Exact integer definitions matching Lean formalization."""
    s = math.isqrt(p)
    H = 1 + math.isqrt(4 * p)
    U = p + H
    D = math.isqrt(U)
    return s, H, U, D


def vaaler_weight(u: float) -> float:
    """Vaaler's Beurling-Selberg weight W_K(u) = pi*u*(1-u)*cot(pi*u) + u for 0 < u < 1."""
    if u <= 0.0:
        return 1.0
    if u >= 1.0:
        return 0.0
    pi_u = math.pi * u
    return pi_u * (1.0 - u) / math.tan(pi_u) + u


def vaaler_sawtooth_diff(U: int, p: int, d: int, K: int) -> float:
    """
    Vaaler polynomial approximation to ({U/d} - {p/d}) = psi_0(U/d) - psi_0(p/d)
    using exact differenced high-frequency sines:
      -(1/pi) * sum_{r=1}^K (W_K(r/(K+1)) / r) * [sin(2*pi*r*U/d) - sin(2*pi*r*p/d)]
    where sin(2*pi*r*(p+H)/d) - sin(2*pi*r*p/d) = 2*sin(pi*r*H/d)*cos(2*pi*r*(p+H/2)/d).
    """
    H = U - p
    mid = p + 0.5 * H
    acc = 0.0
    inv_K1 = 1.0 / (K + 1)
    pi_H_d = math.pi * H / d
    two_pi_mid_d = 2.0 * math.pi * mid / d
    for r in range(1, K + 1):
        w = vaaler_weight(r * inv_K1)
        diff_sin = 2.0 * math.sin(r * pi_H_d) * math.cos(r * two_pi_mid_d)
        acc -= (w / (math.pi * r)) * diff_sin
    return acc


def exact_frac_diff(U: int, p: int, d: int) -> float:
    """Exact ({U/d} - {p/d}) = ((U % d) - (p % d)) / d."""
    return ((U % d) - (p % d)) / d


def compute_hyperbola_quantities(p: int, lam, psi_prefix):
    """
    Exact Gateway 3D & 3I quantities at prime p:
      T1      = psi(U) - psi(p)
      C_cent  = sum_{d=2}^D (psi(U // d) - psi(max(D, p // d)) - H / d)
      F_lam   = sum_{k=2}^D Lambda(k) * ({U/k} - {p/k})
      F_div   = sum_{d=2}^D ({U/d} - {p/d})
      sum_log = sum_{m=p+1}^U log(m)
    """
    s, H, U, D = andrica_params(p)
    T1 = psi_prefix[U] - psi_prefix[p]

    C_cent = 0.0
    F_lam = 0.0
    F_div = 0.0
    harm_sum = 0.0
    mert_sum = 0.0

    for d in range(2, D + 1):
        lo = U // d
        hi_cut = p // d
        if D > hi_cut:
            hi_cut = D
        C_cent += (psi_prefix[lo] - psi_prefix[hi_cut]) - (H / d)
        fd = ((U % d) - (p % d)) / d
        F_div += fd
        harm_sum += 1.0 / d
        ld = lam[d]
        if ld > 0.0:
            F_lam += ld * fd
            mert_sum += ld / d

    # Exact sum_{m=p+1}^U log m using lgamma
    sum_log = math.lgamma(U + 1) - math.lgamma(p + 1)
    return {
        "p": p, "s": s, "H": H, "U": U, "D": D,
        "T1": T1, "C_cent": C_cent, "F_lam": F_lam, "F_div": F_div,
        "harm_sum": harm_sum, "mert_sum": mert_sum, "sum_log": sum_log
    }


def section_1_hyperbola_conservation_and_f_lam(primes, is_prime, lam, psi_prefix):
    print("\n" + "=" * 88)
    print("EXPERIMENT 1: EXACT GATEWAY 3D/3I CONSERVATION LAW & FRACTIONAL-PART SUM F_Lambda(n)")
    print("=" * 88)

    # 1A. Record-gap primes + prime-free subintervals (p, p + g - 1]
    print("\n--- 1A. Record-Gap Primes: Full Andrica Span H vs Genuine Prime-Free Span h = g_n - 1 ---")
    header = (
        f"{'p_n':>9} | {'H':>5} | {'T1/H':>6} | {'C_cent/H':>8} | {'F_lam/H':>8} | "
        f"{'(T1+Cc-Fl)/H':>12} | {'g_n-1':>5} | {'C_cent(h)/h':>11} | {'F_lam(h)/h':>10}"
    )
    print(header)
    print("-" * len(header))

    prime_idx = {p: i for i, p in enumerate(primes) if p <= 5_000_000}

    for p in RECORD_GAP_PRIMES:
        q = compute_hyperbola_quantities(p, lam, psi_prefix)
        H = q["H"]
        D = q["D"]
        lhs_cons = (q["T1"] + q["C_cent"] - q["F_lam"]) / H

        # Genuine prime-free subinterval (p, p + h] where h = p_{n+1} - p_n - 1
        idx = prime_idx[p]
        p_next = primes[idx + 1]
        h = p_next - p - 1
        U_pf = p + h
        D_pf = math.isqrt(U_pf)
        C_pf = 0.0
        F_pf = 0.0
        for d in range(2, D_pf + 1):
            hi_cut = max(D_pf, p // d)
            C_pf += (psi_prefix[U_pf // d] - psi_prefix[hi_cut]) - (h / d)
            ld = lam[d]
            if ld > 0.0:
                F_pf += ld * (((U_pf % d) - (p % d)) / d)

        c_pf_ratio = C_pf / h if h > 0 else 0.0
        f_pf_ratio = F_pf / h if h > 0 else 0.0
        print(
            f"{p:9d} | {H:5d} | {q['T1']/H:6.3f} | {q['C_cent']/H:+8.4f} | "
            f"{q['F_lam']/H:+8.4f} | {lhs_cons:12.5f} | {h:5d} | "
            f"{c_pf_ratio:+11.4f} | {f_pf_ratio:+10.4f}"
        )

    # 1B. Scaling of |F_Lambda(n)| and |F_div(n)| across [4*10^6, 10^7] + full scan stride
    print("\n--- 1B. Scaling of |F_Lambda(n)| & |F_div(n)| Across Primes up to 10^7 ---")
    # Scan every 25th prime in [100, 4M) and every 10th prime in [4M, 10M] + all record gaps
    sample_primes = []
    for i, p in enumerate(primes):
        if p > N_PRIME_LIMIT:
            break
        if p >= 4_000_000:
            if i % 10 == 0:
                sample_primes.append(p)
        elif p >= 100:
            if i % 25 == 0:
                sample_primes.append(p)
    for p in RECORD_GAP_PRIMES:
        if p not in sample_primes:
            sample_primes.append(p)
    sample_primes.sort()

    max_flam_over_H_4M = 0.0
    max_flam_over_p14_log12 = 0.0
    max_flam_over_p25_52 = 0.0
    max_fdiv_over_p14 = 0.0
    max_fdiv_over_p13 = 0.0
    worst_p_flam = 0
    worst_p_fdiv = 0

    sum_corr_x = 0.0
    sum_corr_y = 0.0
    sum_corr_xx = 0.0
    sum_corr_yy = 0.0
    sum_corr_xy = 0.0
    cnt_4M = 0

    for p in sample_primes:
        q = compute_hyperbola_quantities(p, lam, psi_prefix)
        H = q["H"]
        fl = abs(q["F_lam"])
        fd = abs(q["F_div"])
        lp = math.log(p)

        r_p14 = fl / ((p ** 0.25) * math.sqrt(lp))
        r_p25_52 = fl / (p ** (25.0 / 52.0))
        r_div_14 = fd / (p ** 0.25)
        r_div_13 = fd / (p ** (1.0 / 3.0))

        if r_p14 > max_flam_over_p14_log12:
            max_flam_over_p14_log12 = r_p14
            worst_p_flam = p
        if r_p25_52 > max_flam_over_p25_52:
            max_flam_over_p25_52 = r_p25_52
        if r_div_14 > max_fdiv_over_p14:
            max_fdiv_over_p14 = r_div_14
            worst_p_fdiv = p
        if r_div_13 > max_fdiv_over_p13:
            max_fdiv_over_p13 = r_div_13

        if p >= 4_000_000:
            cnt_4M += 1
            if fl / H > max_flam_over_H_4M:
                max_flam_over_H_4M = fl / H
            x_val = (q["T1"] - H) / H
            y_val = q["C_cent"] / H
            sum_corr_x += x_val
            sum_corr_y += y_val
            sum_corr_xx += x_val * x_val
            sum_corr_yy += y_val * y_val
            sum_corr_xy += x_val * y_val

    mean_x = sum_corr_x / cnt_4M
    mean_y = sum_corr_y / cnt_4M
    cov_xy = sum_corr_xy / cnt_4M - mean_x * mean_y
    var_x = sum_corr_xx / cnt_4M - mean_x * mean_x
    var_y = sum_corr_yy / cnt_4M - mean_y * mean_y
    corr = cov_xy / math.sqrt(var_x * var_y)

    print(f"Sampled primes analyzed: {len(sample_primes)} ({cnt_4M} in [4*10^6, 10^7])")
    print(f"Max |F_Lambda(n)| / H in [4*10^6, 10^7]         : {max_flam_over_H_4M:.5f} (vs T45c trivial psi(D)/H ~ 0.50000!)")
    print(f"Max |F_Lambda(n)| / (p^(1/4) * sqrt(log p))    : {max_flam_over_p14_log12:.5f} (at p = {worst_p_flam})")
    print(f"Max |F_Lambda(n)| / p^(25/52) [Uncond AB bnd]  : {max_flam_over_p25_52:.5f}")
    print(f"Max |F_div(n)|    / p^(1/4)                    : {max_fdiv_over_p14:.5f} (at p = {worst_p_fdiv})")
    print(f"Max |F_div(n)|    / p^(1/3)   [vdC (1/2,1/2)]  : {max_fdiv_over_p13:.5f}")
    print(f"Pearson corr((T1 - H)/H, C_cent/H) in [4M,10M] : {corr:+.6f} (anti-correlation from T1 + C_cent = H + o(H))")


def section_2_vaaler_high_freq_sawtooth(lam):
    print("\n" + "=" * 88)
    print("EXPERIMENT 2: INTEGER-RESOLVING VAALER SAWTOOTH (T_eff = 2*pi*r*p/d >= 2*pi*sqrt(p))")
    print("=" * 88)

    test_primes = [31397, 370261, 2010733, 4652353]
    K_list = [1, 4, 16, 64]

    print("\n--- 2A. Convergence of Vaaler Sawtooth Sum S_add(K) to Exact F_Lambda(n) & F_div(n) ---")
    print("  Note: {U/d} - {p/d} = (psi*(U/d) - psi*(p/d)) - (1/2)*1_{d | U}  (since p is prime => d !| p for 2<=d<=D)")
    vaaler_bnd_violations = 0
    for p in test_primes:
        s, H, U, D = andrica_params(p)
        exact_flam = sum(lam[d] * exact_frac_diff(U, p, d) for d in range(2, D + 1) if lam[d] > 0.0)
        exact_fdiv = sum(exact_frac_diff(U, p, d) for d in range(2, D + 1))
        jump_lam = -0.5 * sum(lam[d] for d in range(2, D + 1) if U % d == 0)
        jump_div = -0.5 * sum(1 for d in range(2, D + 1) if U % d == 0)
        exact_psistar_lam = exact_flam - jump_lam
        exact_psistar_div = exact_fdiv - jump_div
        print(
            f"\np = {p} (H = {H}, D = {D}, jump_div = {jump_div:+.2f}, jump_lam = {jump_lam:+.3f}, "
            f"T_eff(r=1, d=D) = {2*math.pi*p/D:.1f}, T_eff(r=64, d=2) = {64*math.pi*p:.1f}):"
        )
        print(f"  Exact psi*_Lam = {exact_psistar_lam:+.4f} (F_Lam = {exact_flam:+.4f}),  Exact psi*_div = {exact_psistar_div:+.4f} (F_div = {exact_fdiv:+.4f})")
        for K in K_list:
            approx_flam = 0.0
            approx_fdiv = 0.0
            fejer_maj_div = 0.0
            inv_K1 = 1.0 / (K + 1)
            for d in range(2, D + 1):
                v = vaaler_sawtooth_diff(U, p, d, K)
                approx_fdiv += v
                if lam[d] > 0.0:
                    approx_flam += lam[d] * v
                # Exact Vaaler Fejer majorant at U/d and p/d: (1/(2(K+1))) * [F_K(U/d) + F_K(p/d)]
                fk = 2.0  # r = 0 term for U/d and p/d
                for r in range(1, K + 1):
                    w_f = 1.0 - r * inv_K1
                    fk += 2.0 * w_f * (math.cos(2.0 * math.pi * r * U / d) + math.cos(2.0 * math.pi * r * p / d))
                fejer_maj_div += 0.5 * inv_K1 * fk
            err_lam = abs(approx_flam - exact_psistar_lam)
            err_div = abs(approx_fdiv - exact_psistar_div)
            if err_div > fejer_maj_div + 1e-9:
                vaaler_bnd_violations += 1
            print(
                f"  K = {K:3d} (dx ~ 1/{K:<3d}): S_add_Lam = {approx_flam:+8.4f} (|err*| = {err_lam:6.3f}, |err*|/H = {err_lam/H:.5f}) | "
                f"S_add_div = {approx_fdiv:+8.4f} (|err*| = {err_div:6.3f} <= VaalerMaj = {fejer_maj_div:6.2f})"
            )
    print(f"  Vaaler exact Beurling-Selberg majorant violations: {vaaler_bnd_violations}")

    # 2B. Dyadic Exponential Sum Cancellation: Smooth (a_d = 1) vs Rough (a_d = Lambda(d))
    print("\n--- 2B. Dyadic Exponential Sum |sum_{d in (N, 2N]} a_d (e(r U/d) - e(r p/d))| at p = 4,652,353 ---")
    p = 4652353
    s, H, U, D = andrica_params(p)
    print(f"p = {p}, H = {H}, D = {D} (~ sqrt(p)):")
    print(f"{'Band (N,2N]':>15} | {'r':>3} | {'|S_smooth|':>10} | {'vdC (rp/N)^0.5':>14} | {'|S_Lambda|':>10} | {'N*log(2N)':>10}")
    print("-" * 76)
    N = 32
    while N <= D // 2:
        hi = min(D, 2 * N)
        for r in (1, 4):
            re_s = 0.0
            im_s = 0.0
            re_l = 0.0
            im_l = 0.0
            for d in range(N + 1, hi + 1):
                a1 = 2.0 * math.pi * r * U / d
                a0 = 2.0 * math.pi * r * p / d
                dc = math.cos(a1) - math.cos(a0)
                ds = math.sin(a1) - math.sin(a0)
                re_s += dc
                im_s += ds
                ld = lam[d]
                if ld > 0.0:
                    re_l += ld * dc
                    im_l += ld * ds
            mag_s = math.hypot(re_s, im_s)
            mag_l = math.hypot(re_l, im_l)
            vdc_ref = math.sqrt(r * p / N)
            triv_l = (hi - N) * math.log(hi)
            print(f"({N:4d}, {hi:4d}]   | {r:3d} | {mag_s:10.3f} | {vdc_ref:14.3f} | {mag_l:10.3f} | {triv_l:10.1f}")
        N *= 4


def section_3_vaughan_dispersion_and_grh_gauss(primes, lam):
    print("\n" + "=" * 88)
    print("EXPERIMENT 3: EXPONENT-PAIR / CAUCHY-SCHWARZ BARRIER AT theta=1/2 & GRH GAUSS TWISTS")
    print("=" * 88)

    # 3A. Exponent-Pair Table for Smooth Type-I vs Rough Type-II across Width Exponent theta (H = p^theta)
    print("\n--- 3A. Analytic Phase Diagram: Smooth Divisor Error vs Vaughan Type-II Overlap Window [p^(1-theta), p^theta] ---")
    exp_pairs = [
        ("van der Corput B", 0.5, 0.5),
        ("Weyl-vdC AB", 1.0 / 6.0, 2.0 / 3.0),
        ("van der Corput A^2B", 1.0 / 14.0, 11.0 / 14.0),
        ("Rankin-optimized", 0.1645, 0.6515),
        ("Bourgain (2017)", 13.0 / 84.0, 55.0 / 84.0),
    ]
    for name, kap, lam_ep in exp_pairs:
        # Smooth hyperbola at N_d = p^(1/2): p^((kap + lam)/(2*(1 + kap)))
        smooth_exp = (kap + lam_ep) / (2.0 * (1.0 + kap))
        print(f"  Exponent pair {name:<20} ({kap:.4f}, {lam_ep:.4f}) -> Smooth N_d<=p^(1/2) error exponent: p^{smooth_exp:.5f} (<< p^0.50000)")

    print("\n  Cauchy-Schwarz Type-II Bilinear Window for d*k in (p, p + p^theta] (d ~ M, k ~ p/M):")
    for theta, label in [(7.0/12.0, "Huxley 7/12"), (0.55, "Heath-Brown-Iwaniec 11/20"),
                         (0.525, "Baker-Harman-Pintz 0.525"), (0.500, "Andrica 1/2 (CRITICAL)")]:
        lo_m = 1.0 - theta
        hi_m = theta
        gap = hi_m - lo_m
        print(f"    theta = {theta:.4f} ({label:<26}): CS overlap M in [p^{lo_m:.4f}, p^{hi_m:.4f}], width = {gap:+.4f}")

    # 3B. Additive / Gauss-Sum Twist of Lambda(m) on I_n vs GRH Square-Root Error Floor
    print("\n--- 3B. Additive Exponential Sum |sum_{m in I_n} Lambda(m) e(a m / q) - (mu(q)/phi(q)) H| vs sqrt(p) ---")
    test_p = 4652353
    s, H, U, D = andrica_params(test_p)
    sqrt_p = math.sqrt(test_p)
    print(f"At p_n = {test_p}, H = {H}, sqrt(p_n) = {sqrt_p:.2f}:")
    for q in [1, 2, 3, 5, 7, 11, 13, 30]:
        # Average over coprime a mod q
        coprimes = [a for a in range(1, q + 1) if math.gcd(a, q) == 1]
        phi_q = len(coprimes)
        # mu(q)
        temp = q
        mu_q = 1
        for pr in [2, 3, 5, 7, 11, 13]:
            if temp % (pr * pr) == 0:
                mu_q = 0
                break
            if temp % pr == 0:
                mu_q = -mu_q
                temp //= pr
        main_term_mag = abs(mu_q) * H / phi_q
        rms_err_sq = 0.0
        max_err = 0.0
        for a in coprimes:
            re_v = 0.0
            im_v = 0.0
            for m in range(test_p + 1, U + 1):
                lm = lam[m]
                if lm > 0.0:
                    ang = 2.0 * math.pi * ((a * m) % q) / q
                    re_v += lm * math.cos(ang)
                    im_v += lm * math.sin(ang)
            # Subtract Ramanujan main term (mu(q)/phi(q)) * H (real)
            re_err = re_v - (mu_q / phi_q) * H
            err = math.hypot(re_err, im_v)
            rms_err_sq += err * err
            if err > max_err:
                max_err = err
        rms_err = math.sqrt(rms_err_sq / phi_q)
        grh_floor = math.sqrt(q * test_p) * math.log(q * test_p)
        print(
            f"  q = {q:2d} (phi={phi_q:2d}, mu={mu_q:+2d}): |Main| = {main_term_mag:7.2f} | "
            f"Empirical RMS err = {rms_err:7.2f} | Worst GRH char sum sqrt(q*p)*log(qp) = {grh_floor:10.1f}"
        )


def section_4_unconditional_power_saving_theorems(primes, sqf_prefix, mu):
    print("\n" + "=" * 88)
    print("EXPERIMENT 4: SURVIVING < 10k-LOC UNCONDITIONAL POWER-SAVING THEOREMS UP TO 10^7")
    print("=" * 88)

    # 4A. Exact Unconditional O(p_n^(1/3)) Squarefree Theorem Across ALL 664,579 Primes <= 10^7:
    #     |sum_{m in I_n} mu(m)^2 - (6/pi^2)*H| <= B + H/B + U // (B + 1)^2,  B = ceil((4*p_n)^(1/3))
    print("\n--- 4A. Full 664,579-Prime Audit of Explicit Elementary Squarefree Bound ---")
    t0 = time.time()
    violations_sqf = 0
    violations_half_H_4M = 0
    max_ratio_err_over_bnd = 0.0
    max_abs_err_over_p13 = 0.0
    max_abs_err_over_p15 = 0.0
    min_sqf_fraction_4M = 1.0
    worst_p_sqf = 0

    for p in primes:
        if p < 7:
            continue
        H = 1 + math.isqrt(4 * p)
        U = p + H
        exact_sqf = sqf_prefix[U] - sqf_prefix[p]
        main_sqf = SIX_OVER_PI2 * H
        err = abs(exact_sqf - main_sqf)

        # Explicit elementary bound using kummer_inj_aux at B = ceil((4*p)^(1/3))
        B = math.ceil((4.0 * p) ** (1.0 / 3.0))
        # Tighten B_sqf: number of squarefree integers <= B (even B itself already holds!)
        explicit_bnd = B + (H / B) + (U // ((B + 1) * (B + 1)))

        if err > explicit_bnd + 1e-9:
            violations_sqf += 1
        if err / explicit_bnd > max_ratio_err_over_bnd:
            max_ratio_err_over_bnd = err / explicit_bnd
            worst_p_sqf = p

        p13 = p ** (1.0 / 3.0)
        p15 = p ** 0.20
        if err / p13 > max_abs_err_over_p13:
            max_abs_err_over_p13 = err / p13
        if p >= 100_000 and err / p15 > max_abs_err_over_p15:
            max_abs_err_over_p15 = err / p15

        if p >= 4_000_000:
            frac = exact_sqf / H
            if frac < min_sqf_fraction_4M:
                min_sqf_fraction_4M = frac
            # Check explicit lower bound > 0.50 * H above 4M
            if main_sqf - explicit_bnd <= 0.50 * H:
                violations_half_H_4M += 1

    t1 = time.time()
    print(f"Audited ALL {len(primes) - 3} primes in [7, 10^7] in {t1 - t0:.2f}s:")
    print(f"  Violations of |Q(I_n) - (6/pi^2)*H| <= B + H/B + floor(U/(B+1)^2) : {violations_sqf} / {len(primes) - 3}")
    print(f"  Max (|Q(I_n) - (6/pi^2)*H| / explicit_bnd)                         : {max_ratio_err_over_bnd:.5f} (at p = {worst_p_sqf})")
    print(f"  Max |Q(I_n) - (6/pi^2)*H| / p^(1/3) across [7, 10^7]               : {max_abs_err_over_p13:.5f}")
    print(f"  Max |Q(I_n) - (6/pi^2)*H| / p^(1/5) across [10^5, 10^7]            : {max_abs_err_over_p15:.5f}")
    print(f"  Min empirical Q(I_n) / H in [4*10^6, 10^7]                         : {min_sqf_fraction_4M:.5f} (asymptotic 6/pi^2 = {SIX_OVER_PI2:.5f})")
    print(f"  Violations of provable lower bound (6/pi^2)H - explicit_bnd > 0.5H in [4M,10M]: {violations_half_H_4M}")

    # 4B. Exact Discrete Divisor Identity & O(p_n^(1/3) log p_n) Divisor Sum Theorem
    print("\n--- 4B. Exact Symmetric Divisor Identity & Voronoi Square-Frequency Cancellation ---")
    # Build exact tau array up to 10,007,000 via divisor sieve up to sqrt(N_SIEVE_MAX)
    t0 = time.time()
    tau = array.array("H", [0]) * (N_SIEVE_MAX + 1)
    r_max = math.isqrt(N_SIEVE_MAX)
    for d in range(1, r_max + 1):
        tau[d * d] += 1
        for m in range(d * d + d, N_SIEVE_MAX + 1, d):
            tau[m] += 2
    tau_prefix = array.array("Q", itertools.accumulate(tau))
    t1 = time.time()
    print(f"[Tau] Built exact tau & tau_prefix up to {N_SIEVE_MAX} in {t1 - t0:.2f}s")

    # Verify exact identity:
    # For EVERY odd prime p_n >= 3 (s = isqrt(p_n), H = 1 + isqrt(4*p_n), U = p_n + H):
    #   sum_{m in I_n} tau(m) == 2 * sum_{d=1}^{s+1} (U // d - p_n // d) - (3 if p_n < s*(s+1) else 1)
    # on a comprehensive grid + all record gaps + full [9.5M, 10M]
    id_mismatches = 0
    id_checked = 0
    u_square_count = 0
    max_tau_err_over_p13_log = 0.0
    max_tau_err_over_p37_log = 0.0
    max_tau_err_over_p14_log = 0.0
    worst_p_tau = 0

    for idx, p in enumerate(primes):
        s = math.isqrt(p)
        H = 1 + math.isqrt(4 * p)
        U = p + H
        if math.isqrt(U) ** 2 == U:
            u_square_count += 1
        if p < 3:
            continue

        exact_sum_tau = tau_prefix[U] - tau_prefix[p]
        # Main term H * (log p + 2*gamma) checked across ALL 664,578 odd primes <= 10^7!
        lp = math.log(p)
        main_tau = H * (lp + 2.0 * EULER_GAMMA)
        err_tau = abs(exact_sum_tau - main_tau)
        r13 = err_tau / ((p ** (1.0 / 3.0)) * lp)
        r37 = err_tau / ((p ** (3.0 / 7.0)) * lp)
        r14 = err_tau / ((p ** 0.25) * lp)
        if r13 > max_tau_err_over_p13_log:
            max_tau_err_over_p13_log = r13
            worst_p_tau = p
        if r37 > max_tau_err_over_p37_log:
            max_tau_err_over_p37_log = r37
        if r14 > max_tau_err_over_p14_log:
            max_tau_err_over_p14_log = r14

        check_full_sum = (p < 100_000) or (p >= 9_700_000) or (idx % 25 == 0) or (p in RECORD_GAP_PRIMES)
        if check_full_sum:
            id_checked += 1
            hyp_sum = 0
            for d in range(1, s + 2):
                hyp_sum += (U // d) - (p // d)
            corr_term = 3 if p < s * (s + 1) else 1
            pred_exact = 2 * hyp_sum - corr_term
            if exact_sum_tau != pred_exact:
                id_mismatches += 1
                if id_mismatches <= 5:
                    print(f"  MISMATCH at p={p}: exact={exact_sum_tau}, pred={pred_exact}")

    print(f"Checked ALL {len(primes)} primes <= 10^7 for IsSquare(U_n): {u_square_count} / {len(primes)} squares")
    print(f"Verified Exact Symmetric Divisor Identity across {id_checked} primes in [3, 10^7]:")
    print(f"  Exact identity mismatches : {id_mismatches} / {id_checked}")
    print(f"  Max |sum tau - H(log p + 2*gamma)| / (p^(3/7) log p) [Weyl+KL, ALL 664,578 odd p<=10^7] : {max_tau_err_over_p37_log:.5f}")
    print(f"  Max |sum tau - H(log p + 2*gamma)| / (p^(1/3) log p) [vdC B,   ALL 664,578 odd p<=10^7] : {max_tau_err_over_p13_log:.5f} (at p = {worst_p_tau})")
    print(f"  Max |sum tau - H(log p + 2*gamma)| / (p^(1/4) log p) [ALL 664,578 odd p<=10^7]          : {max_tau_err_over_p14_log:.5f}")

    # Voronoi square-frequency phase cancellation check at p = 4,652,353
    p = 4652353
    s, H, U, D = andrica_params(p)
    sqrt_U = math.sqrt(U)
    sqrt_p = math.sqrt(p)
    print(f"\n  Voronoi Differenced Kernel |cos(4*pi*sqrt(k*U) - pi/4) - cos(4*pi*sqrt(k*p) - pi/4)| at p = {p} (sqrt(U)-sqrt(p) = {sqrt_U - sqrt_p:.6f}):")
    sq_vals = []
    nonsq_vals = []
    for k in range(1, 50):
        diff_c = abs(
            math.cos(4.0 * math.pi * math.sqrt(k * U) - 0.25 * math.pi)
            - math.cos(4.0 * math.pi * math.sqrt(k * p) - 0.25 * math.pi)
        )
        if math.isqrt(k) ** 2 == k:
            sq_vals.append((k, diff_c))
        else:
            nonsq_vals.append(diff_c)
    sq_str = ", ".join(f"k={k}:{v:.5f}" for k, v in sq_vals)
    print(f"    Square frequencies k = m^2     : {sq_str}")
    print(f"    Non-square frequencies k<=49   : mean = {sum(nonsq_vals)/len(nonsq_vals):.4f}, max = {max(nonsq_vals):.4f}")

    # 4C. Test if T65 (tau(m) >= 4 on composites != (s+1)^2) + mu^2 + tau can force primes on prime-free subintervals
    print("\n--- 4C. Diagnostic Check: Divisor Moments on Genuine Prime-Free Subintervals (p_n, p_n + g_n - 1] ---")
    prime_idx = {pr: i for i, pr in enumerate(primes) if pr <= 5_000_000}
    for p in [31397, 370261, 2010733, 4652353]:
        idx = prime_idx[p]
        h = primes[idx + 1] - p - 1
        mean_tau_pf = (tau_prefix[p + h] - tau_prefix[p]) / h
        mean_sqf_pf = (sqf_prefix[p + h] - sqf_prefix[p]) / h
        asymp_tau = math.log(p) + 2.0 * EULER_GAMMA
        # Count semiprime tau=4 vs higher tau>=8 among squarefrees in (p, p+h]
        cnt_tau4_sqf = 0
        cnt_tau8_sqf = 0
        for m in range(p + 1, p + h + 1):
            if sqf_prefix[m] - sqf_prefix[m - 1] == 1:
                if tau[m] == 4:
                    cnt_tau4_sqf += 1
                elif tau[m] >= 8:
                    cnt_tau8_sqf += 1
        print(
            f"  p = {p:7d}, prime-free len h = {h:3d}: mean tau = {mean_tau_pf:6.2f} (asymp {asymp_tau:6.2f}), "
            f"sqf/h = {mean_sqf_pf:.3f} (tau=4 semiprimes: {cnt_tau4_sqf}, tau>=8 sqf: {cnt_tau8_sqf})"
        )


def main():
    t_start = time.time()
    is_prime, primes, lam, psi_prefix = build_primes_and_von_mangoldt(N_SIEVE_MAX)
    primes_le_10M = [p for p in primes if p <= N_PRIME_LIMIT]
    sqf, sqf_prefix, mu = build_squarefree_and_mu_small(N_SIEVE_MAX, math.isqrt(N_SIEVE_MAX) + 2)

    section_1_hyperbola_conservation_and_f_lam(primes_le_10M, is_prime, lam, psi_prefix)
    section_2_vaaler_high_freq_sawtooth(lam)
    section_3_vaughan_dispersion_and_grh_gauss(primes_le_10M, lam)
    section_4_unconditional_power_saving_theorems(primes_le_10M, sqf_prefix, mu)

    print(f"\n[Done] All B8 experiments completed in {time.time() - t_start:.2f}s.")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""
Explorer W22-2: Track B Clean-Room Breakthrough Explorer
========================================================
Part 1: Halasz-Montgomery Large-Values + 4th/6th/12th Moment Subdivision at theta = 1/2
        (Heath-Brown k-fold identity k=2,3,4 with subset-product grouping, MVT, Huxley,
        Watt hybrid 4th moment, Vinogradov-Korobov corner saving, and RH/Lindelof)
Part 2: Parity-Cancelling Convolutions on Unconditional Gateway 3P (C_cent(n) <= 0.95 H)
        Tested across ALL 664,579 primes < 10^7, record-gap primes, and genuine prime-free gaps.

Pure Python stdlib ONLY (math, cmath, fractions, array, collections, itertools, time).
"""

import math
import cmath
import time
import itertools
from array import array
from collections import defaultdict

EULER_GAMMA = 0.5772156649015328606
SCALE = 10080  # Exact integer scale (divisible by 2,3,4,5,6,7,8,12,16,24,80,84)

RECORD_GAP_PRIMES = [
    7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733, 4652353
]


# =============================================================================
# PART 1: EXACT INTEGER-SCALED EXPONENT DOMAIN & L^1 INTEGRAL DIAGNOSTICS
# =============================================================================

def max_level_set_beta_int(theta_i: int, nu_i, mu_i, a_i, b_i, mode: str) -> int:
    """
    Exact integer-scaled (unit = 1 / SCALE) upper bound on beta = log |E(V)| / log x.
    Returns -9999999 if level-set tuple (a_i, b_i) has empty support under `mode`.
    """
    tau = SCALE - theta_i
    best = tau  # trivial |E| <= T

    # 1. Smooth factor individual bounds (zeta pieces on Re s = 1/2):
    for nu, a in zip(nu_i, a_i):
        if a < 0 or 2 * a > nu:
            return -9999999
        if a == 0:
            continue
        if mode == "rh_mlvc":
            return -9999999
        weyl_cap = (13 * tau) // 84 if mode == "uncond_watt" else tau // 6
        if a > weyl_cap:
            return -9999999
        v4 = tau - 4 * a
        if v4 < best:
            best = v4
        if mode in ("huxley_12th", "uncond_watt"):
            v12 = 2 * tau - 12 * a
            if v12 < best:
                best = v12

    for mu, b in zip(mu_i, b_i):
        if b < 0 or 2 * b > mu:
            return -9999999
        if b > 0 and mode == "rh_mlvc":
            return -9999999

    if mode == "rh_mlvc":
        return best

    # 2. Subset-product grouping D_S = prod_{i in S} F_i raised to integer powers r = 1..4:
    all_l = nu_i + mu_i
    all_a = a_i + b_i
    n_tot = len(all_l)

    # Dynamic programming over bitmasks for O(2^n_tot) subset sums!
    sub_l = [0] * (1 << n_tot)
    sub_a = [0] * (1 << n_tot)
    for bit in range(n_tot):
        step = 1 << bit
        lv = all_l[bit]
        av = all_a[bit]
        for prev in range(step):
            sub_l[step | prev] = sub_l[prev] + lv
            sub_a[step | prev] = sub_a[prev] + av

    use_hux = mode in ("huxley_12th", "uncond_watt")
    for mask in range(1, 1 << n_tot):
        alp_S = sub_a[mask]
        if alp_S <= 0:
            continue
        len_S = sub_l[mask]
        for r in (1, 2, 3, 4):
            Lr = r * len_S
            Ar2 = 2 * r * alp_S
            mvt = (tau if tau >= Lr else Lr) - Ar2
            if mvt < best:
                best = mvt
            if use_hux:
                h1 = Lr - Ar2
                h2 = tau + Lr - 3 * Ar2
                hux = h1 if h1 >= h2 else h2
                if hux < best:
                    best = hux

    # 3. Watt (1995) hybrid 4th-moment |N_i|^4 |M_S|^2:
    if mode == "uncond_watt":
        n_mu = len(mu_i)
        sub_mu = [0] * (1 << n_mu)
        sub_b = [0] * (1 << n_mu)
        for bit in range(n_mu):
            step = 1 << bit
            mv = mu_i[bit]
            bv = b_i[bit]
            for prev in range(step):
                sub_mu[step | prev] = sub_mu[prev] + mv
                sub_b[step | prev] = sub_b[prev] + bv
        for mask in range(1, 1 << n_mu):
            mu4 = 4 * sub_mu[mask]
            b2 = 2 * sub_b[mask]
            base_w = (tau if tau >= mu4 else mu4) - b2
            for a in a_i:
                if a > 0 or b2 > 0:
                    w_val = base_w - 4 * a
                    if w_val < best:
                        best = w_val

    return best


def check_bilinear_domain(theta_float: float, grid_steps: int = 80):
    """
    Critical-line domain Sigma_crit(theta) for F(s) = M(s) * N_1(s) * N_2(s)
    [len(M) = x^sigma, len(N_1) = len(N_2) = x^{(1-sigma)/2}], NO Type-I bypass,
    including Vinogradov-Korobov log-saving at the trivial peak sum(alpha) == 1/2.
    """
    theta_i = int(round(theta_float * SCALE))
    half_i = SCALE // 2
    step_u = SCALE // grid_steps
    alpha_grid = [i * step_u for i in range(grid_steps // 2 + 1)]
    results = {}

    for mode in ("mvt_4th", "huxley_12th", "uncond_watt", "rh_mlvc"):
        valid_sigmas = []
        for s_idx in range(grid_steps + 1):
            sig_i = s_idx * step_u
            nu1 = (SCALE - sig_i) // 2
            nu2 = SCALE - sig_i - nu1
            mu1 = sig_i
            a1_cand = [a for a in alpha_grid if 2 * a <= nu1]
            a2_cand = [a for a in alpha_grid if 2 * a <= nu2]
            b1_cand = [b for b in alpha_grid if 2 * b <= mu1]

            failed = False
            for a1 in a1_cand:
                for a2 in a2_cand:
                    if nu1 == nu2 and a2 < a1:
                        continue
                    for b1 in b1_cand:
                        sum_ab = a1 + a2 + b1
                        if sum_ab == half_i:
                            # Extreme corner V_prod = x^{1/2}: excluded on |t| in [T_1, T]
                            # by Vinogradov-Korobov zero-free region ((log x)^{-A} = o(1))!
                            continue
                        beta = max_level_set_beta_int(theta_i, [nu1, nu2], [mu1], [a1, a2], [b1], mode)
                        if beta < -1000000:
                            continue
                        if -half_i + beta + sum_ab >= 0:
                            failed = True
                            break
                    if failed:
                        break
                if failed:
                    break
            if not failed:
                valid_sigmas.append(sig_i / SCALE)
        results[mode] = valid_sigmas
    return results


def check_heath_brown_k_simplex(theta_float: float, k: int, step_denom: int = 12):
    """
    Check Heath-Brown's k-fold identity (X = x^{1/k}) across the full partition simplex
    nu_1 + ... + nu_k + mu_1 + ... + mu_k = 1 (0 <= mu_i <= 1/k) with subset-product grouping
    and Vinogradov-Korobov corner saving (sum_alpha < 1/2).
    """
    theta_i = int(round(theta_float * SCALE))
    tau_i = SCALE - theta_i
    half_i = SCALE // 2
    unit = SCALE // step_denom
    max_m = step_denom // k

    def gen_nondec(length, rem, upper, prefix=()):
        if length == 0:
            if rem == 0:
                yield prefix
            return
        start = prefix[-1] if prefix else 0
        for v in range(start, min(upper, rem // length) + 1):
            yield from gen_nondec(length - 1, rem - v, upper, prefix + (v,))

    total_tuples = 0
    type1_ok = 0
    crit_hux_ok = 0
    crit_watt_ok = 0
    crit_rh_ok = 0

    a_unit = SCALE // 24
    alpha_steps = [i * a_unit for i in range(13)]

    for m_sum in range(0, k * max_m + 1):
        if m_sum > step_denom:
            break
        n_sum = step_denom - m_sum
        m_parts = list(gen_nondec(k, m_sum, max_m))
        n_parts = list(gen_nondec(k, n_sum, n_sum))
        for mp in m_parts:
            for np_ in n_parts:
                total_tuples += 1
                nu_i = [v * unit for v in np_]
                mu_i = [v * unit for v in mp]
                if max(nu_i) > tau_i:
                    type1_ok += 1
                    continue
                # Typical RMS level set (a=0, b=0): beta = tau_i, err = -1/2 + tau_i = 1/2 - theta
                if -half_i + tau_i >= 0:
                    continue
                crit_rh_ok += 1

                cand_a = [[a for a in alpha_steps if 2 * a <= nu and 6 * a <= tau_i] for nu in nu_i]
                cand_b = [[b for b in alpha_steps if 2 * b <= mu] for mu in mu_i]

                a_vecs = [av for av in itertools.product(*cand_a)
                          if not any(nu_i[j] == nu_i[j + 1] and av[j] > av[j + 1] for j in range(k - 1))]
                b_vecs = [bv for bv in itertools.product(*cand_b)
                          if not any(mu_i[j] == mu_i[j + 1] and bv[j] > bv[j + 1] for j in range(k - 1))]

                for mode_key in ("huxley_12th", "uncond_watt"):
                    ok_mode = True
                    for av in a_vecs:
                        sa = sum(av)
                        for bv in b_vecs:
                            tot_ab = sa + sum(bv)
                            if tot_ab >= half_i:
                                # Vinogradov-Korobov excludes simultaneous L^1 max V_prod = x^{1/2}
                                continue
                            beta = max_level_set_beta_int(theta_i, nu_i, mu_i, list(av), list(bv), mode_key)
                            if beta > -1000000 and (-half_i + beta + tot_ab >= 0):
                                ok_mode = False
                                break
                        if not ok_mode:
                            break
                    if ok_mode:
                        if mode_key == "huxley_12th":
                            crit_hux_ok += 1
                        else:
                            crit_watt_ok += 1

    return {
        "total": total_tuples,
        "type1_ok": type1_ok,
        "crit_hux_ok": crit_hux_ok,
        "crit_watt_ok": crit_watt_ok,
        "crit_rh_ok": crit_rh_ok,
        "hux_frac": (type1_ok + crit_hux_ok) / max(1, total_tuples),
        "watt_frac": (type1_ok + crit_watt_ok) / max(1, total_tuples),
        "rh_frac": (type1_ok + crit_rh_ok) / max(1, total_tuples),
    }


def sieve_mobius_and_von_mangoldt_small(limit: int):
    is_prime = bytearray([1]) * (limit + 1)
    is_prime[0] = is_prime[1] = 0
    mu = [1] * (limit + 1)
    mu[0] = 0
    lam = [0.0] * (limit + 1)
    for p in range(2, limit + 1):
        if is_prime[p]:
            lp = math.log(p)
            for m in range(p, limit + 1, p):
                if m > p:
                    is_prime[m] = 0
                mu[m] = -mu[m]
            p2 = p * p
            for m in range(p2, limit + 1, p2):
                mu[m] = 0
            pk = p
            while pk <= limit:
                lam[pk] = lp
                pk *= p
    return mu, lam, is_prime


def numerical_critical_line_l1_test():
    test_primes = [113, 1327, 5003, 15013, 31397, 65537]
    mu_small, lam_small, _ = sieve_mobius_and_von_mangoldt_small(70000)

    rows = []
    for p in test_primes:
        T = math.sqrt(p)
        H = 1 + math.isqrt(4 * p)
        n_steps = max(80, int(math.ceil(T / 0.25)))
        dt = T / n_steps

        M2 = max(2, int(round(p ** 0.5 / math.sqrt(2))))
        M2_hi = min(len(mu_small) - 1, max(M2 + 1, int(round(p ** 0.5 * math.sqrt(2)))))

        M3 = max(2, int(round(p ** (1.0 / 3.0) / 1.26)))
        M3_hi = max(M3 + 1, int(round(p ** (1.0 / 3.0) * 1.26)))

        M4 = max(2, int(round(p ** 0.25 / 1.19)))
        M4_hi = max(M4 + 1, int(round(p ** 0.25 * 1.19)))

        a2_terms = [(mu_small[m] / math.sqrt(m), -math.log(m)) for m in range(M2, M2_hi + 1) if mu_small[m] != 0]
        b2_terms = [(math.log(n) / math.sqrt(n), -math.log(n)) for n in range(M2, M2_hi + 1)]

        m3_terms = [(mu_small[m] / math.sqrt(m), -math.log(m)) for m in range(M3, M3_hi + 1) if mu_small[m] != 0]
        n3_terms = [(math.log(n) / math.sqrt(n), -math.log(n)) for n in range(M3, M3_hi + 1)]

        m4_terms = [(mu_small[m] / math.sqrt(m), -math.log(m)) for m in range(M4, M4_hi + 1) if mu_small[m] != 0]
        n4a_terms = [(1.0 / math.sqrt(n), -math.log(n)) for n in range(M4, M4_hi + 1)]
        n4b_terms = [(math.log(n) / math.sqrt(n), -math.log(n)) for n in range(M4, M4_hi + 1)]

        sig_shift = 0.5 + 1.0 / math.log(p)
        lam_terms = [(lam_small[n] * (n ** (-sig_shift)), -math.log(n)) for n in range(2, p + 1) if lam_small[n] > 0.0]

        sum_i1 = 0.0
        sum_i3 = 0.0
        sum_i4 = 0.0
        sum_ilam = 0.0
        log_u_ratio = math.log((p + H) / p)

        for step in range(n_steps):
            t = (step + 0.5) * dt
            s = complex(0.5, t)
            kern_factor = abs((cmath.exp(s * log_u_ratio) - 1.0) / s) * (p / H)

            a2_val = sum(c * cmath.exp(complex(0.0, t * lm)) for c, lm in a2_terms)
            b2_val = sum(c * cmath.exp(complex(0.0, t * lm)) for c, lm in b2_terms)

            m3_val = sum(c * cmath.exp(complex(0.0, t * lm)) for c, lm in m3_terms)
            n3_val = sum(c * cmath.exp(complex(0.0, t * lm)) for c, lm in n3_terms)

            m4_val = sum(c * cmath.exp(complex(0.0, t * lm)) for c, lm in m4_terms)
            n4a_val = sum(c * cmath.exp(complex(0.0, t * lm)) for c, lm in n4a_terms)
            n4b_val = sum(c * cmath.exp(complex(0.0, t * lm)) for c, lm in n4b_terms)

            lam_val = sum(c * cmath.exp(complex(0.0, t * lm)) for c, lm in lam_terms)

            sum_i1 += abs(a2_val * b2_val) * kern_factor
            sum_i3 += (abs(m3_val) ** 2) * abs(n3_val) * kern_factor
            sum_i4 += (abs(m4_val) ** 2) * abs(n4a_val) * abs(n4b_val) * kern_factor
            sum_ilam += abs(lam_val) * kern_factor

        norm_scale = dt / (math.pi * math.sqrt(p))
        rows.append({
            "p": p,
            "log_p": math.log(p),
            "TypeII_k2": sum_i1 * norm_scale,
            "HB_k3": sum_i3 * norm_scale,
            "HB_k4": sum_i4 * norm_scale,
            "Shifted_Lam": sum_ilam * norm_scale,
        })
    return rows


# =============================================================================
# PART 2: EXACT BIT-ACCURATE FULL-10^7 SIEVE & CONVOLUTION SWEEP ON GATEWAY 3P
# =============================================================================

def run_part2_full_10m_sweep(limit_prime: int = 10_000_000):
    t0 = time.time()
    U_MAX = limit_prime + 6500
    SQRT_U = math.isqrt(U_MAX) + 2

    print(f"\n[Part 2] Sieving primes, mu, tau, w_cof, Lam*Lam, mu*psi up to {U_MAX:,}...")

    is_prime = bytearray([1]) * (U_MAX + 1)
    is_prime[0] = is_prime[1] = 0
    is_prime[4::2] = bytearray((U_MAX - 4) // 2 + 1)
    for p in range(3, SQRT_U + 1, 2):
        if is_prime[p]:
            step = 2 * p
            start = p * p
            is_prime[start::step] = bytearray((U_MAX - start) // step + 1)

    primes = [2] + [p for p in range(3, U_MAX + 1, 2) if is_prime[p]]
    primes_lt_limit = [p for p in primes if p < limit_prime]
    print(f"  Primes < {limit_prime:,}: {len(primes_lt_limit):,} (sieve: {time.time() - t0:.2f}s)")

    mu_small = [1] * (SQRT_U + 1)
    mu_small[0] = 0
    lam_small = [0.0] * (SQRT_U + 1)
    for p in primes:
        if p > SQRT_U:
            break
        lp = math.log(p)
        for m in range(p, SQRT_U + 1, p):
            mu_small[m] = -mu_small[m]
        p2 = p * p
        for m in range(p2, SQRT_U + 1, p2):
            mu_small[m] = 0
        pk = p
        while pk <= SQRT_U:
            lam_small[pk] = lp
            pk *= p

    harm_pref = [0.0] * (SQRT_U + 1)
    mu_harm_pref = [0.0] * (SQRT_U + 1)
    for d in range(2, SQRT_U + 1):
        harm_pref[d] = harm_pref[d - 1] + 1.0 / d
        mu_harm_pref[d] = mu_harm_pref[d - 1] + mu_small[d] / d

    t1 = time.time()
    w_intr = array('d', [0.0]) * (U_MAX + 1)
    w_mu_intr = array('d', [0.0]) * (U_MAX + 1)
    lam2_arr = array('d', [0.0]) * (U_MAX + 1)

    small_pp = []
    for p in primes:
        lp = math.log(p)
        pk = p
        while pk <= U_MAX:
            if pk <= SQRT_U:
                small_pp.append((pk, lp))
                for d in range(2, pk):
                    m = d * pk
                    if m > U_MAX:
                        break
                    w_intr[m] += lp
                    md = mu_small[d]
                    if md != 0:
                        w_mu_intr[m] += md * lp
            else:
                max_d = U_MAX // pk
                for d in range(2, max_d + 1):
                    m = d * pk
                    w_intr[m] += lp
                    md = mu_small[d]
                    if md != 0:
                        w_mu_intr[m] += md * lp
                    ld = lam_small[d]
                    if ld > 0.0:
                        lam2_arr[m] += 2.0 * ld * lp
            pk *= p

    small_pp.sort()
    n_spp = len(small_pp)
    for i in range(n_spp):
        a, la = small_pp[i]
        m_diag = a * a
        if m_diag <= U_MAX:
            lam2_arr[m_diag] += la * la
        for j in range(i + 1, n_spp):
            b, lb = small_pp[j]
            m = a * b
            if m > U_MAX:
                break
            lam2_arr[m] += 2.0 * la * lb

    print(f"  Built w_intr, w_mu_intr, Lam*Lam arrays in {time.time() - t1:.2f}s")

    t2 = time.time()
    acc_w, c_w = 0.0, 0.0
    acc_wmu, c_wmu = 0.0, 0.0
    acc_l2, c_l2 = 0.0, 0.0
    for m in range(1, U_MAX + 1):
        yw = w_intr[m] - c_w
        tw = acc_w + yw
        c_w = (tw - acc_w) - yw
        acc_w = tw
        w_intr[m] = acc_w

        ym = w_mu_intr[m] - c_wmu
        tm = acc_wmu + ym
        c_wmu = (tm - acc_wmu) - ym
        acc_wmu = tm
        w_mu_intr[m] = acc_wmu

        yl = lam2_arr[m] - c_l2
        tl = acc_l2 + yl
        c_l2 = (tl - acc_l2) - yl
        acc_l2 = tl
        lam2_arr[m] = acc_l2

    print(f"  Kahan prefix sums accumulated in {time.time() - t2:.2f}s")

    HALF_U = U_MAX // 2 + 2
    psi_pref = array('d', [0.0]) * (HALF_U + 1)
    for p in primes:
        if p > HALF_U:
            break
        lp = math.log(p)
        pk = p
        while pk <= HALF_U:
            psi_pref[pk] = lp
            pk *= p
    acc_psi, c_psi = 0.0, 0.0
    for m in range(1, HALF_U + 1):
        yp = psi_pref[m] - c_psi
        tp = acc_psi + yp
        c_psi = (tp - acc_psi) - yp
        acc_psi = tp
        psi_pref[m] = acc_psi

    def sum_tau_interval(p_lo: int, u_hi: int) -> int:
        s_u = math.isqrt(u_hi)
        tot_u = 2 * sum(u_hi // d for d in range(1, s_u + 1)) - s_u * s_u
        s_p = math.isqrt(p_lo)
        tot_p = 2 * sum(p_lo // d for d in range(1, s_p + 1)) - s_p * s_p
        return tot_u - tot_p

    def fast_andrica_cof_and_m1(p: int, U: int, s: int, D: int):
        c_cof = w_intr[U] - w_intr[p]
        m1_raw = w_mu_intr[U] - w_mu_intr[p]
        m0 = s * D
        if p < m0 <= U:
            ld = lam_small[D]
            if ld > 0.0:
                c_cof -= ld
                m1_raw -= mu_small[s] * ld
        return c_cof, m1_raw

    max_verify_err_c = 0.0
    max_verify_err_m = 0.0
    sample_indices = list(range(0, min(200, len(primes_lt_limit)))) + list(range(200, len(primes_lt_limit), 2000))
    for idx in sample_indices:
        p = primes_lt_limit[idx]
        s = math.isqrt(p)
        H = 1 + math.isqrt(4 * p)
        U = p + H
        D = math.isqrt(U)
        assert D == s + 1
        c_fast, m_fast = fast_andrica_cof_and_m1(p, U, s, D)
        c_dir = 0.0
        m_dir = 0.0
        for d in range(2, D + 1):
            lo = max(D, p // d)
            hi = U // d
            if hi > lo:
                jump = psi_pref[hi] - psi_pref[lo]
                c_dir += jump
                m_dir += mu_small[d] * jump
        max_verify_err_c = max(max_verify_err_c, abs(c_fast - c_dir))
        max_verify_err_m = max(max_verify_err_m, abs(m_fast - m_dir))

    print(f"  O(1) Kahan Prefix Verification vs Direct Hyperbola: "
          f"max |err_C| = {max_verify_err_c:.2e}, max |err_M1| = {max_verify_err_m:.2e}")
    assert max_verify_err_c < 1e-7 and max_verify_err_m < 1e-7

    # =========================================================================
    # SWEEP A: ALL 664,579 Primes p_n < 10^7 on Andrica Interval I_n = (p_n, U_n]
    # =========================================================================
    t3 = time.time()
    max_ccent_ratio_all = -1e9
    max_ccent_p_all = 0
    max_ccent_ratio_gt2m = -1e9
    max_ccent_p_gt2m = 0
    viol_095_gt2m = 0
    viol_095_all = 0

    stats_gt2m = {
        "C_cent/H": [-1e9, 1e9, 0.0],
        "S_Lam2/(H log p)": [-1e9, 1e9, 0.0],
        "M_1/H": [-1e9, 1e9, 0.0],
        "(C_cent+M_1)/H": [-1e9, 1e9, 0.0],
        "(C_cent-M_1)/H": [-1e9, 1e9, 0.0],
        "(C_cent-0.5*Lam2/logp)/H": [-1e9, 1e9, 0.0],
    }
    cnt_gt2m = 0

    record_rows = []
    record_set = set(RECORD_GAP_PRIMES)

    for idx, p in enumerate(primes_lt_limit):
        s = math.isqrt(p)
        H = 1 + math.isqrt(4 * p)
        U = p + H
        D = s + 1
        lp = math.log(p)

        c_cof, m1_raw = fast_andrica_cof_and_m1(p, U, s, D)
        c_cent = c_cof - H * harm_pref[D]
        m1_cent = m1_raw - H * mu_harm_pref[D]
        s_lam2 = lam2_arr[U] - lam2_arr[p]

        r_ccent = c_cent / H
        if r_ccent > max_ccent_ratio_all:
            max_ccent_ratio_all = r_ccent
            max_ccent_p_all = p
        if r_ccent > 0.95:
            viol_095_all += 1

        if p >= 2_000_000:
            cnt_gt2m += 1
            if r_ccent > max_ccent_ratio_gt2m:
                max_ccent_ratio_gt2m = r_ccent
                max_ccent_p_gt2m = p
            if r_ccent > 0.95:
                viol_095_gt2m += 1

            vals = {
                "C_cent/H": r_ccent,
                "S_Lam2/(H log p)": s_lam2 / (H * lp),
                "M_1/H": m1_cent / H,
                "(C_cent+M_1)/H": (c_cent + m1_cent) / H,
                "(C_cent-M_1)/H": (c_cent - m1_cent) / H,
                "(C_cent-0.5*Lam2/logp)/H": (c_cent - 0.5 * s_lam2 / lp) / H,
            }
            for k_name, v in vals.items():
                st = stats_gt2m[k_name]
                if v > st[0]:
                    st[0] = v
                if v < st[1]:
                    st[1] = v
                st[2] += v

        if p in record_set:
            p_next = primes[idx + 1]
            gap = p_next - p
            s_tau = sum_tau_interval(p, U)
            tau_cent = s_tau - H * (lp + 2.0 * EULER_GAMMA)
            record_rows.append({
                "p": p,
                "gap": gap,
                "H": H,
                "C_cent/H": r_ccent,
                "Lam2/(H log p)": s_lam2 / (H * lp),
                "M_1/H": m1_cent / H,
                "(C+M_1)/H": (c_cent + m1_cent) / H,
                "(C-M_1)/H": (c_cent - m1_cent) / H,
                "tau_err/H": tau_cent / H,
            })

    print(f"  Completed full 664,579-prime sweep in {time.time() - t3:.2f}s")

    # =========================================================================
    # SWEEP B: Genuine Prime-Free Gaps I_gap = (p_n, p_{n+1} - 1] (h = g_n - 1)
    # =========================================================================
    mu_full_pref = array('i', [1]) * (HALF_U + 1)
    mu_full_pref[0] = 0
    for p in primes:
        if p > HALF_U:
            break
        for m in range(p, HALF_U + 1, p):
            mu_full_pref[m] = -mu_full_pref[m]
        p2 = p * p
        if p2 <= HALF_U:
            for m in range(p2, HALF_U + 1, p2):
                mu_full_pref[m] = 0
    acc_mu = 0
    for m in range(1, HALF_U + 1):
        acc_mu += mu_full_pref[m]
        mu_full_pref[m] = acc_mu

    pi_pref = array('i', [0]) * (HALF_U + 1)
    acc_pi = 0
    for m in range(1, HALF_U + 1):
        if is_prime[m]:
            acc_pi += 1
        pi_pref[m] = acc_pi

    gap_rows = []
    large_gap_stats = defaultdict(list)

    for idx, p in enumerate(primes_lt_limit):
        p_next = primes[idx + 1]
        gap = p_next - p
        if gap < 100 and p not in record_set:
            continue
        h = gap - 1
        if h <= 0:
            continue
        U_g = p + h
        D_g = math.isqrt(U_g)
        lp = math.log(p)

        c_cof_g = 0.0
        m1_raw_g = 0.0
        mlog_g = 0.0
        td_semiprime_g = 0.0
        for d in range(2, D_g + 1):
            lo = max(D_g, p // d)
            hi = U_g // d
            if hi > lo:
                jump = psi_pref[hi] - psi_pref[lo]
                c_cof_g += jump
                m1_raw_g += mu_small[d] * jump
                m_jump = mu_full_pref[hi] - mu_full_pref[lo]
                mlog_g -= math.log(d) * m_jump
                if lam_small[d] > 0.0:
                    td_semiprime_g += lam_small[d] * (pi_pref[hi] - pi_pref[lo])

        c_cent_g = c_cof_g - h * harm_pref[D_g]
        m1_cent_g = m1_raw_g - h * mu_harm_pref[D_g]
        s_lam2_g = lam2_arr[U_g] - lam2_arr[p]
        s_tau_g = sum_tau_interval(p, U_g)
        tau_cent_g = s_tau_g - h * (lp + 2.0 * EULER_GAMMA)

        f_lam_g = 0.0
        for k, lk in small_pp:
            if k > D_g:
                break
            f_lam_g += lk * ((U_g % k) - (p % k)) / k

        td_total_g = 0.0
        log_Dg = math.log(D_g)
        for d in range(1, D_g + 1):
            md = mu_small[d]
            if md != 0:
                cnt_mult = (U_g // d) - (p // d)
                if cnt_mult > 0:
                    td_total_g += md * (log_Dg - math.log(d)) * cnt_mult

        row = {
            "p": p,
            "h": h,
            "C_cent/h": c_cent_g / h,
            "F_Lam/h": f_lam_g / h,
            "(C_cent-F_Lam)/h": (c_cent_g - f_lam_g) / h,
            "Lam2/(h log p)": s_lam2_g / (h * lp),
            "(C-0.5*Lam2/lp)/h": (c_cent_g - 0.5 * s_lam2_g / lp) / h,
            "M_1/h": m1_cent_g / h,
            "(C+M_1)/h": (c_cent_g + m1_cent_g) / h,
            "(C-M_1)/h": (c_cent_g - m1_cent_g) / h,
            "M_log/h": mlog_g / h,
            "TD_tot/h": td_total_g / h,
            "TD_semi/h": td_semiprime_g / h,
            "tau_cent/h": tau_cent_g / h,
        }
        if p in record_set and gap >= 14:
            gap_rows.append(row)
        if gap >= 110:
            for k_key in ("C_cent/h", "F_Lam/h", "(C_cent-F_Lam)/h", "Lam2/(h log p)",
                          "(C-0.5*Lam2/lp)/h", "M_1/h", "(C+M_1)/h", "(C-M_1)/h", "M_log/h",
                          "TD_tot/h", "TD_semi/h", "tau_cent/h"):
                large_gap_stats[k_key].append(row[k_key])

    # =========================================================================
    # SWEEP C: Evaluable Divisor Convolution Majorant LP on I_n
    # =========================================================================
    majorant_rows = []
    for p in [31397, 370261, 2010733, 4652353, 9999991]:
        s = math.isqrt(p)
        H = 1 + math.isqrt(4 * p)
        U = p + H
        D = s + 1
        lp = math.log(p)
        target = 0.5 * lp + EULER_GAMMA - 0.05

        small_ps = [q for q in primes if q <= D]
        max_w_by_tau = defaultdict(float)
        for m in range(p + 1, U + 1):
            if is_prime[m]:
                continue
            rem = m
            tau_m = 1
            w_m = 0.0
            for q in small_ps:
                if q * q > rem:
                    break
                if rem % q == 0:
                    e = 0
                    pk = 1
                    lq = math.log(q)
                    while rem % q == 0:
                        rem //= q
                        e += 1
                        pk *= q
                        if pk > D and pk < m:
                            w_m += lq
                    tau_m *= (e + 1)
            if rem > 1:
                if D < rem < m:
                    w_m += math.log(rem)
                tau_m *= 2
            if w_m > max_w_by_tau[tau_m]:
                max_w_by_tau[tau_m] = w_m

        M_tau = lp + 2.0 * EULER_GAMMA
        taus = sorted(max_w_by_tau.keys())
        best_dual = -1e9
        for t1 in taus:
            if t1 <= M_tau:
                for t2 in taus:
                    if t2 >= M_tau:
                        if t1 == t2:
                            val = max_w_by_tau[t1]
                        else:
                            lam_t = (M_tau - t1) / (t2 - t1)
                            val = (1.0 - lam_t) * max_w_by_tau[t1] + lam_t * max_w_by_tau[t2]
                        if val > best_dual:
                            best_dual = val

        majorant_rows.append({
            "p": p,
            "target_3P": target,
            "LP_min_c0_c2_tau": best_dual,
            "excess_over_3P": best_dual - target,
            "half_tau_sub2_logp": 0.5 * (M_tau - 2.0) * lp,
            "max_w_tau4": max_w_by_tau.get(4, 0.0),
        })

    return {
        "max_ccent_all": (max_ccent_ratio_all, max_ccent_p_all, viol_095_all),
        "max_ccent_gt2m": (max_ccent_ratio_gt2m, max_ccent_p_gt2m, viol_095_gt2m, cnt_gt2m),
        "stats_gt2m": stats_gt2m,
        "record_rows": record_rows,
        "gap_rows": gap_rows,
        "large_gap_stats": large_gap_stats,
        "majorant_rows": majorant_rows,
    }


def main():
    print("=" * 94)
    print("EXPLORER W22-2: HALASZ-MONTGOMERY AT theta=1/2 & GATEWAY 3P CONVOLUTION DIAGNOSTICS")
    print("=" * 94)

    # -------------------------------------------------------------------------
    # PART 1A: Bilinear Critical-Line Domain Sigma_crit(theta) vs theta
    # -------------------------------------------------------------------------
    print("\n--- PART 1A: Critical-Line Bilinear Exponent Domain Sigma_crit(theta) (No Type-I) ---")
    print("Testing F(s) = M(s) * N_1(s) * N_2(s) [len(M)=x^sigma, len(N_1)=len(N_2)=x^{(1-sigma)/2}]")
    print(f"{'theta':>8} | {'T=x^{1-theta}':>13} | {'MVT+4th':>15} | {'Huxley+12th':>15} | {'Watt+Huxley':>15} | {'RH+Lindelof':>15}")
    print("-" * 92)
    for th in [0.600, 7/12 + 0.002, 17/30, 0.550, 0.525, 0.510, 0.501, 0.500]:
        dom = check_bilinear_domain(th, grid_steps=80)
        fmt = lambda lst: "EMPTY" if not lst else f"[{min(lst):.3f}, {max(lst):.3f}]"
        print(f"{th:8.4f} | {'x^' + format(1 - th, '.4f'):>13} | "
              f"{fmt(dom['mvt_4th']):>15} | {fmt(dom['huxley_12th']):>15} | "
              f"{fmt(dom['uncond_watt']):>15} | {fmt(dom['rh_mlvc']):>15}")

    # -------------------------------------------------------------------------
    # PART 1B: Heath-Brown k-fold Identity Simplex Coverage (k = 2, 3, 4)
    # -------------------------------------------------------------------------
    print("\n--- PART 1B: Heath-Brown k-Fold Identity Simplex Coverage (with Subset Grouping) ---")
    print(f"{'theta':>8} | {'k':>2} | {'Total':>6} | {'Type-I':>7} | {'Crit(Hux)':>9} | {'Hux %':>8} | {'Crit(Watt)':>10} | {'Watt %':>8} | {'RH %':>8}")
    print("-" * 92)
    for th in [0.600, 7/12 + 0.002, 0.550, 0.525, 0.500]:
        for k in (2, 3, 4):
            res = check_heath_brown_k_simplex(th, k, step_denom=12)
            print(f"{th:8.4f} | {k:2d} | {res['total']:6d} | {res['type1_ok']:7d} | "
                  f"{res['crit_hux_ok']:9d} | {100*res['hux_frac']:7.2f}% | "
                  f"{res['crit_watt_ok']:10d} | {100*res['watt_frac']:7.2f}% | "
                  f"{100*res['rh_frac']:7.2f}%")

    # -------------------------------------------------------------------------
    # PART 1C: Direct Numerical Critical-Line L^1 Integrals at theta = 1/2
    # -------------------------------------------------------------------------
    print("\n--- PART 1C: Numerical Critical-Line L^1 Integrals at theta = 1/2 (T = sqrt(p)) ---")
    print("Normalized by H (must -> 0 for o(H); values >= O(1) confirm non-vanishing L^1 barrier):")
    l1_rows = numerical_critical_line_l1_test()
    print(f"{'p_n':>8} | {'log p_n':>7} | {'TypeII(k=2)/H':>14} | {'HB(k=3)/H':>12} | {'HB(k=4)/H':>12} | {'|-z\'/z|/H':>12} | {'(|-z\'/z|/H)/logp':>17}")
    print("-" * 98)
    for r in l1_rows:
        print(f"{r['p']:8d} | {r['log_p']:7.3f} | {r['TypeII_k2']:14.5f} | {r['HB_k3']:12.5f} | "
              f"{r['HB_k4']:12.5f} | {r['Shifted_Lam']:12.5f} | {r['Shifted_Lam']/r['log_p']:17.5f}")

    # -------------------------------------------------------------------------
    # PART 2: Full 10^7 Primes & Prime-Free Gap Convolution Sweep
    # -------------------------------------------------------------------------
    p2 = run_part2_full_10m_sweep(10_000_000)

    c_all, p_all, v_all = p2["max_ccent_all"]
    c_2m, p_2m, v_2m, cnt_2m = p2["max_ccent_gt2m"]
    print("\n--- PART 2A: Global Gateway 3P Summary Across All 664,579 Primes < 10^7 ---")
    print(f"  All primes < 10^7 : max C_cent(n)/H = {c_all:+.5f} (at p = {p_all}), violations (> 0.95 H) = {v_all}")
    print(f"  Primes in [2M,10M]: max C_cent(n)/H = {c_2m:+.5f} (at p = {p_2m}), violations (> 0.95 H) = {v_2m} / {cnt_2m:,}")
    print("\n  Distribution across [2,000,000, 10,000,000) (N = {:,} primes):".format(cnt_2m))
    print(f"  {'Quantity':<28} | {'Min':>10} | {'Mean':>10} | {'Max':>10}")
    print("  " + "-" * 66)
    for k_name, (vmax, vmin, vsum) in p2["stats_gt2m"].items():
        print(f"  {k_name:<28} | {vmin:+10.5f} | {vsum/cnt_2m:+10.5f} | {vmax:+10.5f}")

    print("\n--- PART 2B: Record-Gap Primes on Full Andrica Interval I_n = (p_n, U_n] ---")
    print(f"{'p_n':>9} | {'g_n':>4} | {'H':>5} | {'C_cent/H':>9} | {'Lam2/Hlp':>9} | {'M_1/H':>9} | {'(C+M_1)/H':>10} | {'(C-M_1)/H':>10} | {'tau_err/H':>10}")
    print("-" * 95)
    for r in p2["record_rows"]:
        print(f"{r['p']:9d} | {r['gap']:4d} | {r['H']:5d} | {r['C_cent/H']:+9.4f} | "
              f"{r['Lam2/(H log p)']:9.4f} | {r['M_1/H']:+9.4f} | {r['(C+M_1)/H']:+10.4f} | "
              f"{r['(C-M_1)/H']:+10.4f} | {r['tau_err/H']:+10.4f}")

    print("\n--- PART 2C: Genuine Prime-Free Gaps I_gap = (p_n, p_{n+1} - 1] (Models ¬AndricaAt!) ---")
    print(f"{'p_n':>9} | {'h':>4} | {'C_cent/h':>9} | {'F_Lam/h':>8} | {'(C-F_L)/h':>10} | {'Lam2/hlp':>9} | {'M_1/h':>8} | {'(C+M_1)/h':>10} | {'M_log/h':>8} | {'TD_sem/h':>8}")
    print("-" * 108)
    for r in p2["gap_rows"]:
        print(f"{r['p']:9d} | {r['h']:4d} | {r['C_cent/h']:+9.4f} | {r['F_Lam/h']:+8.4f} | "
              f"{r['(C_cent-F_Lam)/h']:+10.4f} | {r['Lam2/(h log p)']:9.4f} | {r['M_1/h']:+8.4f} | "
              f"{r['(C+M_1)/h']:+10.4f} | {r['M_log/h']:+8.4f} | {r['TD_semi/h']:+8.4f}")

    lgs = p2["large_gap_stats"]
    n_lg = len(lgs["C_cent/h"])
    if n_lg > 0:
        print(f"\n  Summary across ALL {n_lg} genuine prime-free gaps g_n >= 110 below 10^7:")
        print(f"  {'Quantity on Prime-Free Gap':<28} | {'Min':>10} | {'Mean':>10} | {'Max':>10}")
        print("  " + "-" * 66)
        for k_key in ("C_cent/h", "F_Lam/h", "(C_cent-F_Lam)/h", "Lam2/(h log p)",
                      "M_1/h", "(C+M_1)/h", "(C-M_1)/h", "M_log/h",
                      "TD_tot/h", "TD_semi/h", "tau_cent/h"):
            arr = lgs[k_key]
            print(f"  {k_key:<28} | {min(arr):+10.4f} | {sum(arr)/len(arr):+10.4f} | {max(arr):+10.4f}")

    print("\n--- PART 2D: Evaluable Divisor-Convolution Majorant LP (c0 + c2*tau >= w_cof on Composites) ---")
    print(f"{'p_n':>9} | {'3P Target':>10} | {'LP Min MainTerm':>15} | {'Excess (>0 fails)':>18} | {'0.5*(tau-2)*logp':>17} | {'max w_cof(tau=4)':>16}")
    print("-" * 98)
    for r in p2["majorant_rows"]:
        print(f"{r['p']:9d} | {r['target_3P']:10.4f} | {r['LP_min_c0_c2_tau']:15.4f} | "
              f"{r['excess_over_3P']:+18.4f} | {r['half_tau_sub2_logp']:17.4f} | {r['max_w_tau4']:16.4f}")


if __name__ == "__main__":
    main()

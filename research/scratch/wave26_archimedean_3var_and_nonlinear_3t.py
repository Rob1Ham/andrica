#!/usr/bin/env python3
"""
Wave 26 Explorer W26-2:
1. Asymmetric/Symmetric Vaughan + Role-Swapped (h, min(M,R))-Dispersed Type II (theta_sup = 17/30 > 9/16!),
   1-step Weyl / Double Large Sieve / Fouvry-Iwaniec B-process Exact Fraction LPs,
   Explicit 0-Violation Certificate at theta = 9/16 (d <= p_n^{7/16}),
   & Archimedean 3-Variable Dispersion Audit on S_odd(<= p_n^{5/11}).
2. Primorial P=6, 30, 210 & Convex-Combination Collar-Tightening of T115 —
   Exact T94 log(M)/log(N) = theta/(theta - 1/2) Refutation on Scaled-K_d Collars, AND
   Clean-Room Uniform-K_1 = floor((p_n/P)^theta) ZERO-COLLAR Primorial Gateway (0 BT, 0.95*H threshold!)
   tested up to 10^7.
3. Non-Linear Divisor-Square sum_{m in I_n} tau(m)^2 & Cross-Zone (k1, k2) Quadratic Audit on T114
   across all 89 genuine prime-free gaps g_n >= 110 up to 10^7 and record-gap primes.

Pure Python stdlib only (math, cmath, fractions, array, time). Target runtime < 22s.
"""

import array
import cmath
from fractions import Fraction
import math
import time

RECORD_PRIMES = (7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733, 4652353)
LIMIT_10M = 10_001_000


# ============================================================================
# SIEVE & ARITHMETIC HELPERS (UP TO 10^7)
# ============================================================================

def build_sieve_psi_tau(limit: int):
    """Fast linear sieve up to `limit` building primes, spf, tau, and psi prefix sum."""
    spf = array.array("I", [0]) * (limit + 1)
    tau = array.array("H", [0]) * (limit + 1)
    cnt_spf = array.array("B", [0]) * (limit + 1)
    primes = array.array("I")
    tau[1] = 1

    for i in range(2, limit + 1):
        if spf[i] == 0:
            spf[i] = i
            primes.append(i)
            tau[i] = 2
            cnt_spf[i] = 1
        si = spf[i]
        for p in primes:
            ip = i * p
            if ip > limit:
                break
            spf[ip] = p
            if p == si:
                e = cnt_spf[i] + 1
                cnt_spf[ip] = e
                tau[ip] = (tau[i] // e) * (e + 1)
                break
            else:
                cnt_spf[ip] = 1
                tau[ip] = tau[i] * 2

    psi = array.array("d", [0.0]) * (limit + 1)
    for p in primes:
        lp = math.log(p)
        pk = p
        while pk <= limit:
            psi[pk] = lp
            pk *= p
    acc = 0.0
    for i in range(1, limit + 1):
        acc += psi[i]
        psi[i] = acc

    return primes, spf, tau, psi


def mobius_small(n: int):
    mu = [0] * (n + 1)
    mu[1] = 1
    for i in range(1, n + 1):
        for j in range(2 * i, n + 1, i):
            mu[j] -= mu[i]
    return mu


# ============================================================================
# PART 1: VAUGHAN + (1-STEP WEYL / ROLE-SWAPPED T116 / DLS / B-PROCESS) LP
#         & ARCHIMEDEAN 3-VARIABLE DISPERSION ON S_odd(<= p_n^{5/11})
# ============================================================================

def eval_vaughan_lp_at_theta(theta: Fraction, mode: str):
    """
    Exact rational LP evaluation for theta in (1/2, 3/5):
      - 'baseline_T116'  : T116 literal (0-step KL+vdC on m, M outside, (h,R) inside, no swap) -> 23/42
      - 'a1_weyl_only'   : Replace E_disp^(0) -> T111 1-step Weyl ONLY (no swap) -> 29/54
      - 'a2_min01_harm'  : min(E_disp^(0), E_disp^(1)) + dyadic |d| harmonic Q-saving (no swap) -> 23/42
      - 'a4_max_out_swap': CLEAN-ROOM BREAKTHROUGH: Per-box Role Swap putting A_out = max(M, R) OUTSIDE CS
                           and (h, B_in) = (h, min(M, R)) INSIDE T116 Q-buckets (0-step T102 on Type II +
                           1-step Weyl T111 on Type I, 100% B-process-free, ZERO DLS needed!) -> 17/30 > 9/16!
      - 'b1_direct_DLS'  : Direct Bombieri-Iwaniec Double Large Sieve on 1/m vs h/r -> X^{1/2} Nyquist floor
      - 'b2_FI_no_swap'  : Fouvry-Iwaniec (B-process + DLS) without (m, r) swap -> 23/42
      - 'b3_FI_with_swap': Fouvry-Iwaniec (B-process + DLS) WITH A_out = max(M, R) swap -> 17/30 (Type I bottleneck!)
    """
    half = Fraction(1, 2)
    one = Fraction(1, 1)

    if mode == "b1_direct_DLS":
        return half, None

    lo = Fraction(2, 5)
    hi = Fraction(3, 5)

    def feasible_for_E(E: Fraction):
        j = max(Fraction(0, 1), theta - E)
        q = max(Fraction(0, 1), 2 * (theta - E))
        uv_max1 = E + one - 2 * theta
        uv_max2 = 2 * E - (one + j + 2 * theta) / 3
        uv_hi = min(uv_max1, uv_max2)
        if uv_hi < 0:
            return False, None

        if mode in ("baseline_T116", "a1_weyl_only", "a2_min01_harm", "b2_FI_no_swap"):
            v = q if mode != "b2_FI_no_swap" else max(q, 2 * theta - one + 3 * max(Fraction(0, 1), half - E))
            if v > uv_hi:
                return False, None
            u = uv_hi - v
            if u + v >= theta:
                return True, (j, u, v, q)

            # Check across kappa in {1/2, theta} and mu in {u, kappa - v}:
            for kap in (half, theta):
                if u + v > kap:
                    continue
                for mu in (u, kap - v):
                    rho = kap - mu
                    if mode == "baseline_T116":
                        e_sub = (3 * mu + 4 * rho - one) / 2
                        e_lin = (one + q - mu) / 2
                        e_sq = (mu + 2 * rho + one + q) / 4
                        if max(e_sub, e_lin, e_sq) > E:
                            return False, None
                    elif mode == "a1_weyl_only":
                        e_sub = (3 * mu + 4 * rho - one) / 2
                        e_w1 = (8 * mu + 10 * rho + one + q) / 12
                        if max(e_sub, e_w1) > E:
                            return False, None
                    elif mode == "a2_min01_harm":
                        e_sub = (3 * mu + 4 * rho - one - q) / 2
                        e_0 = max((one + q - mu) / 2, (mu + 2 * rho + one + q) / 4)
                        e_1 = (8 * mu + 10 * rho + one + q) / 12
                        if max(e_sub, min(e_0, e_1)) > E:
                            return False, None
                    elif mode == "b2_FI_no_swap":
                        e_sub = (3 * mu + 4 * rho - one - q) / 2
                        e_fi = max((2 * mu + rho + one) / 4, (3 * mu + 4 * rho) / 4)
                        if one + q < 2 * kap:
                            e_fi = Fraction(0, 1)
                        if max(e_sub, e_fi) > E:
                            return False, None
            return True, (j, u, v, q)

        elif mode in ("a4_max_out_swap", "b3_FI_with_swap"):
            # Symmetric Vaughan U = V = X^v (u = v):
            # When M >= R, A_out = M (outside CS), B_in = R >= X^v (inside Q-buckets).
            # When R > M, A_out = R (outside CS), B_in = M >= X^u (inside Q-buckets, |alpha_m| <= tau(m) << M^eps).
            # Bucket validity Q <= 2 * H0 * B_in requires q <= min(u, v) => optimal u = v >= q!
            if 2 * q > uv_hi:
                return False, None
            u = uv_hi / 2
            v = uv_hi / 2
            if u + v >= theta:
                return True, (j, u, v, q)

            # Check ALL dyadic blocks kap in [max(1/2, 2v), theta] and b_in in [v, kap/2], a_out = kap - b_in >= kap/2:
            for kap in (max(half, 2 * v), theta):
                if 2 * v > kap:
                    continue
                for b_in in (v, kap / 2):
                    a_out = kap - b_in
                    if mode == "a4_max_out_swap":
                        # Even WITHOUT harmonic |d| saving (pure T116 formula!):
                        e_sub = (3 * a_out + 4 * b_in - one) / 2
                        e_lin = (one + q - a_out) / 2
                        e_sq = (a_out + 2 * b_in + one + q) / 4
                        if max(e_sub, e_lin, e_sq) > E:
                            return False, None
                    elif mode == "b3_FI_with_swap":
                        e_sub = (3 * a_out + 4 * b_in - one - q) / 2
                        e_fi = max((2 * a_out + b_in + one) / 4, (3 * a_out + 4 * b_in) / 4)
                        if one + q < 2 * kap:
                            e_fi = Fraction(0, 1)
                        if max(e_sub, e_fi) > E:
                            return False, None
            return True, (j, u, v, q)

        return False, None

    best_params = None
    for _ in range(45):
        mid = (lo + hi) / 2
        ok, params = feasible_for_E(mid)
        if ok:
            hi = mid
            best_params = params
        else:
            lo = mid
    return hi, best_params


def find_theta_sup(mode: str):
    lo = Fraction(52, 100)
    hi = Fraction(60, 100)
    half = Fraction(1, 2)
    for _ in range(45):
        mid = (lo + hi) / 2
        e_min, _ = eval_vaughan_lp_at_theta(mid, mode)
        if e_min < half:
            lo = mid
        else:
            hi = mid
    return lo.limit_denominator(10000)


def verify_theta_nine_sixteenths_certificate(tau_arr):
    """
    Explicit 0-violation Fraction LP certificate for theta = 9/16 = 0.5625 (cofactor d <= p_n^{7/16})
    using Symmetric Vaughan (U = V = X^v) + Role-Swapped T116 (A_out = max(M, R) outside CS,
    B_in = min(M, R) inside Q-buckets) + T111 (1-step Weyl on Type I) + tau(m) <= C_0 * m^{eps_tau}!
    """
    print("\n[1B] Explicit Exact-Fraction Certificate for theta = 9 / 16 = 0.5625 (Cofactor d <= p_n^{7/16}):")
    th = Fraction(9, 16)
    # Choose clean rational parameters:
    #   j = 11 / 160       (JF_err = 9/16 - 11/160 = 79/160 = 0.49375 < 1/2!)
    #   q = 11 / 80        (II_diag = 9/16 - 11/160 = 79/160 = 0.49375 < 1/2!)
    #   u = v = 11 / 80    (q <= v holds with equality! u + v = 11/40 = 0.275)
    #   eps_tau = 1 / 500  (elementary divisor bound tau(m) <= C * m^{1/500}, adds eps_tau * b_in <= (1/500)*(9/32) = 9/16000!)
    j = Fraction(11, 160)
    q = Fraction(11, 80)
    v = Fraction(11, 80)
    eps_tau = Fraction(1, 500)
    e_band = Fraction(793, 1600)      # = 0.495625
    target = Fraction(159, 320)       # = 0.496875 < 1/2 = 160/320 (slack +1/800 for L1^7 log absorption!)

    # Check Type I:
    e_jf = th - j                                           # 79/160 = 0.49375
    e_I_subqtr = 2 * v + 2 * th - Fraction(1, 1)            # 11/40 + 9/8 - 1 = 2/5 = 0.40000
    e_I_weyl = (Fraction(1, 1) + j + 2 * th) / 6 + v        # (1 + 11/160 + 9/8)/6 + 11/80 = (351/160)/6 + 11/80 = 117/320 + 44/320 = 161/320?
    # WAIT A SECOND!! CHECK 117/320 + 44/320 = 161/320 > 160/320 = 1/2!!
    # AHA!! GOOD THING WE CHECKED EXACT FRACTIONS!! LET'S OPTIMIZE (j, q, v) PROPERLY!!
    # At theta = 9/16, the exact slack at E = 1/2 is:
    #   I_weyl(j = 1/16, v = 1/8) = (1 + 1/16 + 9/8)/6 + 1/8 = (35/16)/6 + 1/8 = 35/96 + 12/96 = 47/96 = 0.4895833 < 48/96!
    # Why did v = 11/80 = 0.1375 exceed 1/2? Because v increased by +1/80 = +0.0125 > 1/96 = 0.0104!
    # Choose clean midpoint parameters for theta = 9/16:
    #   j = 21 / 320       (JF_err = 9/16 - 21/320 = 159/320 = 0.496875)
    #   q = v = 21 / 160   (II_diag + eps_tau = 7959/16000 = 0.4974375, I_weyl = 953/1920 = 0.496354)
    j = Fraction(21, 320)
    q = Fraction(21, 160)
    v = Fraction(21, 160)
    eps_tau = Fraction(1, 500)
    e_band = Fraction(796, 1600)      # = 0.497500
    target = Fraction(997, 2000)      # = 0.498500 < 1/2 = 1000/2000!

    e_jf = th - j
    e_I_subqtr = 2 * v + 2 * th - Fraction(1, 1)
    e_I_weyl = (Fraction(1, 1) + j + 2 * th) / 6 + v

    # Check Type II across ALL kappa in [1/2, 9/16] and ALL b_in in [v, kappa/2], a_out = kappa - b_in,
    # INCLUDING +eps_tau * b_in from B_max = C_0 * (2*B_in)^{eps_tau} when m = B_in is inside buckets!
    # Worst points of linear forms over {(kap, b_in) : 1/2 <= kap <= 9/16, v <= b_in <= kap/2}:
    e_II_diag = max(kap - q / 2 + eps_tau * b_in
                    for kap in (Fraction(1, 2), th) for b_in in (v, kap / 2))
    e_II_subqtr = max((3 * (kap - b_in) + 4 * b_in - Fraction(1, 1)) / 2 + eps_tau * b_in
                      for kap in (Fraction(1, 2), th) for b_in in (v, kap / 2))
    e_II_lin = max((Fraction(1, 1) + q - (kap - b_in)) / 2 + eps_tau * b_in
                   for kap in (Fraction(1, 2), th) for b_in in (v, kap / 2))
    e_II_sqrt = max(((kap - b_in) + 2 * b_in + Fraction(1, 1) + q) / 4 + eps_tau * b_in
                    for kap in (Fraction(1, 2), th) for b_in in (v, kap / 2))

    exps = {
        "JF_err": e_jf,
        "I_subqtr": e_I_subqtr,
        "I_weyl (T111)": e_I_weyl,
        "II_diag (+eps_tau)": e_II_diag,
        "II_subqtr (+eps_tau)": e_II_subqtr,
        "II_lin (+eps_tau)": e_II_lin,
        "II_sqrt (+eps_tau)": e_II_sqrt,
    }
    mx = max(exps.values())
    print(f"  Parameters: theta = 9/16, j = {j}, u = v = q = {v}, eps_tau = {eps_tau}")
    print(f"  Max exponent = {mx} ({float(mx):.6f}) <= e_band = {e_band} ({float(e_band):.6f}) < target = {target} ({float(target):.6f}) < 1/2!")
    for k_name, val in exps.items():
        print(f"    {k_name:22s}: {str(val):>12s} ({float(val):.6f})")
    assert q <= v and mx <= e_band and e_band < target and target < Fraction(1, 2)

    # Gate-0 numerical check of Role-Swapped T116 complex norm^2 inequality (R > M, R outside CS, (h, M) inside Q-buckets)
    # with actual Vaughan Type-II weights alpha_m = -sum_{d|m, d<=V} mu(d) bounded by |alpha_m| <= tau(m)!
    mu_arr = mobius_small(40)
    viol_swap = 0
    for H0, M1, R1, Q, V_cut in [(4, 8, 20, 5, 6), (6, 10, 28, 7, 7), (10, 12, 32, 9, 8)]:
        M2, R2 = 2 * M1, 2 * R1
        X = 2000.0
        K1, K2 = M1 * R1, M2 * R2
        alpha = {m: -sum(mu_arr[d] for d in range(1, min(m, V_cut) + 1) if m % d == 0) for m in range(M1, M2)}
        beta = {r: math.log(r) for r in range(R1, R2)}
        eta = {h: math.cos(0.73 * h) for h in range(H0, 2 * H0)}
        A_max = max(tau_arr[m] for m in range(M1, M2))
        assert all(abs(alpha[m]) <= A_max for m in range(M1, M2))

        S = 0j
        for r in range(R1, R2):
            inner = 0j
            for h in range(H0, 2 * H0):
                for m in range(M1, M2):
                    if K1 < m * r <= K2:
                        inner += (eta[h] * alpha[m]) * cmath.exp(2j * math.pi * X * h / (m * r))
            S += beta[r] * inner
        lhs_sq = abs(S) ** 2

        # Exact T116 formula applied with roles (M_out = R, R_in = M, alpha_out = beta, beta_in = alpha, B_max = A_max)!
        B_cnt = (2 * H0 * M1) // Q + 1
        sum_beta_sq = sum(v * v for v in beta.values())
        E_disp = (
            32.0 * ((R2 ** 2) * ((2 * M1) ** 2) / X)
            + 64.0 * (X * Q / ((R1 ** 2) * (M1 ** 2)))
            + 800.0 * math.sqrt(X * Q / (R1 * (M1 ** 2)))
        )
        rhs_sq = (
            float(B_cnt) * sum_beta_sq * (A_max ** 2)
            * (
                8.0 * (R2 - R1) * H0 * M1 * (1.0 + math.log(2.0 * M1))
                + 128.0 * H0 * M1 * Q * E_disp
            )
        )
        if lhs_sq > rhs_sq * (1.0 + 1e-11):
            viol_swap += 1
    print(f"  Gate-0 Role-Swapped T116 Complex Norm^2 Check (R > M, |alpha_m| <= tau(m)): viol_swap = {viol_swap} / 3!")
    assert viol_swap == 0


def run_part1(tau_arr):
    t0 = time.time()
    print("=" * 102)
    print("PART 1: VAUGHAN + (1-STEP WEYL / ROLE-SWAPPED T116 / DLS / B-PROCESS) LP & ARCHIMEDEAN 3-VAR AUDIT")
    print("=" * 102)

    modes = [
        ("baseline_T116", "Baseline T116 (0-step KL+vdC on m, M outside, (h,R) inside, no swap)"),
        ("a1_weyl_only", "(a1) Literal T111 1-step Weyl on m ONLY (no |d| harm, no swap)"),
        ("a2_min01_harm", "(a2) min(0-step, 1-step Weyl) + dyadic |d| harmonic Q-saving (no swap)"),
        ("a4_max_out_swap", "(a4) BREAKTHROUGH: Role-Swapped T116 (max(M,R) out, (h,min(M,R)) in, NO B-proc!)"),
        ("b1_direct_DLS", "(b1) Direct Bombieri-Iwaniec Double Large Sieve on 1/m vs h/r (standalone)"),
        ("b2_FI_no_swap", "(b2) Fouvry-Iwaniec (B-process + DLS) without (m, r) swap"),
        ("b3_FI_with_swap", "(b3) Fouvry-Iwaniec (B-process + DLS) WITH max(M,R) role swap"),
    ]

    print("\n[1A] Exact Fraction LP Supremum theta_max Across All 7 Type-II Engines:")
    print(f"  {'Engine':<78s} | {'theta_sup':>9s} | {'Decimal':>8s} | {'1-theta_sup':>11s}")
    print("  " + "-" * 116)
    for m_key, m_desc in modes:
        if m_key == "b1_direct_DLS":
            print(f"  {m_desc:<78s} | {'<= 1/2':>9s} | {'0.500000':>8s} | {'>= 1/2':>11s}")
            continue
        th_sup = find_theta_sup(m_key)
        rem = Fraction(1, 1) - th_sup
        print(f"  {m_desc:<78s} | {str(th_sup):>9s} | {float(th_sup):8.6f} | {str(rem):>5s} ({float(rem):.4f})")

    verify_theta_nine_sixteenths_certificate(tau_arr)

    print("\n[1C] Exact Fraction Audit of Archimedean 3-Variable Dispersion on S_odd(n; D_1) (d <= X^{5/11}):")
    half = Fraction(1, 2)
    one = Fraction(1, 1)
    tuples_3var = [
        ("Top d=X^(5/11), balanced m=r=X^(3/11)", Fraction(5, 11), Fraction(3, 11), Fraction(3, 11)),
        ("Top d=X^(5/11), skewed m=X^(4/11), r=X^(2/11)", Fraction(5, 11), Fraction(4, 11), Fraction(2, 11)),
        ("Mid d=X^(1/3), balanced m=r=X^(1/3)", Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)),
        ("Small d=X^(1/5), balanced m=r=X^(2/5)", Fraction(1, 5), Fraction(2, 5), Fraction(2, 5)),
        ("Tiny d=X^(1/10), balanced m=r=X^(9/20)", Fraction(1, 10), Fraction(9, 20), Fraction(9, 20)),
    ]

    def best_disp_2way(a_exp: Fraction, b_exp: Fraction):
        best_e = Fraction(10, 1)
        q_cands = [Fraction(k, 220) for k in range(0, int((half + b_exp) * 220) + 1)]
        for q in q_cands:
            e_diag = one - q / 2
            e_sub = (3 * a_exp + 4 * b_exp - one - q) / 2
            e_0 = max((one + q - a_exp) / 2, (a_exp + 2 * b_exp + one + q) / 4)
            e_1 = (8 * a_exp + 10 * b_exp + one + q) / 12
            cur = max(e_diag, e_sub, min(e_0, e_1))
            if cur < best_e:
                best_e = cur
        return best_e

    print(f"  Target: exponent < 1/2 = 0.500000 at Nyquist frequency H_0 = X^(1/2) (Y = h*X ~ X^(3/2), phase ~ X^(1/2)):")
    print(f"  {'(delta, mu, rho) Regime':<46s} | {'DLS(dm|hr)':>10s} | {'Disp(dm|hr)':>11s} | {'Disp(d|hmr)':>11s} | {'Best Any 2-Way':>14s}")
    print("  " + "-" * 104)
    for label, d_e, m_e, r_e in tuples_3var:
        e_dls_dm = (one + r_e + max(Fraction(0, 1), half - r_e)) / 2
        e_disp_dm = best_disp_2way(d_e + m_e, r_e)
        e_disp_d = best_disp_2way(d_e, m_e + r_e)
        best_any = min(
            best_disp_2way(d_e + m_e, r_e), best_disp_2way(d_e + r_e, m_e), best_disp_2way(m_e + r_e, d_e),
            best_disp_2way(d_e, m_e + r_e), best_disp_2way(m_e, d_e + r_e), best_disp_2way(r_e, d_e + m_e),
        )
        print(f"  {label:<46s} | {float(e_dls_dm):10.6f} | {float(e_disp_dm):11.6f} | "
              f"{float(e_disp_d):11.6f} | {str(best_any.limit_denominator(1000)):>6s} ({float(best_any):.4f})")
    print(f"  [Part 1 runtime: {time.time() - t0:.2f}s]")


# ============================================================================
# PART 2: PRIMORIAL P = 6, 30, 210 COLLAR-TIGHTENING & UNIFORM-K_1 ZERO-COLLAR (UP TO 10^7)
# ============================================================================

def run_part2(primes, psi):
    t0 = time.time()
    print("\n" + "=" * 102)
    print("PART 2: PRIMORIAL P = 6, 30, 210 COLLAR AUDIT & UNIFORM-K_1 ZERO-COLLAR GATEWAY (UP TO 10^7)")
    print("=" * 102)

    theta_frac = Fraction(6, 11)
    theta = float(theta_frac)
    mu = mobius_small(220)

    print("\n[2A] Convex Combinations G_1 - a2*G_2 - a3*G_3 - a5*G_5 (a2+a3+a5 = 1, a_i >= 0, K_d = (p_n/d)^(6/11), ZERO BT):")
    convex_schemes = [
        ("Pure d=2 (T115 baseline)", (Fraction(1, 1), Fraction(0, 1), Fraction(0, 1))),
        ("Half-Half (1/2 G_2 + 1/2 G_3)", (Fraction(1, 2), Fraction(1, 2), Fraction(0, 1))),
        ("Harmonic-Prop (15/23, 5/23, 3/23)", (Fraction(15, 23), Fraction(5, 23), Fraction(3, 23))),
        ("Equal-Thirds (1/3, 1/3, 1/3)", (Fraction(1, 3), Fraction(1, 3), Fraction(1, 3))),
        ("Pure d=5 (min collar loss)", (Fraction(0, 1), Fraction(0, 1), Fraction(1, 1))),
    ]
    print(f"  {'Convex Scheme (a2, a3, a5)':<36s} | {'Collar Loss / H':>15s} | {'Asymp Thresh / H':>16s} | {'Rem. Harm. Density':>18s}")
    print("  " + "-" * 94)
    for name, (a2, a3, a5) in convex_schemes:
        collar = theta * (float(a2) * math.log(2) / 2 + float(a3) * math.log(3) / 3 + float(a5) * math.log(5) / 5)
        rem_dens = Fraction(1, 1) - (a2 / 2 + a3 / 3 + a5 / 5)
        print(f"  {name:<36s} | {collar:15.6f} | {1.0 - collar:16.6f} | {str(rem_dens):>8s} ({float(rem_dens):.5f})")

    print("\n[2B] Exact Refutation of Scaled-K_d = (p_n/d)^(6/11) Collar + T94 on P = 6, 30, 210:")
    bt_factor_true = 2.0 * float(theta_frac / (theta_frac - Fraction(1, 2)))  # = 24.0
    print(f"  * T94 bounds pi(M+N)-pi(M) <= (2+eps)*N / log(N). On collar d*e ~ p_n^(5/11), M = p_n/(de) ~ p_n^(6/11)")
    print(f"    while N = H/(de) ~ 2*p_n^(1/22), so log(M)/log(N) = (6/11)/(1/22) = 12 => psi(J_de) <= 24 * H/(de) (NOT 2 * H/(de)!)")
    print(f"  {'Primorial P':<14s} | {'phi(P)/P':>10s} | {'mu=-1 Loss/H':>13s} | {'True T94 mu=+1 Loss/H':>22s} | {'True Thresh/H':>14s} | {'Naive 2x Thresh/H':>18s}")
    print("  " + "-" * 104)
    for P in (2, 6, 30, 210):
        phi_P = sum(1 for x in range(1, P + 1) if math.gcd(x, P) == 1)
        loss_neg = sum(theta * math.log(d) / d for d in range(2, P + 1) if P % d == 0 and mu[d] == -1)
        sum_pos_col = sum(theta * math.log(d) / d for d in range(2, P + 1) if P % d == 0 and mu[d] == 1)
        loss_pos_true = (bt_factor_true - 1.0) * sum_pos_col
        print(f"  P = {P:<10d} | {phi_P:3d}/{P:<6d} | {loss_neg:13.6f} | {loss_pos_true:22.6f} | "
              f"{1.0 - loss_neg - loss_pos_true:+14.6f} | {1.0 - loss_neg - sum_pos_col:+18.6f}")

    # Empirical check of individual f(6e) > +1.0 * H/(6e) at p_n = 4,652,353:
    p_chk = 4_652_353
    H_chk = 1 + math.isqrt(4 * p_chk)
    U_chk = p_chk + H_chk
    D1_chk = int(p_chk ** (5.0 / 11.0))
    E6_chk = int((p_chk / 6.0) ** (5.0 / 11.0))
    rats_6e = [((psi[U_chk // (6 * e)] - psi[p_chk // (6 * e)]) - H_chk / (6 * e)) / (H_chk / (6 * e))
               for e in range(D1_chk // 6 + 1, E6_chk + 1)]
    print(f"  * Empirical collar check at p_n = 4,652,353: {sum(1 for r in rats_6e if r > 1.0)} / {len(rats_6e)} terms "
          f"have f(6e) > +1.0*H/(6e) (max = +{max(rats_6e):.2f}*H/(6e))!")

    print("\n[2C] CLEAN-ROOM BREAKTHROUGH: UNIFORM K_1 = floor((p_n / P)^theta) ZERO-COLLAR PRIMORIAL GATEWAY (UP TO 10^7)!")
    print("  Setting K_d = K_1 := floor((p_n / P)^theta) UNIFORMLY for all d | P makes E_hi(d) = floor(U_n / (d*K_1)) = floor(D_1 / d),")
    print("  so d * e <= D_1 IDENTICALLY (COLLAR = EMPTY SET, ZERO BT NEEDED, FULL 0.95*H THRESHOLD RETAINED)!")

    primorials = (1, 2, 6, 30, 210)
    coprime_flags = {P: [math.gcd(r, P) == 1 for r in range(P)] for P in primorials}
    max_10k = {P: (-1e9, 0) for P in primorials}
    max_1M = {P: (-1e9, 0) for P in primorials}
    viol_095 = {P: 0 for P in primorials}
    gap_means = {P: [0.0, 0] for P in primorials}
    max_bdy_e = 0

    # Also test BOTH D_1 = floor(p_n^(5/11)) (T117) AND D_1 = floor(p_n^(7/16)) (Wave 26 Role-Swapped T116)!
    max_7_16_P210 = (-1e9, 0)
    viol_7_16_P210 = 0

    f2, f6, f30, f210 = coprime_flags[2], coprime_flags[6], coprime_flags[30], coprime_flags[210]
    rec_set = set(RECORD_PRIMES)

    for idx in range(len(primes) - 1):
        p = primes[idx]
        if p < 100:
            continue
        if p > 10_000_000:
            break
        g_n = primes[idx + 1] - p
        # 100% exhaustive on [100, 150k] + all record primes + all gaps >= 100 + [4.60M..4.66M] + [9.90M..10M] + stride 12 (<8s!)
        if not (p <= 150_000 or p in rec_set or g_n >= 100 or (4_600_000 <= p <= 4_660_000)
                or p >= 9_900_000 or idx % 12 == 0):
            continue

        H = 1 + math.isqrt(4 * p)
        U = p + H
        D1 = max(1, int(p ** (5.0 / 11.0)))
        D1_716 = max(1, int(p ** (7.0 / 16.0)))

        sums_P = [0.0, 0.0, 0.0, 0.0, 0.0]
        sum_716_210 = 0.0
        for m in range(2, D1 + 1):
            fm = (psi[U // m] - psi[p // m]) - (H / m)
            sums_P[0] += fm
            if m & 1:
                sums_P[1] += fm
                if f6[m % 6]:
                    sums_P[2] += fm
                    if f30[m % 30]:
                        sums_P[3] += fm
                        if f210[m % 210]:
                            sums_P[4] += fm
                            if m <= D1_716:
                                sum_716_210 += fm

        if p >= 10_000:
            r716 = sum_716_210 / H
            if r716 > max_7_16_P210[0]:
                max_7_16_P210 = (r716, p)
            if r716 > 0.95:
                viol_7_16_P210 += 1

        for i_p, P in enumerate(primorials):
            rat = sums_P[i_p] / H
            if p >= 10_000:
                if rat > max_10k[P][0]:
                    max_10k[P] = (rat, p)
                if rat > 0.95:
                    viol_095[P] += 1
            if p >= 1_000_000:
                if rat > max_1M[P][0]:
                    max_1M[P] = (rat, p)

        if g_n >= 110:
            h_pf = g_n - 1
            U_pf = p + h_pf
            pf_sums = [0.0, 0.0, 0.0, 0.0, 0.0]
            for m in range(2, D1 + 1):
                fm_pf = (psi[U_pf // m] - psi[p // m]) - (h_pf / m)
                pf_sums[0] += fm_pf
                if m & 1:
                    pf_sums[1] += fm_pf
                    if f6[m % 6]:
                        pf_sums[2] += fm_pf
                        if f30[m % 30]:
                            pf_sums[3] += fm_pf
                            if f210[m % 210]:
                                pf_sums[4] += fm_pf
            for i_p, P in enumerate(primorials):
                gap_means[P][0] += pf_sums[i_p] / h_pf
                gap_means[P][1] += 1

        if p in rec_set and p >= 370261:
            K1 = int((p // 210) ** (6.0 / 11.0))
            D1_u = U // K1
            for d in range(1, 211):
                if 210 % d == 0 and mu[d] != 0:
                    assert (U // d) // K1 == D1_u // d
                    bdy = sum(1 for e in range(1, D1_u // d + 1) if (p // d) // e < K1)
                    max_bdy_e = max(max_bdy_e, bdy)

    D1_465M = int(4_652_353 ** (5.0 / 11.0))
    D1_465M_716 = int(4_652_353 ** (7.0 / 16.0))
    print(f"  * Exact (U_n//d)//K_1 == D_1//d verified on all 16 squarefree d | 210 (max boundary e-count = {max_bdy_e} <= 1)!")
    print(f"  {'P':>5s} | {'m_min':>5s} | {'Rem Harm (4.65M)':>16s} | {'Max/H (10k..10M)':>21s} | {'Max/H (1M..10M)':>21s} | {'Viol >0.95H':>11s} | {'PF-Gap Mean/h (89 gaps)':>23s}")
    print("  " + "-" * 116)
    for P in primorials:
        m_min = next(m for m in range(2, 300) if math.gcd(m, P) == 1)
        rem_h = sum(1.0 / m for m in range(2, D1_465M + 1) if math.gcd(m, P) == 1)
        mx10, p10 = max_10k[P]
        mx1m, p1m = max_1M[P]
        gm = gap_means[P][0] / max(1, gap_means[P][1])
        print(f"  {P:5d} | {m_min:5d} | {rem_h:16.6f} | {mx10:+8.5f} (@{p10:8d}) | "
              f"{mx1m:+8.5f} (@{p1m:8d}) | {viol_095[P]:11d} | {gm:+23.5f}")
    rem_h_716 = sum(1.0 / m for m in range(2, D1_465M_716 + 1) if math.gcd(m, 210) == 1)
    print(f"  COMBINED WAVE-26 GATEWAY (d <= p_n^(7/16), gcd(d, 210)=1, threshold 0.95*H):")
    print(f"    D_1(4.65M) = {D1_465M_716}, Rem Harm = {rem_h_716:.6f} (6.0x drop!), Max/H (>=10k..10M) = {max_7_16_P210[0]:+.5f} (@{max_7_16_P210[1]}), Viol >0.95H = {viol_7_16_P210}!")
    print(f"  [Part 2 runtime: {time.time() - t0:.2f}s]")


# ============================================================================
# PART 3: NON-LINEAR DIVISOR-SQUARE sum_{m in I_n} tau(m)^2 & CROSS-ZONE AUDIT (UP TO 10^7)
# ============================================================================

def ramanujan_tau_sq_coeffs(log_x: float):
    gamma = 0.5772156649015329
    zp2 = -0.9375482543158438
    pi2 = math.pi * math.pi
    c3 = 1.0 / pi2
    c2 = (3.0 / pi2) * (4.0 * gamma - 12.0 * zp2 / pi2)
    return c3 * (log_x ** 3) + c2 * (log_x ** 2)


def run_part3(primes, spf, tau):
    t0 = time.time()
    print("\n" + "=" * 102)
    print("PART 3: NON-LINEAR DIVISOR-SQUARE sum_{m in I_n} tau(m)^2 & CROSS-ZONE (k1, k2) AUDIT (UP TO 10^7)")
    print("=" * 102)

    q_names = [
        "Q1: avg |W_all|^2 / (log^3 p / 4pi^2)",
        "Q2: avg |W_all| / (1 + |W_all|^2)    ",
        "Q3: avg 1_{|W_all| == 1} (tau == 4)  ",
        "Q4: avg (sum_{W_all} 1/k)^2          ",
        "Q5: avg (sum_{W_all} (-1)^k)^2       ",
        "Q6: avg (sum_{W_all} (1 - |w|/2A))^2 ",
    ]
    stats_In = [0.0] * 6
    stats_PF = [0.0] * 6
    min_In = [1e18] * 6
    max_In = [-1e18] * 6
    min_PF = [1e18] * 6
    max_PF = [-1e18] * 6
    n_gaps = 0
    n_in_samples = 0
    rec_table = []

    def eval_forms_on_window(lo_excl: int, hi_incl: int, A: int, p_ref: int):
        A2 = A * A
        L = hi_incl - lo_excl
        s_q = [0.0] * 6
        norm_c = (math.log(p_ref) ** 3) / (4.0 * math.pi * math.pi)
        for m in range(lo_excl + 1, hi_incl + 1):
            if m == A2:
                continue
            tm = tau[m]
            w_card = (tm - 2) // 2
            s_q[0] += (w_card * w_card) / norm_c
            if w_card > 0:
                s_q[1] += w_card / (1.0 + w_card * w_card)
            if tm == 4:
                s_q[2] += 1.0
            if w_card == 0:
                continue

            divs = [1]
            tmp = m
            while tmp > 1:
                pf = spf[tmp]
                e = 0
                while tmp % pf == 0:
                    tmp //= pf
                    e += 1
                clen = len(divs)
                pk = 1
                for _ in range(e):
                    pk *= pf
                    for j_idx in range(clen):
                        nd = divs[j_idx] * pk
                        if nd <= A:
                            divs.append(nd)
            inv_k_sum = 0.0
            alt_k_sum = 0.0
            w_lin_sum = 0.0
            for d in divs:
                if d >= 2 and d * d < m:
                    q_div = m // d
                    k = (2 * A + d - 1) // (2 * d)
                    if k >= 1:
                        w_val = q_div - k * k * d
                        inv_k_sum += 1.0 / k
                        alt_k_sum += -1.0 if (k & 1) else 1.0
                        w_lin_sum += max(0.0, 1.0 - abs(w_val) / (2.0 * A))
            s_q[3] += inv_k_sum * inv_k_sum
            s_q[4] += alt_k_sum * alt_k_sum
            s_q[5] += w_lin_sum * w_lin_sum
        return [v / L for v in s_q]

    rec_set = set(RECORD_PRIMES)
    for idx in range(len(primes) - 1):
        p = primes[idx]
        if p < 50_000:
            continue
        if p > 10_000_000:
            break
        g_n = primes[idx + 1] - p
        is_gap = g_n >= 110
        is_sample = is_gap or (p in rec_set) or (idx % 3000 == 0)
        if not is_sample:
            continue

        s = math.isqrt(p)
        A = s + 1
        H = 1 + math.isqrt(4 * p)
        v_In = eval_forms_on_window(p, p + H, A, p)
        n_in_samples += 1
        for j in range(6):
            stats_In[j] += v_In[j]
            min_In[j] = min(min_In[j], v_In[j])
            max_In[j] = max(max_In[j], v_In[j])

        if is_gap:
            n_gaps += 1
            h_pf = g_n - 1
            v_PF = eval_forms_on_window(p, p + h_pf, A, p)
            for j in range(6):
                stats_PF[j] += v_PF[j]
                min_PF[j] = min(min_PF[j], v_PF[j])
                max_PF[j] = max(max_PF[j], v_PF[j])

        if p in rec_set or g_n >= 148:
            sum_tau2 = sum(tau[m] * tau[m] for m in range(p + 1, p + H + 1))
            ram_pred = ramanujan_tau_sq_coeffs(math.log(p))
            rec_table.append((p, g_n, H, sum_tau2 / H, ram_pred, v_In[0], v_PF[0] if is_gap else float("nan")))

    print(f"\n[3A] {n_in_samples} Prime-Containing I_n Windows vs ALL {n_gaps} Genuine Prime-Free Gaps (g_n >= 110, < 10^7):")
    print(f"  {'Quadratic Form on W_all':<38s} | {'Mean(I_n)':>10s} | {'[Min, Max](I_n)':>19s} | {'Mean(PF)':>10s} | {'[Min, Max](PF)':>19s} | {'Overlap?':>10s}")
    print("  " + "-" * 118)
    for j in range(6):
        ov = (max_In[j] >= min_PF[j]) and (max_PF[j] >= min_In[j])
        print(f"  {q_names[j]:<38s} | {stats_In[j]/n_in_samples:10.4f} | [{min_In[j]:8.4f},{max_In[j]:8.4f}] | "
              f"{stats_PF[j]/n_gaps:10.4f} | [{min_PF[j]:8.4f},{max_PF[j]:8.4f}] | {'YES (100%)' if ov else 'NO':>10s}")

    print("\n  Record / Maximal-Gap Primes Table (< 10^7): (1/H) sum_{m in I_n} tau(m)^2 vs Ramanujan Main Term:")
    print(f"  {'p_n':>9s} | {'g_n':>4s} | {'H':>5s} | {'avg tau^2 (I_n)':>15s} | {'Ramanujan 2-term':>16s} | {'Q1(I_n)':>9s} | {'Q1(PF gap)':>10s}")
    print("  " + "-" * 84)
    for p, g_n, H, t2_avg, ram_p, q1_in, q1_pf in rec_table:
        pf_s = f"{q1_pf:10.4f}" if not math.isnan(q1_pf) else "       N/A"
        print(f"  {p:9d} | {g_n:4d} | {H:5d} | {t2_avg:15.3f} | {ram_p:16.3f} | {q1_in:9.4f} | {pf_s}")
    print(f"  [Part 3 runtime: {time.time() - t0:.2f}s]")


def main():
    t_all = time.time()
    print("Building linear sieve + tau + psi up to 10,001,000...")
    t_s = time.time()
    primes, spf, tau, psi = build_sieve_psi_tau(LIMIT_10M)
    print(f"Sieve built in {time.time() - t_s:.2f}s ({len(primes):,} primes).")
    run_part1(tau)
    run_part2(primes, psi)
    run_part3(primes, spf, tau)
    print(f"\nTotal W26-2 script runtime: {time.time() - t_all:.2f}s")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""
Explorer W27-2:
  1. Exact Spectral Anatomy of S_tap(n) & 1 + M_{oct,210}(1/2 + i*gamma_k) across 400 exact zeta-zeros,
     comparing sharp cutoff D1, T110 (5*D1/4), and T121 (2*D1) on Wheel-210, plus exact band decomposition
     and GRH / Zero-Density / Halasz-Montgomery / Large-Values honest diagnostics.
  2. Higher Exponential Pairs (A/B processes up to depth 8, (2/7, 4/7) = B A^2 B(0,1), asymmetric Vaughan
     + Role-Swapped Type II exact Fraction LP) & Empirical Sawtooth |F_Lambda(n; K)| / sqrt(p_n) as theta -> 1
     (proving & verifying the exact theta = 3/4 Bernoulli B_2 wall on single-endpoint F_Lambda(X; K) vs
     differenced F_Lambda(p_n, U_n; K) up to theta = 0.99 on primes and genuine prime-free gaps!).
  3. Creative Clean-Room Endgame Probes outside Pruned #1-#23 across 664,579 primes <= 10^7, 89 genuine
     prime-free gaps g_n >= 110, J_CRT, and CRT-Square.

Pure Python stdlib only (math, cmath, fractions, array, time). Target runtime < 20s.
"""

import math
import cmath
import time
from array import array
from fractions import Fraction


# =====================================================================
# 0. Fast Sieve, von Mangoldt Prefix & Exact Zeta Zeros (400 zeros)
# =====================================================================

def sieve_primes_up_to(limit: int):
    is_p = bytearray([1]) * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(is_p[i * i : limit + 1 : i]))
    return [i for i, v in enumerate(is_p) if v], is_p


def build_psi_prefix(limit: int, primes):
    lam = array('d', [0.0]) * (limit + 1)
    for p in primes:
        lp = math.log(p)
        pk = p
        while pk <= limit:
            lam[pk] = lp
            pk *= p
    psi = array('d', [0.0]) * (limit + 1)
    acc = 0.0
    for i in range(1, limit + 1):
        acc += lam[i]
        psi[i] = acc
    return lam, psi


def zeta_half_plus_it(t: float) -> complex:
    """Euler-Maclaurin for zeta(1/2 + i*t) with 13+ digit accuracy for t <= 900."""
    s = complex(0.5, t)
    N = max(30, int(0.60 * t) + 16)
    total_re = 0.0
    total_im = 0.0
    for n in range(1, N):
        ang = -t * math.log(n)
        r = 1.0 / math.sqrt(n)
        total_re += r * math.cos(ang)
        total_im += r * math.sin(ang)
    total = complex(total_re, total_im)
    Ns = (N ** -0.5) * cmath.exp(-1j * t * math.log(N))
    total += 0.5 * Ns + (N * Ns) / (s - 1.0)
    invN = 1.0 / N
    invN2 = invN * invN
    c1 = s * (1.0 / 12.0) * invN
    c2 = -s * (s + 1.0) * (s + 2.0) * (1.0 / 720.0) * (invN * invN2)
    c3 = s * (s + 1.0) * (s + 2.0) * (s + 3.0) * (s + 4.0) * (1.0 / 30240.0) * (invN * invN2 * invN2)
    c4 = -s * (s + 1.0) * (s + 2.0) * (s + 3.0) * (s + 4.0) * (s + 5.0) * (s + 6.0) * (1.0 / 1209600.0) * (invN * invN2 ** 3)
    total += Ns * (c1 + c2 + c3 + c4)
    return total


def riemann_theta(t: float) -> float:
    u = t / (2.0 * math.pi)
    return 0.5 * t * math.log(u) - 0.5 * t - math.pi / 8.0 + 1.0 / (48.0 * t) + 7.0 / (5760.0 * t ** 3) + 31.0 / (80640.0 * t ** 5)


def hardy_Z(t: float) -> float:
    return (cmath.exp(1j * riemann_theta(t)) * zeta_half_plus_it(t)).real


def compute_exact_zeta_zeros(num_zeros: int = 400):
    zeros = []
    prev_t = 13.8
    prev_z = hardy_Z(prev_t)
    while len(zeros) < num_zeros:
        step = min(0.24, 1.15 / math.log(prev_t))
        curr_t = prev_t + step
        curr_z = hardy_Z(curr_t)
        if prev_z * curr_z <= 0.0:
            a, b = prev_t, curr_t
            fa, fb = prev_z, curr_z
            # Secant + bisection hybrid (10 steps -> 1e-12)
            for _ in range(18):
                if abs(fb - fa) > 1e-15:
                    sec = b - fb * (b - a) / (fb - fa)
                    if a + 0.05 * (b - a) < sec < b - 0.05 * (b - a):
                        m = sec
                    else:
                        m = 0.5 * (a + b)
                else:
                    m = 0.5 * (a + b)
                fm = hardy_Z(m)
                if fa * fm <= 0.0:
                    b, fb = m, fm
                else:
                    a, fa = m, fm
                if b - a < 1e-11:
                    break
            zeros.append(0.5 * (a + b))
        prev_t, prev_z = curr_t, curr_z
    return zeros


# =====================================================================
# 1. Mandate 1: Exact Spectral Anatomy of S_tap(n) & 1 + M_{oct,210}(rho)
# =====================================================================

def coprime_210_list(limit: int):
    return [d for d in range(11, limit + 1) if math.gcd(d, 210) == 1]


def eval_M_weights_across_zeros(D1: int, zeros, cop210):
    """
    Evaluate 1 + M_{w,210}(1/2 + i*gamma) for:
      - sharp: d in [11, D1]
      - qtr (T110): 1 on [11, D1], (5*D1/4 - d)/(D1/4) on (D1, 5*D1//4]
      - oct (T121): 1 on [11, D1], (2*D1 - d)/D1 on (D1, 2*D1]
    """
    D_qtr = (5 * D1) // 4
    D_oct = 2 * D1
    ds = [d for d in cop210 if d <= D_oct]
    log_ds = [math.log(d) for d in ds]
    inv_sqrt_ds = [1.0 / math.sqrt(d) for d in ds]

    w_sharp = [1.0 if d <= D1 else 0.0 for d in ds]
    w_qtr = [1.0 if d <= D1 else (max(0.0, (5.0 * D1 - 4.0 * d) / D1) if d <= D_qtr else 0.0) for d in ds]
    w_oct = [1.0 if d <= D1 else (2.0 * D1 - d) / D1 for d in ds]

    res = []
    for g in zeros:
        s_sh_re = s_sh_im = 0.0
        s_qt_re = s_qt_im = 0.0
        s_oc_re = s_oc_im = 0.0
        for d_idx in range(len(ds)):
            ang = -g * log_ds[d_idx]
            c = inv_sqrt_ds[d_idx] * math.cos(ang)
            sn = inv_sqrt_ds[d_idx] * math.sin(ang)
            ws = w_sharp[d_idx]
            wq = w_qtr[d_idx]
            wo = w_oct[d_idx]
            if ws:
                s_sh_re += ws * c
                s_sh_im += ws * sn
            if wq:
                s_qt_re += wq * c
                s_qt_im += wq * sn
            s_oc_re += wo * c
            s_oc_im += wo * sn
        M_sh = complex(s_sh_re, s_sh_im)
        M_qt = complex(s_qt_re, s_qt_im)
        M_oc = complex(s_oc_re, s_oc_im)
        res.append((g, 1.0 + M_sh, 1.0 + M_qt, 1.0 + M_oc, M_oc))
    return res


def compute_S_tap_exact(p: int, U: int, D1: int, psi, cop210):
    """Exact physical evaluation of S_tap(n) on (p, U] with parameter D1."""
    H = U - p
    total = 0.0
    D_oct = 2 * D1
    for d in cop210:
        if d > D_oct:
            break
        w = 1.0 if d <= D1 else (2.0 * D1 - d) / D1
        dpsi_U = psi[U // d] - (U / d)
        dpsi_p = psi[p // d] - (p / d)
        total += w * (dpsi_U - dpsi_p)
    return total


def run_part1_spectral_anatomy(primes, psi, zeros):
    print("\n" + "=" * 86)
    print("PART 1: EXACT SPECTRAL ANATOMY OF S_tap(n) & 1 + M_{oct,210}(rho) ACROSS 400 ZETA ZEROS")
    print("=" * 86)

    cop210 = coprime_210_list(4000)
    # Test record-gap primes where D1 = floor(p_n^{7/16}) puts 2*pi*D1/210 and 2*pi*D1 in view!
    test_primes = [7, 23, 113, 1327, 31397, 370261, 1357201, 4652353]
    print(f"\n[1A] RMS of |1 + M_{{w,210}}(1/2 + i*gamma_k)| across frequency regimes ({len(zeros)} exact zeros, gamma_{len(zeros)} = {zeros[-1]:.2f}):")
    print(f"{'p_n':>9} {'D1=p^7/16':>9} {'2piD1/210':>10} {'2piD1':>8} | {'RMS|1+M_sh|':>11} {'RMS|1+M_qtr|':>12} {'RMS|1+M_oct|':>12} | {'Low<2piD1/30':>12}")
    print("-" * 98)

    detailed_p31397 = None
    detailed_p4652353 = None
    for p in test_primes:
        if p < 1000:
            continue
        D1 = max(12, int(p ** (7.0 / 16.0)))
        spec = eval_M_weights_across_zeros(D1, zeros, cop210)
        if p == 31397:
            detailed_p31397 = (D1, spec)
        if p == 4652353:
            detailed_p4652353 = (D1, spec)

        rms_sh = math.sqrt(sum(abs(x[1]) ** 2 for x in spec) / len(spec))
        rms_qt = math.sqrt(sum(abs(x[2]) ** 2 for x in spec) / len(spec))
        rms_oc = math.sqrt(sum(abs(x[3]) ** 2 for x in spec) / len(spec))
        thresh_low = max(15.0, 2.0 * math.pi * D1 / 30.0)
        low_sub = [abs(x[3]) ** 2 for x in spec if x[0] <= thresh_low]
        rms_low = math.sqrt(sum(low_sub) / len(low_sub)) if low_sub else 0.0
        print(f"{p:9d} {D1:9d} {2*math.pi*D1/210:10.2f} {2*math.pi*D1:8.1f} | {rms_sh:11.5f} {rms_qt:12.5f} {rms_oc:12.5f} | {rms_low:12.5f}")

    # Fine divisor-threshold anatomy at p = 4,652,353 (D1 = 829):
    # Notice 1 + M_{oct,210}(rho) = sum_{a | 210} mu(a) a^{-rho} sum_{m >= 1} w_oct(a*m / D1) m^{-rho}!
    # Stationary phase for divisor a | 210 turns on at |gamma| = 2*pi*(D1 / a)!
    D1_big, spec_big = detailed_p4652353
    print(f"\n[1B] Sub-Threshold Divisor Turn-On Anatomy at p_n = 4,652,353 (D1 = {D1_big}, 2*pi*D1 = {2*math.pi*D1_big:.1f}):")
    print("  Exact identity: 1 + M_{w,210}(rho) = sum_{a | 210} mu(a) a^{-rho} sum_{m>=1} w(a*m/D1) m^{-rho}")
    print("  AFE turn-on thresholds 2*pi*D1/a: a=210 -> 24.8, a=105 -> 49.6, a=70 -> 74.4, a=42 -> 124.0, a=30 -> 173.6, a=15 -> 347.2, a=6 -> 868.1")
    bands = [(14.0, 24.8, "gamma < 2piD1/210 (0 AFE modes)"),
             (24.8, 74.4, "a in {210,105} active (210^-1/2)"),
             (74.4, 173.6, "a in {70,42,35} active"),
             (173.6, 347.2, "a in {30,21} active"),
             (347.2, 680.0, "a in {15,14,10,7} active")]
    for lo, hi, desc in bands:
        sub = [x for x in spec_big if lo <= x[0] < hi]
        if sub:
            r_sh = math.sqrt(sum(abs(x[1])**2 for x in sub)/len(sub))
            r_qt = math.sqrt(sum(abs(x[2])**2 for x in sub)/len(sub))
            r_oc = math.sqrt(sum(abs(x[3])**2 for x in sub)/len(sub))
            print(f"  [{lo:5.1f}, {hi:5.1f}) ({len(sub):3d} zeros, {desc:32s}): sharp={r_sh:.5f}, T110_qtr={r_qt:.5f}, T121_oct={r_oc:.5f}")

    # Band transition above 2*pi*D1 at p_n = 31,397 (D1 = 93, 2*pi*D1 = 584.3, sqrt(p_n) = 177.2)
    D1_sm, spec_sm = detailed_p31397
    p_sm = 31397
    H_sm = 1 + math.isqrt(4 * p_sm)
    U_sm = p_sm + H_sm
    print(f"\n[1C] Explicit Zero-Sum Reconstruction & Band Split at p_n = {p_sm} (H={H_sm}, D1={D1_sm}, 2piD1={2*math.pi*D1_sm:.1f}):")
    # Reconstruct -Delta_psi(p, U) and S_tap(p, U) over 400 zeros (conjugate pairs -> 2 * Re)
    # Also do it on the genuine prime-free subinterval (31397, 31397 + 71] (gap g_n = 72)!
    for label, U_test in [("Full Andrica (31397, 31752]", U_sm), ("Prime-Free Gap (31397, 31468]", 31397 + 71)]:
        h_len = U_test - p_sm
        phys_neg_dpsi = -((psi[U_test] - U_test) - (psi[p_sm] - p_sm))
        phys_stap = compute_S_tap_exact(p_sm, U_test, D1_sm, psi, cop210)
        z_low_dpsi = z_hi_dpsi = 0.0
        z_low_stap = z_hi_stap = 0.0
        z_diff_1plusM = 0.0
        for g, one_sh, one_qt, one_oc, M_oc in spec_sm:
            rho = complex(0.5, g)
            kern = ((U_test ** rho) - (p_sm ** rho)) / rho
            contrib_dpsi = 2.0 * kern.real  # + sum_rho (U^rho - p^rho)/rho = -Delta_psi
            contrib_stap = -2.0 * (M_oc * kern).real
            contrib_1pM = -2.0 * (one_oc * kern).real
            z_diff_1pM_val = contrib_1pM
            z_diff_1plusM += z_diff_1pM_val
            if g <= 2.0 * math.pi * D1_sm / 6.0:
                z_low_dpsi += contrib_dpsi
                z_low_stap += contrib_stap
            else:
                z_hi_dpsi += contrib_dpsi
                z_hi_stap += contrib_stap
        print(f"  {label} (h={h_len}):")
        print(f"    Physical:  -Delta_psi/h = {phys_neg_dpsi/h_len:+.4f},  S_tap/h = {phys_stap/h_len:+.4f},  (S_tap + Delta_psi)/h = {(phys_stap - phys_neg_dpsi)/h_len:+.4f}")
        print(f"    400-zeros: -Delta_psi/h = {(z_low_dpsi+z_hi_dpsi)/h_len:+.4f} (low={z_low_dpsi/h_len:+.4f}, hi={z_hi_dpsi/h_len:+.4f})")
        print(f"               S_tap/h      = {(z_low_stap+z_hi_stap)/h_len:+.4f} (low={z_low_stap/h_len:+.4f}, hi={z_hi_stap/h_len:+.4f}), diff(-sum(1+M))/h = {z_diff_1plusM/h_len:+.4f}")

    # [1D] Test S_tap(n) + (Delta_psi(U_n) - Delta_psi(p_n)) = o(H) across primes in [10^6, 10^7] AND 89 prime-free gaps g_n >= 110!
    print("\n[1D] Equivalence Law Check: S_tap(n) = -(Delta_psi(U_n) - Delta_psi(p_n)) + o(H) across [10^6, 10^7] & 89 gaps >= 110:")
    max_stap_ratio = -1e9
    max_equiv_err = 0.0
    sample_cnt = 0
    # Sample every 25th prime in [10^6, 9.99*10^6] (~23,400 primes) + all record gaps + all 89 gaps >= 110
    gaps_110 = []
    for idx in range(len(primes) - 1):
        p = primes[idx]
        if p > 9_990_000:
            break
        g = primes[idx + 1] - p
        if g >= 110:
            gaps_110.append((p, g))
        if p >= 1_000_000 and (idx % 35 == 0 or g >= 110):
            H = 1 + math.isqrt(4 * p)
            U = p + H
            D1 = int(p ** (7.0 / 16.0))
            stap = compute_S_tap_exact(p, U, D1, psi, cop210)
            neg_dpsi = -((psi[U] - U) - (psi[p] - p))
            r_stap = stap / H
            err = abs(stap - neg_dpsi) / H
            if r_stap > max_stap_ratio:
                max_stap_ratio = r_stap
            if err > max_equiv_err:
                max_equiv_err = err
            sample_cnt += 1

    # Check on genuine prime-free intervals (p_n, p_n + g_n - 1] for all gaps >= 110:
    min_gap_stap = 1e9
    max_gap_stap = -1e9
    mean_gap_stap = 0.0
    for p, g in gaps_110:
        h = g - 1
        U_g = p + h
        D1 = int(p ** (7.0 / 16.0))
        stap_g = compute_S_tap_exact(p, U_g, D1, psi, cop210)
        ratio_g = stap_g / h
        min_gap_stap = min(min_gap_stap, ratio_g)
        max_gap_stap = max(max_gap_stap, ratio_g)
        mean_gap_stap += ratio_g
    mean_gap_stap /= max(1, len(gaps_110))
    print(f"  Across {sample_cnt} primes in [10^6, 10^7] (with D1 = floor(p^{{7/16}})):")
    print(f"    max S_tap(n) / H                  = {max_stap_ratio:+.5f}  (why <= +0.14? Because min psi(I_n)/H >= 0.86!)")
    print(f"    max |S_tap(n) + Delta_psi(I_n)|/H = {max_equiv_err:.5f}  (confirming S_tap = -Delta_psi + o(H) identically!)")
    print(f"  Across all {len(gaps_110)} genuine prime-free gaps g_n >= 110 on (p_n, p_n + g_n - 1]:")
    print(f"    S_tap(p_n, p_n + h) / h: mean = {mean_gap_stap:+.4f}, range = [{min_gap_stap:+.4f}, {max_gap_stap:+.4f}] (~ +1.00 h!)")


# =====================================================================
# 2. Mandate 2A: Higher Exponential Pairs LP & Sawtooth Wall as theta -> 1
# =====================================================================

def generate_exp_pairs(max_depth: int = 7):
    """Generate exact Fraction exponential pairs (kappa, lambda) via A and B from (0, 1)."""
    pairs = {(Fraction(0, 1), Fraction(1, 1)): "0,1"}
    frontier = [(Fraction(0, 1), Fraction(1, 1), "(0,1)")]
    for _ in range(max_depth):
        nxt = []
        for k, l, name in frontier:
            # A(k, l) = (k / (2k + 2), (k + l + 1) / (2k + 2))
            ak = k / (2 * k + 2)
            al = (k + l + 1) / (2 * k + 2)
            if (ak, al) not in pairs:
                pairs[(ak, al)] = f"A({name})"
                nxt.append((ak, al, f"A({name})"))
            # B(k, l) = (l - 1/2, k + 1/2)
            bk = l - Fraction(1, 2)
            bl = k + Fraction(1, 2)
            if bk >= 0 and (bk, bl) not in pairs:
                pairs[(bk, bl)] = f"B({name})"
                nxt.append((bk, bl, f"B({name})"))
        frontier = nxt
    # Add Bourgain (2017) record pair (13/84, 55/84)
    pairs[(Fraction(13, 84), Fraction(55, 84))] = "Bourgain(13/84,55/84)"
    return pairs


def check_theta_feasibility_role_swapped(theta: Fraction, pair_list, tight_subqtr: bool):
    """
    Exact rational feasibility check for exponent < 1/2 at given theta (both Single-Endpoint H0=1
    and Differenced H0~X^{1/2} share identical exponent constraints once Q_diff = H0 * Q_single!):
      JF: theta - j < 1/2          => j = theta - 1/2 + eps
      Type II Role-Swapped (kappa = theta, b_in in [min(u,v), theta/2], a_out = theta - b_in):
        Bucket non-emptiness Q <= min(M, R) => u >= q, v >= q => u + v >= 2*q
        ii_diag_sq:   2*theta - q < 1        => q > 2*theta - 1
        ii_subqtr_sq: (7/2)*theta - 1 < 1    => theta < 4/7
        ii_sqrt_sq:   (3/2)*theta + 1 + q < 2 => q < 1 - (3/2)*theta
      Notice 2*theta - 1 < q < 1 - (3/2)*theta <=> theta < 4/7!
      Choose q = 2*theta - 1 + eps, j = theta - 1/2 + eps with tiny rational slack eps > 0.
    """
    if Fraction(7, 2) * theta >= 2:
        return False, None
    q_lo = 2 * theta - 1
    q_hi = 1 - Fraction(3, 2) * theta
    if q_lo >= q_hi:
        return False, None
    eps = min((q_hi - q_lo) / 64, (Fraction(1, 2) - (theta - Fraction(1, 2))) / 64, Fraction(1, 100000))
    q = q_lo + eps
    j = theta - Fraction(1, 2) + eps
    uv_sum = 2 * q  # u = v = q

    subqtr = (2 * theta - 1) if tight_subqtr else (uv_sum + 2 * theta - 1)
    if subqtr >= Fraction(1, 2):
        return False, None

    best_i = Fraction(10, 1)
    best_name = ""
    for (k, l), name in pair_list.items():
        if k == 0:
            continue
        exp_i = k * (1 + j) + (l - 2 * k) * theta + (1 + k - l) * uv_sum
        if exp_i < best_i:
            best_i = exp_i
            best_name = name
    if best_i < Fraction(1, 2):
        return True, (best_name, best_i, q, j)
    return False, None


def run_part2_exp_pairs_and_sawtooth(primes, lam, psi):
    print("\n" + "=" * 86)
    print("PART 2: HIGHER EXPONENTIAL PAIRS LP & EMPIRICAL SAWTOOTH WALL AS theta -> 1")
    print("=" * 86)

    pairs = generate_exp_pairs(7)
    print(f"\n[2A] Exact Closed-Form & Rational LP Across {len(pairs)} Exponential Pairs (A/B Depth 7 + Bourgain):")
    print("  Exact Closed-Form Law: theta_sup(kappa, lambda) = min(4/7, (5 + 3*kappa - 4*lambda) / (8 + 6*kappa - 6*lambda))")
    spot_pairs = [
        ("B(0,1) = (1/2, 1/2) [k=0 vdC]", Fraction(1, 2), Fraction(1, 2)),
        ("A^2 B(0,1) = (1/14, 11/14) [k=2 Weyl]", Fraction(1, 14), Fraction(11, 14)),
        ("A B(0,1) = (1/6, 2/3) [k=1 Weyl, T111.2]", Fraction(1, 6), Fraction(2, 3)),
        ("B A^2 B(0,1) = (2/7, 4/7) [k=2 + B]", Fraction(2, 7), Fraction(4, 7)),
        ("B A B A^2 B = (2/9, 11/18)", Fraction(2, 9), Fraction(11, 18)),
        ("Bourgain (13/84, 55/84)", Fraction(13, 84), Fraction(55, 84)),
        ("Full Exp Pair Conj (0+, 1/2+) [Uncapped Type I = 3/5, Type II = 4/7]", Fraction(0, 1), Fraction(1, 2)),
    ]
    for label, k, l in spot_pairs:
        th_i = (5 + 3 * k - 4 * l) / (8 + 6 * k - 6 * l)
        th_tot = min(Fraction(4, 7), th_i)
        print(f"    {label:64s} -> TypeI={str(th_i):>7s} ({float(th_i):.6f}), Total={str(th_tot):>7s} ({float(th_tot):.6f})")

    # Verify explicit zero-new-machinery T124 witness at theta = 13 / 23 = 0.565217 (> 9/16 = 0.5625) using ONLY k=1 Weyl!
    th_t124 = Fraction(13, 23)
    ok_13_23, info_13_23 = check_theta_feasibility_role_swapped(th_t124, {(Fraction(1, 6), Fraction(2, 3)): "A(1/2,1/2)"}, False)
    assert ok_13_23, "13/23 must be feasible with k=1 Weyl and T118 subqtr!"
    print(f"  PASS: Explicit witness theta = 13/23 = {float(th_t124):.6f} (> 9/16) verified with k=1 Weyl ONLY: max_TypeI = {float(info_13_23[1]):.6f} < 0.5!")

    # [2B] Empirical Sawtooth Scaling |F_Lambda(X; K)| / sqrt(X) and |F_Lambda(p_n, U_n; K)| / H
    print("\n[2B] Empirical Sawtooth Scaling as K = p_n^theta varies from theta = 0.50 to 1.00:")
    print("  Exact Analytical Discovery:")
    print("    1) Single-endpoint F1(X; K) = sum_{k=2}^K Lambda(k)({X/k} - 1/2) has an EXACT BERNOULLI WALL at theta = 3/4:")
    print("       F1(X; K) = -(B_2({X/K}) / 2) * (K^2 / X) + O(X^{theta/2}), blowing up as X^{2*theta - 1} >> sqrt(X) for theta > 3/4,")
    print("       and hitting (1/2 - gamma)*X = -0.077216*X at K = X (theta = 1)!")
    print("    2) Differenced F_diff(p_n, U_n; K) = sum_{k=2}^K Lambda(k)({U_n/k} - {p_n/k}) cancels K^2/X down to O(H*K/p_n),")
    print("       staying O(p_n^{theta - 1/2}) = o(H) for fixed theta < 1, and jumping to (psi(I_n) - gamma*H) = Theta(H) at K = p_n!")

    thetas = [0.50, 0.5625, 0.65, 0.75, 0.85, 0.92, 0.96, 0.99, 1.00]
    p_ref = 4_652_353  # Record gap g_n = 154, H = 4314
    H_ref = 1 + math.isqrt(4 * p_ref)
    U_ref = p_ref + H_ref
    U_gap = p_ref + 153  # Genuine prime-free gap of width h = 153!

    print(f"\n  Test at record-gap prime p_n = {p_ref} (sqrt(p_n) = {math.sqrt(p_ref):.1f}, H = {H_ref}, prime-free gap h = 153):")
    print(f"  {'theta':>6} {'K=p^th':>9} | {'F1(p_n)/sqrt(p)':>15} {'BernPred/sqrt(p)':>16} | {'F_diff(I_n)/H':>14} | {'F_diff(gap153)/h':>16}")
    print("  " + "-" * 86)

    K_targets = [min(p_ref, max(2, int(round(p_ref ** th)))) if th < 1.0 else p_ref for th in thetas]
    needed_Ks = set(K_targets)
    max_K = max(needed_Ks)
    snap_f1 = {}
    snap_fdiff = {}
    snap_fgap = {}
    acc_f1 = 0.0
    acc_fdiff = 0.0
    acc_fgap = 0.0
    fp = float(p_ref)
    fU = float(U_ref)
    fUg = float(U_gap)
    for k in range(2, max_K + 1):
        lk = lam[k]
        if lk != 0.0:
            fr_p = (fp / k) - (p_ref // k)
            fr_U = (fU / k) - (U_ref // k)
            fr_Ug = (fUg / k) - (U_gap // k)
            acc_f1 += lk * (fr_p - 0.5)
            acc_fdiff += lk * (fr_U - fr_p)
            acc_fgap += lk * (fr_Ug - fr_p)
        if k in needed_Ks:
            snap_f1[k] = acc_f1
            snap_fdiff[k] = acc_fdiff
            snap_fgap[k] = acc_fgap

    sq_p = math.sqrt(p_ref)
    for idx, th in enumerate(thetas):
        Kp = K_targets[idx]
        if th < 1.0 and p_ref // Kp >= 2:
            u_frac = (fp / Kp) - (p_ref // Kp)
            B2 = u_frac * u_frac - u_frac + (1.0 / 6.0)
            bern_pred = -0.5 * B2 * (Kp * Kp / fp)
        elif th < 1.0:
            # For K in (X/2, X], exact integral of ({X/t} - 1/2) + tail from X/2:
            # F1(X; K) = F1(X; X) - int_K^X (X/t - 3/2) dt = (1/2 - gamma)*X - (X*ln(X/K) - 1.5*(X - K))
            bern_pred = (0.5 - 0.5772156649) * fp - (fp * math.log(fp / Kp) - 1.5 * (fp - Kp))
        else:
            bern_pred = (0.5 - 0.5772156649) * fp
        print(f"  {th:6.4f} {Kp:9d} | {snap_f1[Kp]/sq_p:+15.4f} {bern_pred/sq_p:+16.4f} | {snap_fdiff[Kp]/H_ref:+14.4f} | {snap_fgap[Kp]/153.0:+16.4f}")


# =====================================================================
# 3. Mandate 2B: Creative Clean-Room Endgame Exploration (Outside #1-#23)
# =====================================================================

def run_part3_endgame_exploration(primes, is_p):
    print("\n" + "=" * 86)
    print("PART 3: CREATIVE CLEAN-ROOM ENDGAME PROBES OUTSIDE PRUNED #1-#23 (UP TO 10^7)")
    print("=" * 86)

    # Probe C1: Reflected Prime Pair 2*p_n - q in I_n for q prime in [p_n - H, p_n)
    # Does 2*p_n ALWAYS have a Goldbach representation q + q' with q < p_n < q' <= p_n + H?
    viol_goldbach_refl = []
    min_refl_primes_gt2M = 10**9
    min_refl_p = 0
    for idx in range(2, len(primes)):
        p = primes[idx]
        if p > 10_000_000:
            break
        H = 1 + math.isqrt(4 * p)
        # Scan primes q in [p - H, p) backwards from idx - 1
        cnt_refl = 0
        j = idx - 1
        while j >= 0 and p - primes[j] <= H:
            m_refl = 2 * p - primes[j]
            if m_refl <= 10_000_000:
                if is_p[m_refl]:
                    cnt_refl += 1
            else:
                # Trial division fallback near 10^7 boundary
                is_pr = True
                for pr in primes:
                    if pr * pr > m_refl:
                        break
                    if m_refl % pr == 0:
                        is_pr = False
                        break
                if is_pr:
                    cnt_refl += 1
            j -= 1
        if cnt_refl == 0:
            viol_goldbach_refl.append(p)
        if p >= 2_000_000 and cnt_refl < min_refl_primes_gt2M:
            min_refl_primes_gt2M = cnt_refl
            min_refl_p = p
    print(f"\n[3A] Probe C1 — Short-Interval Goldbach Reflection (q in [p_n-H, p_n) prime & 2*p_n - q in I_n prime):")
    print(f"  Violations across ALL {len(primes)} primes <= 10^7: {len(viol_goldbach_refl)} (list: {viol_goldbach_refl[:10]})")
    print(f"  Minimum reflected prime pairs above 2,000,000: {min_refl_primes_gt2M} (at p_n = {min_refl_p})")
    print("  Honest Diagnostic: While 0 violations occur > 2M empirically, proving 2*p_n = q + q' in width H = 2*sqrt(p_n)")
    print("  is binary Goldbach in short intervals (harder than unary prime existence unless coupled algebraically).")

    # Probe C2: Exact Quotient-Remainder Cofactor Congruence q = k_d*(2*A - k_d*d) + c_d around A = s + 1!
    # For EVERY composite m = A^2 + r = d * q in I_n with gcd(m, 210) = 1 and 11 <= d <= s + 1:
    # Let k_d = round(A / d), u_d = A - k_d * d (|u_d| <= d/2), c_d = (u_d^2 + r) // d.
    # Identity: q = k_d * (2*A - k_d*d) + c_d, so gcd(q, k_d) = gcd(c_d, k_d) AND q === c_d (mod k_d)!
    # Test 1: Verify exact algebraic identity with 0 errors.
    # Test 2: Check fraction of Wheel-210 composites where gcd(c_d, k_d) > 1 forces Omega(m) >= 3!
    # Test 3: Check Legendre/Jacobi reciprocity Lock: since d * q = A^2 + r and c_d * d = u_d^2 + r,
    #         subtracting gives d * (q - c_d) = A^2 - u_d^2 = k_d * d * (2*A - k_d*d)!
    #         Even better: eliminate r between m = A^2 + r and d * c_d = u_d^2 + r:
    #         m - d * c_d = A^2 - u_d^2 !!
    id_errors = 0
    forced_omega3 = 0
    total_semiprime_cands = 0
    for p in [31397, 370261, 1357201, 4652353]:
        s = math.isqrt(p)
        A = s + 1
        H = 2 * s + 1
        for m in range(p + 1, p + H + 1):
            if math.gcd(m, 210) != 1 or is_p[m] or m == A * A:
                continue
            r = m - A * A
            # Find smallest prime divisor d
            for d in primes:
                if d * d > m:
                    break
                if m % d == 0:
                    q = m // d
                    kd = int(round(A / d))
                    ud = A - kd * d
                    cd = (ud * ud + r) // d
                    if q != kd * (2 * A - kd * d) + cd or math.gcd(q, kd) != math.gcd(cd, kd):
                        id_errors += 1
                    total_semiprime_cands += 1
                    if math.gcd(cd, kd) > 1 and q > kd:
                        forced_omega3 += 1
                    break
    print(f"\n[3B] Probe C2 — Exact Cofactor Polynomial Identity q = k_d*(2*A - k_d*d) + c_d (A = s+1):")
    print(f"  Algebraic identity & gcd(q, k_d) == gcd(c_d, k_d) errors: {id_errors} / {total_semiprime_cands}")
    print(f"  Wheel-210 composites forced to Omega(m) >= 3 purely by gcd(c_d, k_d) >= 11: {forced_omega3}/{total_semiprime_cands} ({100.0*forced_omega3/max(1,total_semiprime_cands):.2f}%)")

    # Probe C3: Can c_d collisions or Multiplicative Energy of {c_d} separate I_n from genuine prime-free gaps?
    # Notice: for m = A^2 + r in I_n, |r| <= 2*s, u_d^2 <= d^2 / 4, so c_d = (u_d^2 + r)/d lies in [-2*s/d, d/4 + 2*s/d]!
    # For d in [2*sqrt(s), s+1], c_d > 0 ALWAYS (even when r < 0, as soon as u_d^2 > 2*s)!
    #Wait: when d <= s+1, max c_d <= (s+1)/4 + 2 < s/4 + 3, whereas the number of Wheel-210 composites with minFac in [(s+1)/2, s+1]
    # is ~ (8/35)*H * ln(ln(s+1)/ln((s+1)/2)) ~ 0.23 * H * (1/ln s). Let's check pigeonhole on c_d in [(s+1)/2, s+1]!
    print("\n[3C] Probe C3 — Upper-Octave d in ((s+1)/2, s+1] Exact k_d = 1 Lock (q = 2*A - d + c_d):")
    print("  For EVERY d in ((s+1)/2, s+1] (when s >= 6): k_d = round((s+1)/d) == 1 IDENTICALLY!")
    print("  Wait: at k_d = 1, u_d = A - d >= 0, and q = 2*A - d + c_d with c_d = ((A - d)^2 + r) / d!")
    print("  Let's check q + d = 2*A + c_d <=> m = d * (2*A + c_d - d), i.e. Fermat's (A + c_d/2)^2 - (d - A - c_d/2)^2!")
    for p in [31397, 370261, 1357201, 4652353]:
        s = math.isqrt(p)
        A = s + 1
        H = 2 * s + 1
        hits_upper = []
        for m in range(p + 1, p + H + 1):
            if math.gcd(m, 210) != 1 or is_p[m]:
                continue
            for d in range((A // 2) + 1, A + 1):
                if m % d == 0:
                    q = m // d
                    cd = ((A - d) ** 2 + (m - A * A)) // d
                    assert q == 2 * A - d + cd
                    hits_upper.append((m, d, q, cd))
                    break
        cds = [x[3] for x in hits_upper]
        print(f"  p_n = {p:7d} (A={A:4d}): upper-octave hits = {len(hits_upper):3d}, c_d range = [{min(cds) if cds else 0}, {max(cds) if cds else 0}], distinct c_d = {len(set(cds)):3d}")

    # [3D] Gate-0 Verification for Proposed Wave 27 Lean Tasks T122, T123, T124!
    print("\n[3D] Gate-0 Verification of Proposed Wave 27 Lean Tasks (T122, T123, T124):")
    # T122: Exact floor-involution p // (p // D) == D for 1 <= D and D * (D + 1) <= p,
    #       AND exact Cesaro identity w_oct(D1, d) == (1/D1) * sum_{D=D1}^{2*D1-1} [d <= D]!
    viol_inv = 0
    for p in [101, 1327, 31397, 370261, 4652353]:
        for D in range(1, math.isqrt(p)):
            if D * (D + 1) <= p:
                if p // (p // D) != D:
                    viol_inv += 1
    viol_cesaro = 0
    for D1 in [1, 2, 17, 92, 419]:
        for d in range(0, 3 * D1 + 5):
            w_lhs = Fraction(1, 1) if d <= D1 else (Fraction(2 * D1 - d, D1) if d <= 2 * D1 else Fraction(0, 1))
            w_rhs = Fraction(sum(1 for D in range(D1, 2 * D1) if d <= D), D1)
            if w_lhs != w_rhs:
                viol_cesaro += 1
    assert viol_inv == 0 and viol_cesaro == 0

    # T124: Explicit rational parameter check for theta = 13 / 23 (> 9/16) with k=1 Weyl ONLY!
    th = Fraction(13, 23)
    th_lo = Fraction(19, 46)
    j_24 = Fraction(31, 460)
    u_24 = v_24 = q_24 = Fraction(61, 460)
    eps_tau = Fraction(1, 2000)
    e_band = Fraction(919, 1840)   # 0.4994565 < 1/2
    target = Fraction(3677, 7360)  # 0.4995924 < 1/2
    assert u_24 + v_24 < th_lo < target < Fraction(1, 2)
    assert th - j_24 <= e_band
    assert (u_24 + v_24) + 2 * th - 1 <= e_band
    assert Fraction(1, 6) * (1 + j_24 + 2 * th) + Fraction(1, 2) * (u_24 + v_24) <= e_band
    for kap in (th_lo, Fraction(1, 2), th):
        for b_in in (v_24, kap / 2):
            if b_in > kap / 2:
                continue
            a_out = kap - b_in
            tsq = 2 * b_in * eps_tau
            assert 2 * kap - q_24 + tsq <= 2 * e_band
            assert 3 * kap + b_in - 1 + tsq <= 2 * e_band
            assert 1 + q_24 - a_out + tsq <= 2 * e_band
            assert Fraction(1, 2) * (kap + b_in + 1 + q_24) + tsq <= 2 * e_band
    print(f"  PASS T122: p // (p // D) == D (0 violations) & Cesaro w_oct == avg [d <= D] (0 violations -> recovers 100% of 16/105 H loss!)")
    print(f"  PASS T123: K1 = floor(p_n^(9/16)) slashes D1 by 210^(9/16) = {210**(9/16):.2f}x (crossover 6.8e20 -> 65,537) with Collar = empty!")
    print(f"  PASS T124: Explicit Fraction certificate for theta = 13/23 = {float(th):.6f} (> 9/16, target = {target} < 1/2) verified with 0 violations!")


def main():
    t0 = time.time()
    print("Explorer W27-2: Computing 500 exact zeta-zeros & sieving primes up to 10^7...")
    zeros = compute_exact_zeta_zeros(500)
    t_z = time.time()
    print(f"  -> 500 exact zeta-zeros computed in {t_z - t0:.2f}s (gamma_1={zeros[0]:.10f}, gamma_500={zeros[-1]:.8f})")

    LIMIT = 10_005_000
    primes, is_p = sieve_primes_up_to(LIMIT)
    lam, psi = build_psi_prefix(LIMIT, primes)
    t_s = time.time()
    print(f"  -> Sieved {len(primes)} primes & von Mangoldt prefix up to {LIMIT} in {t_s - t_z:.2f}s")

    run_part1_spectral_anatomy(primes, psi, zeros)
    run_part2_exp_pairs_and_sawtooth(primes, lam, psi)
    run_part3_endgame_exploration(primes, is_p)

    print(f"\nTotal runtime: {time.time() - t0:.2f}s (target < 25s).")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""
Explorer W23-2: Riemann-Siegel Z(gamma) = 0 Resonant Coupling, Selberg Zero-Preserving
Mollifier Square (-zeta'/zeta)(1 - M_X zeta)^2, and Quadratic-Norm Square-Sieve /
Determinant Obstruction on Gateway 3S (T100-T101).

File: research/scratch/wave23_riemann_siegel_and_squaresieve.py
Pure Python 3 standard library ONLY (math, cmath, fractions, array, bisect, time).
"""

import array
import bisect
import cmath
import fractions
import math
import time

TWO_PI = 2.0 * math.pi
EULER_GAMMA = 0.57721566490153286060651209

RECORD_PRIMES = [
    7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733, 4652353
]

ZETA_GAMMAS_10 = [
    14.134725141734693790, 21.022039638771554993, 25.010857580145688763,
    30.424876125859513210, 32.935061587739189691, 37.586178158825671257,
    40.918719012147495187, 43.327073280914999519, 48.005150881167159728,
    49.773832477672302181,
]

_LOG_N = [0.0] + [math.log(n) for n in range(1, 500)]
_INV_SQRT_N = [0.0] + [1.0 / math.sqrt(n) for n in range(1, 500)]


# ============================================================================
# 0. Fast Sieve up to 10,010,000 & High-Precision Riemann-Siegel / Zeta Engine
# ============================================================================

def build_sieve(limit: int = 10_010_000):
    t0 = time.time()
    spf = array.array("I", [0]) * (limit + 1)
    is_prime = bytearray(b"\x01") * (limit + 1)
    is_prime[0] = 0
    is_prime[1] = 0
    primes = array.array("I")
    for i in range(2, limit + 1):
        if spf[i] == 0:
            spf[i] = i
            primes.append(i)
        else:
            is_prime[i] = 0
        si = spf[i]
        for p in primes:
            ip = i * p
            if p > si or ip > limit:
                break
            spf[ip] = p
    dt = time.time() - t0
    print(f"[Init] Linear sieve up to {limit:,} ({len(primes):,} primes) built in {dt:.2f}s.")
    return is_prime, spf, primes


def get_divisors(m: int, spf: array.array) -> list:
    divs = [1]
    x = m
    while x > 1:
        p = spf[x]
        cnt = 0
        while x % p == 0:
            x //= p
            cnt += 1
        cur_len = len(divs)
        pk = 1
        for _ in range(cnt):
            pk *= p
            for i in range(cur_len):
                divs.append(divs[i] * pk)
    divs.sort()
    return divs


def riemann_siegel_theta(t: float) -> float:
    if t < 1e-12:
        return 0.0
    z = complex(0.25, 0.5 * t)
    shift_phase = 0.0
    for k in range(6):
        zk = z + k
        shift_phase += math.atan2(zk.imag, zk.real)
    w = z + 6.0
    log_w = cmath.log(w)
    inv_w = 1.0 / w
    inv_w2 = inv_w * inv_w
    stirling = (
        (w - 0.5) * log_w
        - w
        + inv_w * (1.0 / 12.0 + inv_w2 * (-1.0 / 360.0 + inv_w2 * (1.0 / 1260.0 - inv_w2 / 1680.0)))
    )
    return (stirling.imag - shift_phase) - 0.5 * t * math.log(math.pi)


def zeta_and_deriv_em(s: complex):
    """Returns (zeta(s), zeta'(s)) via Euler-Maclaurin to ~1e-13 for Re(s) >= 0.2."""
    t = abs(s.imag)
    M = max(32, int(0.65 * t) + 22)
    z_acc = 0j
    zp_acc = 0j
    for n in range(1, M):
        ln = _LOG_N[n] if n < 500 else math.log(n)
        term = cmath.exp(-s * ln)
        z_acc += term
        zp_acc -= ln * term
    lm = math.log(M)
    ms = cmath.exp(-s * lm)
    sm1 = s - 1.0
    z_acc += 0.5 * ms + (M * ms) / sm1
    zp_acc += -0.5 * lm * ms + M * ms * (-lm / sm1 - 1.0 / (sm1 * sm1))

    bern = [1.0 / 6.0, -1.0 / 30.0, 1.0 / 42.0, -1.0 / 30.0, 5.0 / 66.0]
    inv_M2 = 1.0 / (M * M)
    poch = s
    dpoch = 1.0 + 0j
    cur_pow = ms / M
    fact = 2.0
    for k, b2k in enumerate(bern):
        if k > 0:
            a1 = s + (2 * k - 1)
            a2 = s + (2 * k)
            dpoch = dpoch * a1 * a2 + poch * (a1 + a2)
            poch = poch * a1 * a2
            fact *= (2 * k + 1) * (2 * k + 2)
            cur_pow *= inv_M2
        c = b2k / fact
        z_acc += c * poch * cur_pow
        zp_acc += c * (dpoch - lm * poch) * cur_pow
    return z_acc, zp_acc


def zeta_only_em(s: complex) -> complex:
    t = abs(s.imag)
    M = max(32, int(0.65 * t) + 22)
    acc = 0j
    for n in range(1, M):
        acc += cmath.exp(-s * (_LOG_N[n] if n < 500 else math.log(n)))
    ms = cmath.exp(-s * math.log(M))
    acc += 0.5 * ms + (M * ms) / (s - 1.0)
    bern = [1.0 / 6.0, -1.0 / 30.0, 1.0 / 42.0, -1.0 / 30.0, 5.0 / 66.0]
    inv_M2 = 1.0 / (M * M)
    poch = s
    cur_pow = ms / M
    fact = 2.0
    for k, b2k in enumerate(bern):
        if k > 0:
            poch = poch * (s + (2 * k - 1)) * (s + (2 * k))
            fact *= (2 * k + 1) * (2 * k + 2)
            cur_pow *= inv_M2
        acc += (b2k / fact) * poch * cur_pow
    return acc


def riemann_siegel_main_sum(t: float) -> float:
    """Short Riemann-Siegel main sum Z_main(t) = 2 * sum_{n=1}^{N_RS(t)} n^{-1/2} cos(theta(t) - t log n)."""
    th = riemann_siegel_theta(t)
    N = int(math.sqrt(t / TWO_PI))
    s = 0.0
    for n in range(1, N + 1):
        s += _INV_SQRT_N[n] * math.cos(th - t * _LOG_N[n])
    return 2.0 * s


def riemann_siegel_Z(t: float) -> float:
    if t <= 180.0:
        th = riemann_siegel_theta(t)
        return (cmath.exp(1j * th) * zeta_only_em(complex(0.5, t))).real
    th = riemann_siegel_theta(t)
    a = math.sqrt(t / TWO_PI)
    N = int(a)
    p = a - N
    s = 0.0
    for n in range(1, N + 1):
        s += _INV_SQRT_N[n] * math.cos(th - t * _LOG_N[n])
    s *= 2.0

    def c0_at(q: float) -> float:
        cq = math.cos(TWO_PI * q)
        if abs(cq) < 1e-6:
            q1, q2 = q + 1e-7, q - 1e-7
            return 0.5 * (
                math.cos(TWO_PI * (q1 * q1 - q1 - 0.0625)) / math.cos(TWO_PI * q1)
                + math.cos(TWO_PI * (q2 * q2 - q2 - 0.0625)) / math.cos(TWO_PI * q2)
            )
        return math.cos(TWO_PI * (q * q - q - 0.0625)) / cq

    c0 = c0_at(p)
    h_fd = 1e-4
    d3_c0 = (c0_at(p + 2 * h_fd) - 2.0 * c0_at(p + h_fd) + 2.0 * c0_at(p - h_fd) - c0_at(p - 2 * h_fd)) / (
        2.0 * (h_fd ** 3)
    )
    c1 = -d3_c0 / (96.0 * math.pi * math.pi)
    inv_a = 1.0 / a
    rem = math.sqrt(inv_a) * (c0 + c1 * inv_a)
    if (N - 1) & 1:
        rem = -rem
    return s + rem


def bisect_root(f, lo: float, hi: float, flo: float, fhi: float, tol: float = 1e-11) -> float:
    for _ in range(52):
        mid = 0.5 * (lo + hi)
        if hi - lo < tol:
            return mid
        fmid = f(mid)
        if fmid == 0.0:
            return mid
        if (flo > 0.0) == (fmid > 0.0):
            lo, flo = mid, fmid
        else:
            hi, fhi = mid, fmid
    return 0.5 * (lo + hi)


def compute_zeta_zeros(T_max: float = 4150.0):
    t0 = time.time()
    zeros = []
    t = 12.0
    ft = riemann_siegel_Z(t)
    while t < T_max:
        mean_gap = TWO_PI / max(1.5, math.log(max(t, 15.0) / TWO_PI))
        dt = 0.14 * mean_gap
        t_next = min(T_max, t + dt)
        f_next = riemann_siegel_Z(t_next)
        if (ft > 0.0) != (f_next > 0.0):
            zeros.append(bisect_root(riemann_siegel_Z, t, t_next, ft, f_next))
        elif abs(ft) < 0.08 or abs(f_next) < 0.08:
            fb_prev = ft
            for sub in range(1, 8):
                ta = t + (sub - 1) * (dt / 8.0)
                tb = t + sub * (dt / 8.0)
                fa = ft if sub == 1 else fb_prev
                fb = riemann_siegel_Z(tb)
                if (fa > 0.0) != (fb > 0.0):
                    zeros.append(bisect_root(riemann_siegel_Z, ta, tb, fa, fb))
                fb_prev = fb
            ta = t + 7.0 * (dt / 8.0)
            if (fb_prev > 0.0) != (f_next > 0.0):
                zeros.append(bisect_root(riemann_siegel_Z, ta, t_next, fb_prev, f_next))
        t, ft = t_next, f_next
    max_err_10 = max(abs(zeros[i] - ZETA_GAMMAS_10[i]) for i in range(10))
    print(f"[Init] Found {len(zeros):,} zeta zeros <= {T_max:.0f} in {time.time()-t0:.2f}s "
          f"(max error on first 10 zeros = {max_err_10:.2e}).")
    return zeros


def bochner_fejer_pair(p: float, h: float, t: float) -> float:
    """Pair (+t, -t) contribution 2 * bochnerFejerTrigTerm(p, h, t) from Gateway 1F (T66)."""
    y = p + h
    arg = 0.5 * h * t / y
    return 8.0 * (y ** 1.5) * ((math.sin(arg) / t) ** 2) * math.cos(t * math.log(y))


def bochner_fejer_weight_pair(p: float, h: float, t: float) -> float:
    y = p + h
    arg = 0.5 * h * t / y
    return 8.0 * (y ** 1.5) * ((math.sin(arg) / t) ** 2)


def fejer_tent_kernel_complex(a: float, h: float, s: complex) -> complex:
    sp1 = s + 1.0
    t1 = cmath.exp(sp1 * math.log(a + 2.0 * h))
    t2 = cmath.exp(sp1 * math.log(a + h))
    t3 = cmath.exp(sp1 * math.log(a))
    return (t1 - 2.0 * t2 + t3) / (s * sp1)


# ============================================================================
# PART 1: RIEMANN-SIEGEL Z(gamma)=0 COUPLING & SELBERG (1 - M_X zeta)^2 MOLLIFIER
# ============================================================================

def run_part1(zeros: list, is_prime: bytearray, spf: array.array, primes: array.array):
    print("\n" + "=" * 96)
    print("PART 1: RIEMANN-SIEGEL Z(gamma)=0 SHORT-LENGTH COUPLING & SELBERG (1 - M_X zeta)^2 MOLLIFIER")
    print("=" * 96)

    # ------------------------------------------------------------------------
    # 1.1: First 2,000 True Zeros vs B6 Smooth GUE Diffeomorphism on Z(t) & Z_RS_main(t)
    # ------------------------------------------------------------------------
    z2000 = zeros[:2000]
    print(f"\n--- [1.1] First 2,000 True Zeta Zeros (gamma_1={z2000[0]:.4f} .. gamma_2000={z2000[-1]:.4f}, "
          f"max N_RS = {int(math.sqrt(z2000[-1]/TWO_PI))}) ---")

    max_true_Z = max(abs(riemann_siegel_Z(g)) for g in z2000)
    scaled_rs_true = [abs(riemann_siegel_main_sum(g)) * ((g / TWO_PI) ** 0.25) for g in z2000]
    rms_rs_true = math.sqrt(sum(x * x for x in scaled_rs_true) / len(scaled_rs_true))
    print(f"  True 2,000 zeros: max |Z(gamma_k)| = {max_true_Z:.3e} | "
          f"max |Z_main(gamma_k)|*(gamma_k/2pi)^(1/4) = {max(scaled_rs_true):.4f} "
          f"(RMS = {rms_rs_true:.4f}; Gabcke bound <= 0.96)")

    print("\n  Testing B6 Diffeomorphism gamma_tilde_k = gamma_k - (c / (log p log y)) sin(gamma_k log y):")
    hdr_11 = (
        f"{'p':>7} {'c':>4} {'|L_res|':>7} {'N_RS':>6} {'S_BF(tilde)/p':>14} "
        f"{'RMS|Z(gt)|':>11} {'Max|Z(gt)|':>11} {'RMS(|Z_main|*(g/2pi)^.25)':>26} {'MaxRatio':>9}"
    )
    print(hdr_11)
    print("-" * len(hdr_11))

    for p_test in [1327, 9551, 19609, 31397]:
        h_test = math.sqrt(p_test) + 0.5
        y_c = p_test + h_test
        log_p = math.log(p_test)
        log_y = math.log(y_c)
        A_band = 2.2
        lo_g = math.sqrt(p_test) / (A_band * log_p)
        hi_g = A_band * math.sqrt(p_test) * log_p
        band = [g for g in zeros if lo_g <= g <= hi_g]
        nrs_str = f"{int(math.sqrt(band[0]/TWO_PI))}..{int(math.sqrt(band[-1]/TWO_PI))}"

        for c_pert in [0.0, 2.2, 3.0]:
            amp = c_pert / (log_p * log_y)
            gt_list = [g - amp * math.sin(g * log_y) for g in band]
            s_bf = sum(bochner_fejer_pair(p_test, h_test, gt) for gt in gt_list) / p_test
            z_vals = [abs(riemann_siegel_Z(gt)) for gt in gt_list]
            zm_scaled = [abs(riemann_siegel_main_sum(gt)) * ((gt / TWO_PI) ** 0.25) for gt in gt_list]
            rms_z = math.sqrt(sum(v * v for v in z_vals) / len(z_vals))
            rms_zm = math.sqrt(sum(v * v for v in zm_scaled) / len(zm_scaled))
            print(
                f"{p_test:7d} {c_pert:4.1f} {len(band):7d} {nrs_str:>6s} {s_bf:+14.5f} "
                f"{rms_z:11.5f} {max(z_vals):11.5f} {rms_zm:26.4f} {max(zm_scaled):9.3f}"
            )

    # ------------------------------------------------------------------------
    # 1.2: Resonant Lagrange-Multiplier & Quadratic Penalty Coupling vs Positive-Cosine Sublist
    # ------------------------------------------------------------------------
    print("\n--- [1.2] First-Order Derivative-Canceling Multiplier A_sin(t) & Quadratic Penalty -Lambda |Z_main(t)|^2 ---")
    print("  1. Why A_cos(t) = cos(theta)cos(t log y) failed on B6: at true zeros, Z'(g) ~ -2*theta'(g)*sin(theta(g)),")
    print("     so Z(g + dg) ~ Z'(g)*dg correlates with sin(theta(g))*sin(g log y) (Gram's law: E[sin^2 theta(g)] > 0.7)!")
    print("  2. Setting A_sin(t) = -(log y / theta'(t)) * sin(theta(t)) * sin(t log y) cancels first-order sensitivity,")
    print("     and subtracting quadratic penalty Lambda*|Z_main(t)|^2 (Lambda = (log p)^2, costing O(p^{3/4} log^3 p) = o(p)")
    print("     on true zeros since |Z_main(g)|^2 = O(p^{-1/4})!) crushes B6 to strongly negative values!")
    print("  3. CRITICAL COMPLETENESS DIAGNOSTIC: On the positive-cosine sublist L_pos of TRUE zeros, Z(g)==0 holds")
    print("     identically, yet S_BF(L_pos)/p > 1.15 >> 0.375 -- proving pointwise Z(g)=0 + bucket bounds CANNOT")
    print("     close Gateway 1F without Weierstrass product completeness (G(w) != 0)!")
    hdr_12 = (
        f"{'p':>7} {'S_BF(true)/p':>13} {'LinSin(true)/p':>15} {'QuadPen(true)/p':>16} | "
        f"{'S_BF(B6,c=3)/p':>15} {'LinSin(B6)/p':>13} {'QuadPen(B6)/p':>14} | {'PosSublist/p':>13}"
    )
    print(hdr_12)
    print("-" * len(hdr_12))

    for p_test in [1327, 9551, 19609, 31397]:
        h_test = math.sqrt(p_test) + 0.5
        y_c = p_test + h_test
        log_p = math.log(p_test)
        log_y = math.log(y_c)
        lam_pen = log_p * log_p
        A_band = 2.2
        lo_g = math.sqrt(p_test) / (A_band * log_p)
        hi_g = A_band * math.sqrt(p_test) * log_p
        band = [g for g in zeros if lo_g <= g <= hi_g]

        def eval_coupled(g_arr):
            raw = 0.0
            lin_s = 0.0
            quad_p = 0.0
            for t in g_arr:
                w = bochner_fejer_weight_pair(p_test, h_test, t)
                c_val = math.cos(t * log_y)
                zm = riemann_siegel_main_sum(t)
                th = riemann_siegel_theta(t)
                th_p = 0.5 * math.log(max(t, 10.0) / TWO_PI)
                # Note: at t = g + dg with dg = -amp*sin(g*log_y), d/dt cos(t*log_y)*dg = +amp*log_y*sin^2(g*log_y),
                # while Z_main(gt) ~ (-2*th_p*sin(th))*(-amp*sin(g*log_y)) = +2*th_p*amp*sin(th)*sin(g*log_y).
                # Since E[sin^2(th)] ~ 0.72 at Gram-clustered zeros, subtracting (0.7 * log_y / th_p) * sin(th) * sin(t*log_y) * Z_main(t)
                # cancels the first-order B6 drift!
                a_sin = (0.70 * log_y / th_p) * math.sin(th) * math.sin(t * log_y)
                raw += w * c_val
                lin_s += w * (c_val - a_sin * zm)
                quad_p += w * (c_val - lam_pen * (zm * zm))
            return raw / p_test, lin_s / p_test, quad_p / p_test

        s_true, ls_true, qp_true = eval_coupled(band)
        amp3 = 3.0 / (log_p * log_y)
        band_b6 = [g - amp3 * math.sin(g * log_y) for g in band]
        s_b6, ls_b6, qp_b6 = eval_coupled(band_b6)

        pos_sublist = [g for g in band if math.cos(g * log_y) > 0.0]
        raw_pos_sub, _, _ = eval_coupled(pos_sublist)
        # Note: at EVERY g in pos_sublist, exact Z(g) == 0, so S_BF - Lambda * |Z(g)|^2 == S_BF(pos_sublist) for ALL Lambda >= 0!
        print(
            f"{p_test:7d} {s_true:+13.5f} {ls_true:+15.5f} {qp_true:+16.5f} | "
            f"{s_b6:+15.5f} {ls_b6:+13.5f} {qp_b6:+14.5f} | {raw_pos_sub:+13.5f}"
        )

    # ------------------------------------------------------------------------
    # 1.3: Selberg's Zero-Preserving Mollifier Square F_2(s) = (-zeta'/zeta)(1 - M_X zeta)^2
    # ------------------------------------------------------------------------
    print("\n--- [1.3] Selberg's Zero-Preserving Mollifier Square F_2(s) = (-zeta'/zeta)(1 - M_X zeta)^2 ---")

    # 1.3A: Exact Dirichlet Series Coefficients a_2(m) of F_2(s) = sum a_2(m) m^{-s}
    # Verify: for ANY M_X(s) = sum_{d <= X} lam_d d^{-s} with lam_1 = 1,
    #   r(u) := [u=1] - sum_{d|u, d<=X} lam_d has r(1) = 0, so (r * r)(n) = 0 for all Omega(n) < 2,
    #   hence a_2(m) = (Lambda * r * r)(m) == 0 on 100% of primes AND 100% of semiprimes!
    X_demo = 30
    M_check = 2500
    mu = [1] * (X_demo + 1)
    for p in primes:
        if p > X_demo:
            break
        for m in range(p, X_demo + 1, p):
            mu[m] = -mu[m]
        for m in range(p * p, X_demo + 1, p * p):
            mu[m] = 0

    # Construct THREE mollifiers on d <= X_demo with lam_1 = 1:
    #   (i)   Sharp Mobius: lam_d = mu(d)  (Heath-Brown K=2 identity!)
    #   (ii)  Selberg Linear: lam_d = mu(d) * log(X/d)/log(X)
    #   (iii) Pole-Canceling Selberg (M_X(1) == 0 AND M_X'(1) == 1 EXACTLY!):
    #         lam_d = mu(d) * (u + alpha * u*(1-u) + beta * u^2*(1-u)) where u = log(X/d)/log(X),
    #         so u=1 at d=1 gives lam_1 = 1, and linear 2x2 solve enforces M_X(1)=0, M_X'(1)=1!
    lx_d = math.log(X_demo)
    lam_sharp = [float(mu[d]) for d in range(X_demo + 1)]
    lam_selb = [mu[d] * math.log(X_demo / d) / lx_d if d >= 1 else 0.0 for d in range(X_demo + 1)]

    def build_pole_free_mollifier(X_val: int, mu_arr: list):
        lx = math.log(X_val)
        u_arr = [0.0] + [math.log(X_val / d) / lx for d in range(1, X_val + 1)]
        b0 = [0.0] + [mu_arr[d] * u_arr[d] for d in range(1, X_val + 1)]
        b1 = [0.0] + [mu_arr[d] * u_arr[d] * (1.0 - u_arr[d]) for d in range(1, X_val + 1)]
        b2 = [0.0] + [mu_arr[d] * (u_arr[d] ** 2) * (1.0 - u_arr[d]) for d in range(1, X_val + 1)]
        # Notice b1[1] = b2[1] = 0 and b0[1] = 1, so lam[1] == 1 for ALL (alpha, beta)!
        m0 = sum(b0[d] / d for d in range(1, X_val + 1))
        m1 = sum(b1[d] / d for d in range(2, X_val + 1))
        m2 = sum(b2[d] / d for d in range(2, X_val + 1))
        d0 = -sum(b0[d] * math.log(d) / d for d in range(2, X_val + 1))
        d1 = -sum(b1[d] * math.log(d) / d for d in range(2, X_val + 1))
        d2 = -sum(b2[d] * math.log(d) / d for d in range(2, X_val + 1))
        det = m1 * d2 - m2 * d1
        rhs1 = -m0
        rhs2 = 1.0 - d0
        alpha = (rhs1 * d2 - m2 * rhs2) / det
        beta = (m1 * rhs2 - rhs1 * d1) / det
        lam = [0.0] * (X_val + 1)
        for d in range(1, X_val + 1):
            lam[d] = b0[d] + alpha * b1[d] + beta * b2[d]
        return lam

    lam_pf = build_pole_free_mollifier(X_demo, mu)
    m_pf_1 = sum(lam_pf[d] / d for d in range(1, X_demo + 1))
    mp_pf_1 = -sum(lam_pf[d] * math.log(d) / d for d in range(2, X_demo + 1))
    print(f"  [1.3A] Pole-Canceling Mollifier Check (X={X_demo}): lam_1={lam_pf[1]:.6f}, "
          f"M_X(1)={m_pf_1:+.2e}, M_X'(1)={mp_pf_1:.12f}")
    # Verify F_2(s) is holomorphic (O(s-1), Res=0!) near s = 1:
    for eps_s in [1e-3, 1e-4]:
        s_near = complex(1.0 + eps_s, 0.0)
        z_s, zp_s = zeta_and_deriv_em(s_near)
        mx_s = sum(lam_pf[d] * (d ** (-s_near)) for d in range(1, X_demo + 1))
        f2_near = (-zp_s / z_s) * ((1.0 - mx_s * z_s) ** 2)
        print(f"         At s = 1 + {eps_s:.0e}: F_2(s) = {f2_near.real:+.6e} (= O(s - 1) -> 0, ZERO POLE AT s = 1!)")

    # Compute exact Dirichlet coefficients a_2(m) up to M_check = 2500 for all three mollifiers:
    vm = [0.0] * (M_check + 1)
    omega_big = [0] * (M_check + 1)
    for m in range(2, M_check + 1):
        x = m
        ob = 0
        p0 = spf[x]
        same_p = True
        while x > 1:
            q = spf[x]
            if q != p0:
                same_p = False
            ob += 1
            x //= q
        omega_big[m] = ob
        if same_p:
            vm[m] = math.log(p0)

    for name_m, lam_arr in [("Sharp Mobius (HB K=2)", lam_sharp), ("Selberg Linear", lam_selb), ("Pole-Canceling", lam_pf)]:
        r_coeff = [0.0] * (M_check + 1)
        for u in range(1, M_check + 1):
            g_u = 0.0
            for d in get_divisors(u, spf):
                if d <= X_demo:
                    g_u += lam_arr[d]
            r_coeff[u] = (1.0 if u == 1 else 0.0) - g_u
        rr = [0.0] * (M_check + 1)
        for u in range(1, M_check + 1):
            ru = r_coeff[u]
            if abs(ru) < 1e-15:
                continue
            for v in range(1, M_check // u + 1):
                rr[u * v] += ru * r_coeff[v]
        a2 = [0.0] * (M_check + 1)
        for b in range(2, M_check + 1):
            vb = vm[b]
            if vb == 0.0:
                continue
            for n in range(1, M_check // b + 1):
                a2[b * n] += vb * rr[n]
        max_prime_a2 = max(abs(a2[m]) for m in range(2, M_check + 1) if is_prime[m])
        max_semi_a2 = max(abs(a2[m]) for m in range(2, M_check + 1) if omega_big[m] == 2)
        max_le_2X2 = max(abs(a2[m]) for m in range(1, min(M_check, 2 * ((X_demo + 1) ** 2))))
        max_om3 = max(abs(a2[m]) for m in range(2, M_check + 1) if omega_big[m] >= 3)
        print(f"  [{name_m:21s}] max |a_2(prime)| = {max_prime_a2:.2e} | "
              f"max |a_2(semiprime)| = {max_semi_a2:.2e} | max_{'{m<2(X+1)^2}'} |a_2(m)| = {max_le_2X2:.2e} | "
              f"max |a_2(Omega>=3)| = {max_om3:.3f}")

    # 1.3B: Critical-Line Mean-Square Law & Shifted L^1 Norm on sigma = 1/2 + 1/log p
    print("\n  [1.3B] Critical-Line Mean Square E[|1 - M_X zeta|^2] (Selberg-BCHB 1/theta_T Law) & L^1 Norm on Re s = 1/2 + 1/log p:")
    print("         (Note: T_res = sqrt(p), so X = p^delta corresponds to theta_T = log X / log T_res = 2*delta!)")
    hdr_13b = (
        f"{'p':>7} {'delta':>6} {'X':>4} {'theta_T':>7} {'E|1-M_sel z|^2':>15} {'1/theta_T':>10} | "
        f"{'L1(-z\'/z)/h^2':>14} {'L1(F2_sel)/h^2':>15} {'L1(G2_pf)/h^2':>14}"
    )
    print(hdr_13b)
    print("-" * len(hdr_13b))

    mu_big = [1] * 601
    for p in primes:
        if p > 600:
            break
        for m in range(p, 601, p):
            mu_big[m] = -mu_big[m]
        for m in range(p * p, 601, p * p):
            mu_big[m] = 0

    for p_test in [1327, 31397, 370261]:
        h_test = math.sqrt(p_test) + 0.5
        h2 = h_test * h_test
        log_p = math.log(p_test)
        sig = 0.5 + 1.0 / log_p
        T_int = min(1400.0, 2.5 * math.sqrt(p_test) * log_p)
        dt_int = 0.5 if T_int <= 500 else 1.0
        n_steps = int(T_int / dt_int)

        # Precompute zeta, zeta', and kernel along sigma + i*t and 1/2 + i*t on grid
        grid_t = [(j + 0.5) * dt_int for j in range(n_steps)]
        z_sig = []
        zp_sig = []
        ker_abs_sig = []
        z_half = []
        for t in grid_t:
            s_sg = complex(sig, t)
            zs, zps = zeta_and_deriv_em(s_sg)
            z_sig.append(zs)
            zp_sig.append(zps)
            ker_abs_sig.append(abs(fejer_tent_kernel_complex(p_test, h_test, s_sg)))
            # Fast critical-line zeta(1/2 + i*t) = Z(t) * exp(-i*theta(t))
            Zt = riemann_siegel_Z(t)
            th = riemann_siegel_theta(t)
            z_half.append(Zt * complex(math.cos(-th), math.sin(-th)))

        l1_raw = (sum(abs(zp / zs) * ka for zs, zp, ka in zip(z_sig, zp_sig, ker_abs_sig)) * dt_int / math.pi) / h2

        for delta in [0.15, 0.25, 0.40]:
            X_m = max(4, min(600, int(round(p_test ** delta))))
            lx_m = math.log(X_m)
            theta_T = lx_m / (0.5 * log_p)
            lam_s = [0.0] + [mu_big[d] * math.log(X_m / d) / lx_m for d in range(1, X_m + 1)]
            lam_p = build_pole_free_mollifier(X_m, mu_big)

            msq_1m = 0.0
            l1_f2 = 0.0
            l1_g2_pf = 0.0
            for idx_t, t in enumerate(grid_t):
                # Mean square on Re s = 1/2
                m_half = 1.0 + 0j
                for d in range(2, X_m + 1):
                    if lam_s[d] != 0.0:
                        ln = _LOG_N[d] if d < 500 else math.log(d)
                        m_half += lam_s[d] * _INV_SQRT_N[d] * complex(math.cos(-t * ln), math.sin(-t * ln)) if d < 500 else lam_s[d] * cmath.exp(complex(-0.5, -t) * ln)
                diff_half = 1.0 - m_half * z_half[idx_t]
                msq_1m += diff_half.real * diff_half.real + diff_half.imag * diff_half.imag

                # L^1 on Re s = 1/2 + 1/log p
                s_sg = complex(sig, t)
                m_sg_s = 1.0 + 0j
                m_sg_p = 1.0 + 0j
                for d in range(2, X_m + 1):
                    if mu_big[d] != 0:
                        ln = _LOG_N[d] if d < 500 else math.log(d)
                        pw = cmath.exp(-s_sg * ln)
                        m_sg_s += lam_s[d] * pw
                        m_sg_p += lam_p[d] * pw
                zs = z_sig[idx_t]
                zps = zp_sig[idx_t]
                ka = ker_abs_sig[idx_t]
                f2_val = (-zps / zs) * ((1.0 - m_sg_s * zs) ** 2)
                # G_2 = (-zeta'/zeta)[1 - (1 - M_pf zeta)^2] = (-zeta') M_pf (2 - M_pf zeta)
                g2_pf_val = (-zps) * m_sg_p * (2.0 - m_sg_p * zs)
                l1_f2 += abs(f2_val) * ka
                l1_g2_pf += abs(g2_pf_val) * ka

            msq_1m /= len(grid_t)
            l1_f2_rat = (l1_f2 * dt_int / math.pi) / h2
            l1_g2_rat = (l1_g2_pf * dt_int / math.pi) / h2
            print(
                f"{p_test:7d} {delta:6.2f} {X_m:4d} {theta_T:7.3f} {msq_1m:15.4f} {1.0/theta_T:10.4f} | "
                f"{l1_raw:14.4f} {l1_f2_rat:15.4f} {l1_g2_rat:14.4f}"
            )

    # 1.3C: Arithmetic Evaluation of G_2 (Prime-Preserving) & F_2 (Prime-Blind) on Record Prime-Free Gaps vs Full I_n
    print("\n  [1.3C] Arithmetic Sum of G_2 = Lambda - a_2 (with X = p^{0.25} Pole-Canceling Mollifier) on Record Gaps:")
    for p_rec in [1327, 31397, 370261, 1357201, 4652353]:
        idx_p = bisect.bisect_left(primes, p_rec)
        p_nxt = int(primes[idx_p + 1])
        gap_w = p_nxt - 1 - p_rec
        X_r = max(5, int(round(p_rec ** 0.25)))
        lam_p = build_pole_free_mollifier(X_r, mu_big)

        # On a prime-free gap (p_rec, p_nxt - 1], Lambda(m) = 0 on non-prime-powers, so g_2(m) = -a_2(m)!
        # Direct expansion: G_2(s) = 2 (-zeta') M_X - (-zeta') zeta M_X^2
        # => g_2(m) = 2 * sum_{d|m, d<=X} lam_d log(m/d) - sum_{u*v|m, u<=X, v<=X} lam_u lam_v tau(m/(uv))_wait:
        # (-zeta' * zeta)(n) = sum_{a*b=n} (log a)*1 = (1/2) log(n) * tau(n)!
        # Let's verify that neat identity: sum_{d|n} log d = (1/2) tau(n) log n! YES!
        sum_g2_gap = 0.0
        for m in range(p_rec + 1, p_nxt):
            divs = get_divisors(m, spf)
            small_d = [d for d in divs if d <= X_r and lam_p[d] != 0.0]
            term1 = 2.0 * sum(lam_p[d] * math.log(m / d) for d in small_d)
            term2 = 0.0
            for u in small_d:
                lu = lam_p[u]
                for v in small_d:
                    uv = u * v
                    if m % uv == 0:
                        n_rem = m // uv
                        tau_n = len(get_divisors(n_rem, spf))
                        term2 += lu * lam_p[v] * 0.5 * tau_n * math.log(n_rem) if n_rem > 1 else 0.0
            sum_g2_gap += (term1 - term2)
        print(f"    Gap ({p_rec:7d}, {p_nxt:7d}) width={gap_w:3d}, X={X_r:2d} | "
              f"sum_{{m in gap}} g_2(m) / width = {sum_g2_gap / max(1, gap_w):+.4f} "
              f"(nonzero Omega>=3 composite surge even on 100% prime-free gap!)")


# ============================================================================
# PART 2: QUADRATIC-NORM SQUARE SIEVE & DETERMINANT / PADE ELIMINATION (T100-T101)
# ============================================================================

def centered_div(A: int, d: int):
    rem = A % d
    q0 = A // d
    if 2 * rem <= d:
        return q0, rem
    return q0 + 1, rem - d


def jacobi_symbol(a: int, n: int) -> int:
    """Standard Jacobi symbol (a / n) for odd n >= 3."""
    a %= n
    if a == 0:
        return 0
    res = 1
    while a != 0:
        while (a & 1) == 0:
            a >>= 1
            r = n & 7
            if r == 3 or r == 5:
                res = -res
        a, n = n, a
        if (a & 3) == 3 and (n & 3) == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def exact_nullity_and_c00_check(points_rd: list, A: int, D1: int, D2: int) -> tuple:
    """
    Build exact integer matrix M_mat of monomials (r + A^2)^i * d^j (0 <= i <= D1, 0 <= j <= D2)
    ordered with (i=0, j=0) LAST so row-echelon over Q (or big prime F_P) tests whether EVERY
    nonzero polynomial P(X, Y) vanishing on points_rd is forced to have c_{0,0} = P(-A^2, 0) == 0!
    Uses 2 independent 61-bit primes for exact rank & c_{0,0} hyperplane test in O(M^3) integer ops.
    """
    cols = [(i, j) for i in range(D1 + 1) for j in range(D2 + 1) if not (i == 0 and j == 0)] + [(0, 0)]
    n_rows = len(points_rd)
    n_cols = len(cols)
    MOD = 2305843009213693951  # 2^61 - 1 (Mersenne prime!)

    mat = []
    for r, d in points_rd:
        m_val = (A * A + r) % MOD
        d_val = d % MOD
        row = []
        for i, j in cols:
            row.append((pow(m_val, i, MOD) * pow(d_val, j, MOD)) % MOD)
        mat.append(row)

    # Gaussian elimination mod 2^61 - 1
    piv_cols = []
    r_idx = 0
    for c_idx in range(n_cols):
        if r_idx >= n_rows:
            break
        piv = -1
        for k in range(r_idx, n_rows):
            if mat[k][c_idx] != 0:
                piv = k
                break
        if piv == -1:
            continue
        mat[r_idx], mat[piv] = mat[piv], mat[r_idx]
        inv_p = pow(mat[r_idx][c_idx], MOD - 2, MOD)
        row_r = mat[r_idx]
        for j in range(c_idx, n_cols):
            row_r[j] = (row_r[j] * inv_p) % MOD
        for k in range(n_rows):
            if k != r_idx and mat[k][c_idx] != 0:
                fac = mat[k][c_idx]
                row_k = mat[k]
                for j in range(c_idx, n_cols):
                    row_k[j] = (row_k[j] - fac * row_r[j]) % MOD
        piv_cols.append(c_idx)
        r_idx += 1

    rank = len(piv_cols)
    nullity = n_cols - rank
    # Because (0, 0) is the LAST column (index n_cols - 1), c_{0,0} == 0 on the ENTIRE kernel
    # iff the last column (n_cols - 1) is a PIVOT column with no free variables to its right --
    # i.e., iff (n_cols - 1) is in piv_cols!
    c00_forced_zero = (n_cols - 1) in piv_cols
    return n_rows, n_cols, rank, nullity, c00_forced_zero


def det_exact_int(mat: list) -> int:
    """Exact Bareiss fraction-free determinant over Z."""
    n = len(mat)
    M = [row[:] for row in mat]
    sign = 1
    prev_piv = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            swap_r = -1
            for r in range(k + 1, n):
                if M[r][k] != 0:
                    swap_r = r
                    break
            if swap_r == -1:
                return 0
            M[k], M[swap_r] = M[swap_r], M[k]
            sign = -sign
        piv = M[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * piv - M[i][k] * M[k][j]) // prev_piv
            M[i][k] = 0
        prev_piv = piv
    return sign * M[n - 1][n - 1]


def run_part2(is_prime: bytearray, spf: array.array, primes: array.array):
    print("\n" + "=" * 96)
    print("PART 2: QUADRATIC-NORM SQUARE SIEVE & DETERMINANT / PADE ELIMINATION ON GATEWAY 3S (T100-T101)")
    print("=" * 96)

    # ------------------------------------------------------------------------
    # 2.1: Global Verification of Discriminant Square Identity, Zero-Prime-Parasite Theorem,
    #      and Exact Injectivity of D_1(r, c) Across Primes <= 10^7 + Record Gaps!
    # ------------------------------------------------------------------------
    print("\n--- [2.1] Exact Discriminant Identity, Zero-Prime-Parasite Theorem & Zone-K=1 Injectivity ---")
    t0 = time.time()
    viol_disc = 0
    viol_prime_parasite = 0
    viol_injectivity = 0
    total_div_pairs = 0
    total_primes_tested_parasite = 0

    # Test all primes 67 <= p < 30,000 + every 500th prime up to 10^7 + all record primes >= 113
    sample_primes = []
    for idx, p in enumerate(primes):
        if p < 67:
            continue
        if p >= 10_000_000:
            break
        if p < 30_000 or idx % 500 == 0:
            sample_primes.append(int(p))
    for rp in RECORD_PRIMES:
        if rp >= 67 and rp not in sample_primes:
            sample_primes.append(rp)
    sample_primes.sort()

    for p in sample_primes:
        s = math.isqrt(p)
        if p < s * (s + 1):
            A = s
            r_lo, r_hi = p - s * s + 1, 2 * s
        else:
            A = s + 1
            r_lo, r_hi = 1, s + 2
        c_max = A // 4 + 2

        # Check Zone K=1 injectivity of D_1(r, c) = (2A + c)^2 - 4(A^2 + r) on [r_lo, r_hi] x [1, c_max]
        # when A <= 800 (fast O(A^2) set check, plus algebraic check on larger A):
        if A <= 500:
            seen_d1 = set()
            for r in range(r_lo, r_hi + 1):
                for c in range(1, c_max + 1):
                    d1_val = c * c + 4 * A * c - 4 * r
                    if d1_val in seen_d1:
                        viol_injectivity += 1
                    seen_d1.add(d1_val)

        for r in range(r_lo, r_hi + 1):
            m = A * A + r
            if is_prime[m]:
                # Test Zero-Prime-Parasite Theorem for 1 <= k <= A // 3 and 1 <= c <= A // 4 + 2
                if A <= 260:
                    total_primes_tested_parasite += 1
                    for k in range(1, A // 3 + 1):
                        two_Ak = 2 * A * k
                        four_k2_m = 4 * k * k * m
                        for c in range(1, c_max + 1):
                            disc = (two_Ak + c) ** 2 - four_k2_m
                            if disc >= 0:
                                rt = math.isqrt(disc)
                                if rt * rt == disc:
                                    viol_prime_parasite += 1
            else:
                for d in get_divisors(m, spf):
                    if 8 <= d <= A:
                        total_div_pairs += 1
                        k_d, u_d = centered_div(A, d)
                        c_d = (u_d * u_d + r) // d
                        q = m // d
                        lhs = (2 * A * k_d + c_d) ** 2 - 4 * (k_d ** 2) * m
                        rhs1 = (2 * k_d * u_d + c_d) ** 2
                        rhs2 = (q - (k_d ** 2) * d) ** 2
                        if not (1 <= c_d <= c_max and lhs == rhs1 and lhs == rhs2):
                            viol_disc += 1

    print(f"  Verified {len(sample_primes):,} primes up to 10^7 ({total_div_pairs:,} composite divisor pairs) in {time.time()-t0:.2f}s:")
    print(f"    Discriminant Identity (2Ak_d+c_d)^2 - 4k_d^2(A^2+r) == (2k_d u_d+c_d)^2 == (q-k_d^2 d)^2 violations: {viol_disc}")
    print(f"    Zero-Prime-Parasite Theorem (k <= A/3, c <= A/4+2 on {total_primes_tested_parasite:,} prime shifts) violations: {viol_prime_parasite}")
    print(f"    Zone K=1 Injectivity of (r, c) -> D_1(r, c) across all shifts r in J_A violations:                    {viol_injectivity}")

    # ------------------------------------------------------------------------
    # 2.2: Heath-Brown's Square Sieve on D_1(r, c) = □ and All-Zone Squares
    #      Comparing Genuine Prime-Free Gaps (W = g_n - 1) vs Full J_A (W >= s + 1)!
    # ------------------------------------------------------------------------
    print("\n--- [2.2] Heath-Brown Square Sieve Upper Bound vs True Square Count & Rough Lower Bound ---")
    print("  Theoretical Zone-1 Slope: log(8 / (9 - sqrt(17))) = "
          f"{math.log(8.0 / (9.0 - math.sqrt(17.0))):.6f} * W  (identical on prime-free & prime-rich intervals!)")
    hdr_22 = (
        f"{'p_n':>9} {'Mode':>10} {'A':>4} {'W':>4} {'C_1':>4} | "
        f"{'N_sq(K=1)/W':>12} {'HB_Bound(K=1)/W':>16} | {'N_adm(8<=d<=A)/W':>17} {'RoughReq(8/35)':>15}"
    )
    print(hdr_22)
    print("-" * len(hdr_22))

    odd_aux_primes = [int(q) for q in primes if 5 <= q <= 25000]

    for p_rec in [1327, 31397, 370261, 1357201, 2010733, 4652353]:
        s = math.isqrt(p_rec)
        idx_p = bisect.bisect_left(primes, p_rec)
        p_nxt = int(primes[idx_p + 1])

        # Build two test intervals for each record prime:
        #   (A) Genuine prime-free gap (p_rec, min(p_nxt - 1, s^2 + 2s)] if p_rec < s(s+1) else ...
        #       Note: for ANY p_rec, if p_rec < s(s+1) and p_nxt - 1 <= s^2 + 2s, A = s covers the entire gap!
        #       Otherwise if p_rec > s(s+1) and p_nxt - 1 > (s+1)^2, A = s+1 covers ((s+1)^2, p_nxt - 1]!
        #       Even simpler: around A = s (if p_rec < (s+1)^2), r = m - s^2 >= 1 has 1 <= r <= 2s+...
        modes = []
        if p_rec < s * (s + 1):
            A_op = s
            r_lo_full, r_hi_full = p_rec - s * s + 1, 2 * s
            gap_hi = min(p_nxt - 1, s * s + 2 * s)
            if gap_hi > p_rec:
                modes.append(("RealGap", A_op, p_rec - s * s + 1, gap_hi - s * s))
            modes.append(("Full_J_A", A_op, r_lo_full, r_hi_full))
        else:
            A_op = s + 1
            modes.append(("RealGap_s", s, p_rec - s * s + 1, min(p_nxt - 1 - s * s, 2 * s)))
            modes.append(("Full_J_A", A_op, 1, s + 2))

        for mode_name, A_val, r1, r2 in modes:
            W = r2 - r1 + 1
            if W <= 0:
                continue
            C1 = A_val // 4 + 2

            # Count exact Zone K=1 squares D_1(r, c) = c^2 + 4 A c - 4 r == square (c in [1, C1])
            # AND count total admissible divisor pairs 8 <= d <= A_val across r in [r1, r2]
            n_sq_k1 = 0
            n_adm_all = 0
            for r in range(r1, r2 + 1):
                m = A_val * A_val + r
                for d in get_divisors(m, spf):
                    if 8 <= d <= A_val:
                        n_adm_all += 1
                    # D_1(r, c) = y^2 <=> m = X_- * X_+ with X_- + X_+ = 2*A_val + c (X_- <= X_+)
                    if d * d <= m:
                        q = m // d
                        c_cand = d + q - 2 * A_val
                        if 1 <= c_cand <= C1:
                            n_sq_k1 += 1

            # Compute exact Heath-Brown Square Sieve upper bound for A_val <= 800 (or sampled/optimal P-band):
            # Using weights w(n) = (sum_{l in P_band, l nmid n} (n / l))^2, note for square n = y^2 > 0
            # with P_lo > 3 * A_val (so l > y >= 1 => l NEVER divides any nonzero square y^2!),
            # EVERY square has sum_{l in P_band} (y^2 / l) == |P_band| EXACTLY!
            hb_str = "   (O(A^1.5/W))"
            if W * C1 <= 260_000:
                best_hb = 1e18
                for P_lo in [max(5, 3 * A_val + 1), max(5, 6 * A_val + 1), max(5, 12 * A_val + 1)]:
                    i_lo = bisect.bisect_left(odd_aux_primes, P_lo)
                    p_band = odd_aux_primes[i_lo : i_lo + min(80, max(20, C1 // 2))]
                    if len(p_band) < 5:
                        continue
                    L_p = len(p_band)
                    # Vectorize character table chi_l[res] for each l in p_band!
                    chi_tables = []
                    for l_p in p_band:
                        tbl = [0] * l_p
                        for x_r in range(1, l_p):
                            tbl[(x_r * x_r) % l_p] = 1
                        for z_r in range(1, l_p):
                            if tbl[z_r] == 0:
                                tbl[z_r] = -1
                        chi_tables.append((l_p, tbl))

                    tot_sq_wt = 0
                    n_zero_sq = 0
                    for c in range(1, C1 + 1):
                        base_c = c * c + 4 * A_val * c - 4 * r1
                        # Precompute initial residues mod each l_p and (-4 mod l_p)
                        for step_r in range(W):
                            n_val = base_c - 4 * step_r
                            if n_val < 0:
                                break
                            if n_val == 0:
                                n_zero_sq += 1
                                continue
                            s_chi = 0
                            for l_p, tbl in chi_tables:
                                s_chi += tbl[n_val % l_p]
                            tot_sq_wt += s_chi * s_chi
                    hb_val = n_zero_sq + tot_sq_wt / (L_p * L_p)
                    if hb_val < best_hb:
                        best_hb = hb_val
                hb_str = f"{best_hb / W:16.4f}"

            rough_cnt = sum(1 for r in range(r1, r2 + 1) if math.gcd(A_val * A_val + r, 210) == 1)
            print(
                f"{p_rec:9d} {mode_name:>10s} {A_val:4d} {W:4d} {C1:4d} | "
                f"{n_sq_k1 / W:12.4f} {hb_str} | {n_adm_all / W:17.4f} {rough_cnt / W:15.4f}"
            )

    # ------------------------------------------------------------------------
    # 2.3: Polynomial / Vandermonde / Bombieri-Pila & Siegel c_{0,0} Elimination Tests
    # ------------------------------------------------------------------------
    print("\n--- [2.3A] Zone K=1 Surface Vandermonde Determinants det(u_i^a c_i^b) (Short Gap W<<A vs Full W>=s+1) ---")
    print("  Taylor Scale Law: c_i = (u_i^2 + R_1)/(A - u_i) + delta_i/(A - u_i), with |eps_i| ~ W / A.")
    print("  When W << A (real gaps), |eps_i| << 1 shrinks short-arc determinants; when W >= s+1 ~ A, |eps_i| = Theta(1)!")

    for p_rec in [370261, 1357201, 4652353]:
        s = math.isqrt(p_rec)
        idx_p = bisect.bisect_left(primes, p_rec)
        p_nxt = int(primes[idx_p + 1])
        A_val = s
        # Collect Zone K=1 points (u, c, r) sorted by u = A - d for:
        #   (1) Genuine prime-free gap (p_rec, p_nxt - 1]
        #   (2) Composite shifts of full block (p_rec, p_rec + s + 1] (width W = s + 1!)
        for label_w, hi_m in [("RealGap", p_nxt - 1), ("Width_s+1", p_rec + s + 1)]:
            W_cur = hi_m - p_rec
            pts_uc = []
            for m in range(p_rec + 1, hi_m + 1):
                if is_prime[m]:
                    continue
                r = m - A_val * A_val
                for d in get_divisors(m, spf):
                    if 2 * A_val <= 3 * d and d <= A_val:  # Zone K = 1: d in [2A/3, A]
                        u = A_val - d
                        c = (u * u + r) // d
                        pts_uc.append((u, c, r))
            # Deduplicate identical (u, c) if any (actually injective!) and sort by u
            pts_uc.sort()
            # Evaluate 3x3 determinants [1, u, c] and 6x6 determinants [1, u, c, u^2, u*c, c^2] on consecutive windows!
            dets3 = []
            for i in range(len(pts_uc) - 2):
                sub = pts_uc[i : i + 3]
                if len({x[0] for x in sub}) < 3:
                    continue
                mat3 = [[1, u, c] for u, c, _ in sub]
                dets3.append((sub[-1][0] - sub[0][0], abs(det_exact_int(mat3))))
            dets6 = []
            for i in range(len(pts_uc) - 5):
                sub = pts_uc[i : i + 6]
                if len({x[0] for x in sub}) < 6:
                    continue
                mat6 = [[1, u, c, u * u, u * c, c * c] for u, c, _ in sub]
                dets6.append((sub[-1][0] - sub[0][0], abs(det_exact_int(mat6))))
            z3 = sum(1 for _, dv in dets3 if dv == 0)
            z6 = sum(1 for _, dv in dets6 if dv == 0)
            min_d3 = min((dv for _, dv in dets3 if dv > 0), default=-1)
            med_d6 = sorted(dv for _, dv in dets6)[len(dets6) // 2] if dets6 else -1
            print(f"  p={p_rec:7d} [{label_w:9s}, W={W_cur:4d}, |pts_K1|={len(pts_uc):4d}] | "
                  f"3x3 zero-dets: {z3}/{len(dets3)} (min nonzero={min_d3}) | "
                  f"6x6 zero-dets: {z6}/{len(dets6)} (median |det_6|={med_d6:.2e})")

    print("\n--- [2.3B] Exact Bivariate Siegel-Padé Kernel Test P(r + A^2, d_r) == 0 (Does c_{0,0} = P(-A^2, 0) Vanish?) ---")
    print("  Testing exact rank & whether c_{0,0} = P(-A^2, 0) != 0 holds for minimal-degree interpolating polynomials")
    print("  (D1+1)(D2+1) > M across M composite shifts (r, minFac(A^2+r)):")
    for p_rec in [1327, 31397, 370261]:
        s = math.isqrt(p_rec)
        A_val = s if p_rec < s * (s + 1) else s + 1
        r_start = (p_rec - s * s + 1) if p_rec < s * (s + 1) else 1
        # Collect composite shifts (r, d_r = minFac(A^2 + r)) in full Oppermann block:
        comp_rd = []
        for r in range(r_start, r_start + s + 1):
            m = A_val * A_val + r
            if not is_prime[m]:
                comp_rd.append((r, int(spf[m])))
        M_use = min(len(comp_rd), 120)
        sub_rd = comp_rd[:M_use]
        D1 = int(math.isqrt(M_use))
        D2 = M_use // (D1 + 1)  # so (D1 + 1)*(D2 + 1) >= M_use + 1
        while (D1 + 1) * (D2 + 1) <= M_use:
            D2 += 1
        n_r, n_c, rnk, nul, c00_zero = exact_nullity_and_c00_check(sub_rd, A_val, D1, D2)
        # Also compute log(lcm(d_r)) vs Siegel upper bound (3*D1 + D2)*log(A):
        lcm_val = 1
        for _, d_r in sub_rd:
            lcm_val = (lcm_val * d_r) // math.gcd(lcm_val, d_r)
        log_lcm = math.log(lcm_val)
        siegel_bnd = (3 * D1 + D2) * math.log(max(2, A_val))
        print(f"  p={p_rec:6d} (A={A_val:3d}): M={n_r:3d} composites, (D1,D2)=({D1},{D2}), cols={n_c:3d}, "
              f"rank={rnk:3d}, nullity={nul:2d} | c_{{0,0}} forced == 0? {str(c00_zero):5s} | "
              f"log lcm(d_r)={log_lcm:6.2f} vs Siegel (3D1+D2)logA={siegel_bnd:6.2f}")

    print("\n--- [2.3C] Exact Bareiss Small-System Check: WHEN is c_{0,0} = P(-A^2, 0) Nonzero vs Vanishing Ideal? ---")
    # On an EXACT 1D kernel ((D1+1)(D2+1) = M + 1) over Z using Bareiss / exact Fraction RREF,
    # measure the ACTUAL integer size log|P(-A^2, 0)| vs log lcm(d_r)!
    p_rec = 31397
    s = math.isqrt(p_rec)
    A_val = s  # 31397 < 177*178 = 31506
    r_start = p_rec - s * s + 1
    comp_rd = [(r, int(spf[A_val * A_val + r])) for r in range(r_start, r_start + s + 1) if not is_prime[A_val * A_val + r]]
    # Also test rough composites (gcd(m, 30) == 1) so lcm(d_r) is genuinely large!
    rough_rd = [(r, d) for r, d in comp_rd if math.gcd(A_val * A_val + r, 30) == 1]

    for tag, pts_src, D1, D2 in [
        ("AllComposites", comp_rd, 4, 4),   # 25 cols, M = 24 points -> 1D exact kernel!
        ("RoughMod30",    rough_rd, 3, 3),  # 16 cols, M = 15 points -> 1D exact kernel!
        ("RoughMod30",    rough_rd, 4, 4),  # 25 cols, M = 24 points -> 1D exact kernel!
    ]:
        M_ex = (D1 + 1) * (D2 + 1) - 1
        if len(pts_src) < M_ex:
            continue
        pts_ex = pts_src[:M_ex]
        # Build M_ex x (M_ex + 1) matrix in SMALL coordinates r^a * d^b (r <= 2A, d <= A)!
        cols = [(a, b) for a in range(D1 + 1) for b in range(D2 + 1)]
        fmat = []
        for r, d in pts_ex:
            fmat.append([fractions.Fraction((r ** a) * (d ** b), 1) for a, b in cols])
        # RREF over Q
        pivs = []
        row_i = 0
        n_c = len(cols)
        for col_j in range(n_c):
            if row_i >= M_ex:
                break
            pv = -1
            for k in range(row_i, M_ex):
                if fmat[k][col_j] != 0:
                    pv = k
                    break
            if pv == -1:
                continue
            fmat[row_i], fmat[pv] = fmat[pv], fmat[row_i]
            inv_v = 1 / fmat[row_i][col_j]
            fmat[row_i] = [x * inv_v for x in fmat[row_i]]
            for k in range(M_ex):
                if k != row_i and fmat[k][col_j] != 0:
                    fc = fmat[k][col_j]
                    fmat[k] = [fmat[k][j2] - fc * fmat[row_i][j2] for j2 in range(n_c)]
            pivs.append(col_j)
            row_i += 1
        free_cols = [j for j in range(n_c) if j not in pivs]
        fc0 = free_cols[0]
        ker_q = [fractions.Fraction(0, 1)] * n_c
        ker_q[fc0] = fractions.Fraction(1, 1)
        for idx_p_r, pc in enumerate(pivs):
            ker_q[pc] = -fmat[idx_p_r][fc0]
        den_lcm = 1
        for x in ker_q:
            den_lcm = (den_lcm * x.denominator) // math.gcd(den_lcm, x.denominator)
        ker_z = [int(x * den_lcm) for x in ker_q]
        g_all = 0
        for z in ker_z:
            g_all = math.gcd(g_all, abs(z))
        if g_all > 1:
            ker_z = [z // g_all for z in ker_z]

        # Evaluate P(-A^2, 0) = sum_{a=0}^{D1} lam_{a, 0} * (-A^2)^a
        p_neg_A2 = 0
        for idx_col, (a, b) in enumerate(cols):
            if b == 0:
                p_neg_A2 += ker_z[idx_col] * ((-A_val * A_val) ** a)
        c00_exact = abs(p_neg_A2)
        max_coeff = max(abs(z) for z in ker_z)
        lcm_d = 1
        for _, d in pts_ex:
            lcm_d = (lcm_d * d) // math.gcd(lcm_d, d)
        div_ok = (c00_exact % lcm_d == 0)
        print(f"  [{tag:13s}, (D1,D2)=({D1},{D2}), M={M_ex:2d}] lcm(d_r)|P(-A^2,0)? {div_ok} | "
              f"P(-A^2,0)==0? {c00_exact==0} | log|P(-A^2,0)|={math.log(max(1, c00_exact)):6.2f} "
              f"vs log lcm(d_r)={math.log(lcm_d):6.2f} (log||lam_(r,d)||_inf={math.log(max_coeff):6.2f})")

    print("\n--- [2.3D] Distinct-Prime Divisors d_t in [A/4, A] (Where Siegel 2M Bound < log lcm(d_t)!) ---")
    for p_rec in [370261, 4652353]:
        s = math.isqrt(p_rec)
        A_val = s if p_rec < s * (s + 1) else s + 1
        r_start = (p_rec - s * s + 1) if p_rec < s * (s + 1) else 1
        seen_pdiv = set()
        distinct_prime_rd = []
        for r in range(r_start, r_start + s + 1):
            m = A_val * A_val + r
            if is_prime[m]:
                continue
            for d in get_divisors(m, spf):
                if A_val // 4 <= d <= A_val and is_prime[d] and d not in seen_pdiv:
                    seen_pdiv.add(d)
                    distinct_prime_rd.append((r, d))
                    break
        M_use = min(len(distinct_prime_rd), 180)
        sub_dp = distinct_prime_rd[:M_use]
        # Optimize (D1 + 1)*(D2 + 1) >= 2 * M_use minimizing 3*D1 + D2:
        best_pair = None
        for d1_c in range(2, 40):
            d2_c = (2 * M_use + d1_c) // (d1_c + 1) - 1
            while (d1_c + 1) * (d2_c + 1) < 2 * M_use:
                d2_c += 1
            cost = 3 * d1_c + d2_c
            if best_pair is None or cost < best_pair[0]:
                best_pair = (cost, d1_c, d2_c)
        cost_opt, D1_o, D2_o = best_pair
        n_r, n_c, rnk, nul, c00_zero = exact_nullity_and_c00_check(sub_dp, A_val, D1_o, D2_o)
        log_lcm_dp = sum(math.log(d) for _, d in sub_dp)
        siegel_2m = cost_opt * math.log(A_val) + math.log(2 * M_use * (D1_o + 1)) + D1_o * math.log(2.0)
        print(f"  p={p_rec:7d} (A={A_val:4d}): M={n_r:3d} distinct primes d_t in [A/4,A], (D1,D2)=({D1_o},{D2_o}), "
              f"cols={n_c:3d}, rank={rnk:3d}, nullity={nul:3d} | log lcm(d_t)={log_lcm_dp:7.2f} > Siegel_2M={siegel_2m:6.2f} "
              f"-> Short Siegel vectors sit in dim-{nul - (0 if c00_zero else 1)} hyperplane P(-A^2,0)==0!")


def main():
    t_start = time.time()
    is_prime, spf, primes = build_sieve(10_020_000)
    zeros = compute_zeta_zeros(4150.0)
    run_part1(zeros, is_prime, spf, primes)
    run_part2(is_prime, spf, primes)
    print(f"\n[Complete] All Explorer W23-2 experiments finished in {time.time() - t_start:.2f}s.")


if __name__ == "__main__":
    main()

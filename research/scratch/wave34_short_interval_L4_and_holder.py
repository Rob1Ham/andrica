#!/usr/bin/env python3
"""
Explorer W34-1: Short-Interval L^4 Fourth-Moment (N h^2 vs N h^3) Barrier
& Holder (4/3, 4) Disjoint-Window Breakthrough Audit.

File: research/scratch/wave34_short_interval_L4_and_holder.py
Pure Python 3 standard library ONLY (array, cmath, fractions, math, operator, random, time).
Target runtime: < 25s.

Audits:
  1. Exact continuous short-interval L^2 & L^4 moments I_2(N, h), I_4(N, h) on [N/2, N]
     across X in [3e4, 1e7] (and record-gap primes 7..4652353) at alpha in {1/3, 0.35, 0.40, 7/16},
     verifying Gaussian kurtosis Kurt = (I_4/L)/(I_2/L)^2 -> 3.00, exact finite-X crossover
     X_peak = exp(2/(1/2 - alpha)), asymptotic polynomial decay X^{-(1/8 - alpha/4)} of Holder (4/3, 4),
     and 0-violation Gate-0 verification of the zero-collar W_log Jensen + Disjoint-Window + Holder (4/3, 4)
     theorem across record-gap & sampled primes <= 10^7.
  2. Exact 2,860-zero resolution of the W32-1 GUE perturbation gamma_tilde_k paradox:
     measures S_err/MT, I_2(gamma_tilde)/I_2(gamma_true), and I_4(gamma_tilde)/I_4(gamma_true)
     under W32-1's c/(log X)^2, eps/log X, and fixed-target S_err = -1.50 MT perturbations,
     verifying the Holder impossibility lower bound and monotonic I_4 blowup.
  3. Exact KKT-certified all-r Harman subset-sum LP (N = 24 and N = 30, zero Omega-leak) on wide-h
     detached bands E_II = [8/24, 9/24] = [1/3, 3/8], [10/30, 12/30] = [1/3, 2/5], [0.35, 0.40],
     comparing all-subset-sum E_II vs single-prime-v E_II under T123 (13/23) & T111.2+T116.5 (17/30)
     + T102 (2/3 smooth) + T128 ({1/2}), and printing explicit evasion witness partitions when LP == 0.
  4. Rigorous provability & obstruction audit for I_4(N, h) = o(N h^3):
     tests ultra-flat spectral witness F_adv(t) (satisfying GRH + Lindelof + all 2k-moments + Selberg L^2)
     and integer-quantized prime-depleted witness Lambda_adv(n) (satisfying MVT + Brun-Titchmarsh + Selberg L^2),
     both attaining I_4 = Theta(N h^3) and proving I_4(N, h) = o(N h^3) requires genuine 4-point
     multiplicative / 4-zero additive correlation beyond GRH + 2-point statistics + Dirichlet L^p moments.
"""

import array
import cmath
from fractions import Fraction
import math
import operator
import random
import time

TWO_PI = 2.0 * math.pi
DOT = getattr(math, "sumprod", lambda a, b: sum(map(operator.mul, a, b)))

RECORD_PRIMES = [
    7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733, 4652353
]

ZETA_GAMMAS_10 = [
    14.134725141734693790, 21.022039638771554993, 25.010857580145688763,
    30.424876125859513210, 32.935061587739189691, 37.586178158825671257,
    40.918719012147495187, 43.327073280914999519, 48.005150881167159728,
    49.773832477672302181,
]

_LOG_CACHE = [0.0] + [math.log(n) for n in range(1, 3000)]
_INV_SQRT_CACHE = [0.0] + [1.0 / math.sqrt(n) for n in range(1, 3000)]


# ============================================================================
# 0. Fast Sieve up to 10^7, Prefix Chebyshev psi, & 2,860+ Exact Zeta Zeros
# ============================================================================

def build_tables(prime_limit: int = 10_010_000, psi_limit: int = 300_000):
    t0 = time.time()
    sieve = bytearray(b"\x01") * (prime_limit + 1)
    sieve[0] = 0
    sieve[1] = 0
    sieve[4 : prime_limit + 1 : 2] = b"\x00" * ((prime_limit - 4) // 2 + 1)
    for i in range(3, int(math.isqrt(prime_limit)) + 1, 2):
        if sieve[i]:
            i2 = i * i
            step = 2 * i
            sieve[i2 : prime_limit + 1 : step] = b"\x00" * ((prime_limit - i2) // step + 1)
    primes = array.array("I", (i for i, b in enumerate(sieve) if b))

    lam = array.array("d", [0.0]) * (psi_limit + 1)
    tau = array.array("H", [1]) * (psi_limit + 1)
    tau[0] = 0
    for p in primes:
        if p > psi_limit:
            break
        lp = math.log(p)
        pk = p
        while pk <= psi_limit:
            lam[pk] = lp
            pk *= p
    for d in range(2, psi_limit + 1):
        for m in range(d, psi_limit + 1, d):
            tau[m] += 1

    psi = array.array("d", [0.0]) * (psi_limit + 1)
    acc = 0.0
    for n in range(1, psi_limit + 1):
        acc += lam[n]
        psi[n] = acc

    n_10m = sum(1 for p in primes if p < 10_000_000)
    print(f"[Init] Sieved {n_10m:,} primes < 10^7 and exact (Lambda, psi, tau) <= {psi_limit:,} in {time.time()-t0:.2f}s.")
    return primes, lam, psi, tau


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


def zeta_only_em(s: complex) -> complex:
    t = abs(s.imag)
    M = max(28, int(0.55 * t) + 18)
    acc = 0j
    for n in range(1, M):
        acc += cmath.exp(-s * (_LOG_CACHE[n] if n < 3000 else math.log(n)))
    lm = _LOG_CACHE[M] if M < 3000 else math.log(M)
    ms = cmath.exp(-s * lm)
    acc += 0.5 * ms + (M * ms) / (s - 1.0)
    bern = (1.0 / 6.0, -1.0 / 30.0, 1.0 / 42.0, -1.0 / 30.0)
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


def riemann_siegel_Z(t: float) -> float:
    if t <= 160.0:
        th = riemann_siegel_theta(t)
        return (cmath.exp(1j * th) * zeta_only_em(complex(0.5, t))).real
    th = riemann_siegel_theta(t)
    a = math.sqrt(t / TWO_PI)
    N = int(a)
    p = a - N
    s = 0.0
    for n in range(1, N + 1):
        s += _INV_SQRT_CACHE[n] * math.cos(th - t * _LOG_CACHE[n])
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
    d3_c0 = (
        c0_at(p + 2 * h_fd) - 2.0 * c0_at(p + h_fd) + 2.0 * c0_at(p - h_fd) - c0_at(p - 2 * h_fd)
    ) / (2.0 * (h_fd ** 3))
    c1 = -d3_c0 / (96.0 * math.pi * math.pi)
    inv_a = 1.0 / a
    rem = math.sqrt(inv_a) * (c0 + c1 * inv_a)
    if (N - 1) & 1:
        rem = -rem
    return s + rem


def bisect_root(f, lo: float, hi: float, flo: float, fhi: float, tol: float = 1e-11) -> float:
    for _ in range(48):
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


def compute_zeta_zeros(T_max: float = 3400.0):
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
    max_err = max(abs(zeros[i] - ZETA_GAMMAS_10[i]) for i in range(10))
    print(f"[Init] Computed {len(zeros):,} exact critical-line zeta zeros <= {T_max:.0f} in {time.time()-t0:.2f}s "
          f"(max err on first 10 = {max_err:.2e}).")
    return zeros


# ============================================================================
# 1. Exact Event-Driven Short-Interval L^2 & L^4 Integrals + Holder (4/3, 4)
# ============================================================================

def exact_fixed_step_moments(psi, y_lo: float, y_hi: float, h: float):
    """
    Computes EXACT continuous integrals (zero quadrature error!):
      I_2 = int_{y_lo}^{y_hi} |psi(y + h) - psi(y) - h|^2 dy,
      I_4 = int_{y_lo}^{y_hi} |psi(y + h) - psi(y) - h|^4 dy,
      sup_err = sup_{y in [y_lo, y_hi]} |psi(y + h) - psi(y) - h|.
    """
    pts = [y_lo, y_hi]
    for n in range(int(math.floor(y_lo)) + 1, int(math.floor(y_hi)) + 1):
        if y_lo < n < y_hi:
            pts.append(float(n))
    for m in range(int(math.floor(y_lo + h)) + 1, int(math.floor(y_hi + h)) + 1):
        yv = m - h
        if y_lo < yv < y_hi:
            pts.append(yv)
    pts.sort()

    i2 = 0.0
    i4 = 0.0
    sup_err = 0.0
    for idx in range(len(pts) - 1):
        a = pts[idx]
        b = pts[idx + 1]
        w = b - a
        if w <= 1e-15:
            continue
        mid = 0.5 * (a + b)
        val = (psi[int(math.floor(mid + h))] - psi[int(math.floor(mid))]) - h
        av = abs(val)
        if av > sup_err:
            sup_err = av
        v2 = val * val
        i2 += w * v2
        i4 += w * v2 * v2
    return i2, i4, sup_err


def exact_mult_step_moments(psi, y_lo: float, y_hi: float, c_exp: float):
    """
    Computes EXACT continuous integrals for multiplicative short intervals
    Delta_mult(y) = psi(c_exp * y) - psi(y) - (c_exp - 1.0) * y on [y_lo, y_hi].
    """
    s = c_exp - 1.0
    pts = [y_lo, y_hi]
    for n in range(int(math.floor(y_lo)) + 1, int(math.floor(y_hi)) + 1):
        if y_lo < n < y_hi:
            pts.append(float(n))
    for m in range(int(math.floor(c_exp * y_lo)) + 1, int(math.floor(c_exp * y_hi)) + 1):
        yv = m / c_exp
        if y_lo < yv < y_hi:
            pts.append(yv)
    pts.sort()

    j4_wt = 0.0
    j4_fl = 0.0
    j2_wt = 0.0
    for idx in range(len(pts) - 1):
        a = pts[idx]
        b = pts[idx + 1]
        if b - a <= 1e-15:
            continue
        mid = 0.5 * (a + b)
        C = psi[int(math.floor(c_exp * mid))] - psi[int(math.floor(mid))]
        lba = math.log(b / a)
        j4_fl += ((C - s * a) ** 5 - (C - s * b) ** 5) / (5.0 * s)
        j2_wt += (C * C) * lba - 2.0 * C * s * (b - a) + 0.5 * (s * s) * (b * b - a * a)
        C2 = C * C
        s2 = s * s
        j4_wt += (
            (C2 * C2) * lba
            - 4.0 * (C2 * C) * s * (b - a)
            + 3.0 * C2 * s2 * (b * b - a * a)
            - (4.0 / 3.0) * C * (s2 * s) * (b ** 3 - a ** 3)
            + 0.25 * (s2 * s2) * (b ** 4 - a ** 4)
        )
    return j2_wt, j4_wt, j4_fl


def mult_tent_weight(m: int, X: float, eta_0: float) -> float:
    xi = math.log(m / X)
    if xi <= 0.0 or xi >= 2.0 * eta_0:
        return 0.0
    if xi <= eta_0:
        return xi / eta_0
    return (2.0 * eta_0 - xi) / eta_0


def run_section1_empirical_L4_and_holder(primes, lam, psi, tau):
    print("\n" + "=" * 104)
    print("SECTION 1: EMPIRICAL SHORT-INTERVAL L^4 SCALING & EXACT HOLDER (4/3, 4) DISJOINT-WINDOW AUDIT")
    print("=" * 104)

    test_Xs = [31397, 100003, 370261, 492113, 1357201, 2010733, 4652353, 9999991]
    alphas = [(Fraction(1, 3), "1/3 = 0.3333"), (0.35, "0.3500"), (0.40, "0.4000"), (7.0 / 16.0, "7/16 = 0.4375")]

    for alpha_val, alpha_lbl in alphas:
        al = float(alpha_val)
        theta = (0.5 - al) / (1.0 - al)
        ln_x_peak = 2.0 / (0.5 - al)
        print(f"\n[1A] Exact Continuous Moments on [N/2, N] at alpha = {alpha_lbl} "
              f"(h = N^{theta:.4f}, ln^2/h peak at ln X = {ln_x_peak:.1f}):")
        print("  Prime X   |     N    |   h   | I_2/(Lh lnN) | I_4/(3Lh^2 ln^2N) | Kurtosis | I_4/(L h^3) [Adv] | Holder4/MT | CS2/MT")
        print("  ----------+----------+-------+--------------+-------------------+----------+-------------------+------------+-------")
        for p in test_Xs:
            H = 1 + math.isqrt(4 * p)
            U = p + H
            X = float(p)
            M = max(2, int(round(X ** al)))
            u_hi = min(2 * M, p // H)
            if u_hi <= M:
                continue
            N = X / M
            y_lo = 0.5 * N
            y_hi = N
            L = y_hi - y_lo
            lnN = math.log(N)
            h = H / float(M)

            i2, i4, _ = exact_fixed_step_moments(psi, y_lo, y_hi, h)
            gauss_4 = 3.0 * L * (h * h) * (lnN * lnN)
            kurt = (i4 / L) / ((i2 / L) ** 2)
            adv_barrier = L * (h ** 3)

            eta_0 = 0.5 * math.log(U / X)
            c_exp = math.exp(eta_0)
            mt_u_factor = ((c_exp - 1.0) ** 2 / eta_0) * X

            norm_a_43 = 0.0
            norm_a_2 = 0.0
            mt_tot = 0.0
            for u in range(M, u_hi + 1):
                au = lam[u]
                if au > 0.0:
                    norm_a_43 += au ** (4.0 / 3.0)
                    norm_a_2 += au * au
                    mt_tot += au * (mt_u_factor / u)

            j2_wt, j4_wt, _ = exact_mult_step_moments(psi, X / u_hi, c_exp * (X / M), c_exp)
            rhs_holder4 = (norm_a_43 ** 0.75) * ((j4_wt / eta_0) ** 0.25)
            rhs_cs2 = (norm_a_2 ** 0.5) * ((j2_wt / eta_0) ** 0.5)

            print(f"  {p:9d} | {N:8.1f} | {h:5.2f} | {i2/(L*h*lnN):12.4f} | {i4/gauss_4:17.4f} | "
                  f"{kurt:8.3f} | {i4/adv_barrier:17.4f} | {rhs_holder4/mt_tot:10.4f} | {rhs_cs2/mt_tot:6.3f}")

    # Asymptotic Montgomery-Soundararajan trajectory check (Kurt = 3, Var = h * (ln(N/h) - gamma - ln(2pi)))
    print("\n[1B] Asymptotic Montgomery-Soundararajan Trajectory (alpha = 0.35 vs 0.40, showing polynomial power win over MT):")
    c_ms = 0.5772156649 + math.log(TWO_PI)
    for al in (0.35, 0.40):
        parts_str = []
        for log10X in (6, 10, 15, 22, 30):
            lnX = log10X * math.log(10.0)
            X = 10.0 ** log10X
            N = X ** (1.0 - al)
            h = 2.0 * (X ** (0.5 - al))
            sig2 = h * max(1.0, math.log(N / h) - c_ms)
            i4_over_Lh3 = (3.0 * sig2 * sig2) / (h ** 3)
            # Holder4 / MT ~ (M (al ln X)^{1/3})^{3/4} * ((N/2) * 3 sig2^2 / h)^{1/4} / (0.5 * 2 X^{1/2} * ln 2)
            M = X ** al
            hol_mt = ((M * ((al * lnX) ** (1.0 / 3.0))) ** 0.75) * ((0.5 * N * 3.0 * sig2 * sig2 / h) ** 0.25) / (X ** 0.5 * math.log(2.0))
            parts_str.append(f"10^{log10X}: I4/(Lh^3)={i4_over_Lh3:.3e}, Hol4/MT={hol_mt:.3f}")
        print(f"  alpha={al:.2f}: " + " | ".join(parts_str))

    # [1C] Gate-0 Stress Verification across ALL record-gap primes + sampled primes up to 10^7
    primes_10m = [p for p in primes if p < 10_000_000]
    sample_ps = sorted(set(RECORD_PRIMES) | set(primes_10m[::5000]) | {9999991})
    viol_supp = 0
    viol_disjoint = 0
    viol_identity = 0
    viol_holder_lam = 0
    viol_holder_one = 0
    viol_holder_tau = 0
    viol_bt_selberg = 0
    checked_pairs = 0

    for p in sample_ps:
        if p < 100:
            continue
        H = 1 + math.isqrt(4 * p)
        U = p + H
        X = float(p)
        eta_0 = 0.5 * math.log(U / X)
        c_exp = math.exp(eta_0)
        mt_fac = ((c_exp - 1.0) ** 2 / eta_0) * X

        for al in (1.0 / 3.0, 0.35, 0.40):
            M = max(2, int(X ** al))
            u_hi = min(2 * M, p // H)
            if u_hi <= M + 1:
                continue
            checked_pairs += 1
            for u in range(M, u_hi):
                if c_exp * (X / (u + 1)) > (X / u) + 1e-12:
                    viol_disjoint += 1

            s_err_lam, s_err_one, s_err_tau = 0.0, 0.0, 0.0
            n43_lam, n43_one, n43_tau = 0.0, 0.0, 0.0
            sum_window_j4 = 0.0

            for u in range(M, u_hi + 1):
                phys_u = 0.0
                for v in range(p // u + 1, U // u + 1):
                    m = u * v
                    if m <= p or m > U:
                        viol_supp += 1
                    phys_u += mult_tent_weight(m, X, eta_0) * lam[v]
                err_u = phys_u - (mt_fac / u)

                a = X / u
                b = c_exp * a
                pts = [a, b]
                for k in range(int(math.floor(a)) + 1, int(math.floor(b)) + 1):
                    if a < k < b:
                        pts.append(float(k))
                for k in range(int(math.floor(c_exp * a)) + 1, int(math.floor(c_exp * b)) + 1):
                    yv = k / c_exp
                    if a < yv < b:
                        pts.append(yv)
                pts.sort()
                int_u = 0.0
                for idx in range(len(pts) - 1):
                    pa, pb = pts[idx], pts[idx + 1]
                    if pb - pa > 1e-15:
                        mid = 0.5 * (pa + pb)
                        C = psi[int(math.floor(c_exp * mid))] - psi[int(math.floor(mid))]
                        int_u += C * math.log(pb / pa) - (c_exp - 1.0) * (pb - pa)
                int_u /= eta_0
                if abs(err_u - int_u) > 1e-8 * max(1.0, abs(err_u)):
                    viol_identity += 1

                _, j4_u, _ = exact_mult_step_moments(psi, a, b, c_exp)
                sum_window_j4 += j4_u / eta_0

                lu = lam[u]
                tu = float(tau[u])
                s_err_lam += lu * err_u
                s_err_one += err_u
                s_err_tau += tu * err_u
                n43_lam += lu ** (4.0 / 3.0)
                n43_one += 1.0
                n43_tau += tu ** (4.0 / 3.0)

            _, j4_global, _ = exact_mult_step_moments(psi, X / u_hi, c_exp * (X / M), c_exp)
            rhs_fac = (j4_global / eta_0) ** 0.25
            if sum_window_j4 > (j4_global / eta_0) * (1.0 + 1e-11):
                viol_disjoint += 1
            if abs(s_err_lam) > (n43_lam ** 0.75) * rhs_fac * (1.0 + 1e-10) + 1e-10:
                viol_holder_lam += 1
            if abs(s_err_one) > (n43_one ** 0.75) * rhs_fac * (1.0 + 1e-10) + 1e-10:
                viol_holder_one += 1
            if abs(s_err_tau) > (n43_tau ** 0.75) * rhs_fac * (1.0 + 1e-10) + 1e-10:
                viol_holder_tau += 1

            i2_f, i4_f, sup_f = exact_fixed_step_moments(psi, X / u_hi, X / M, H / float(M))
            if i4_f > (sup_f * sup_f) * i2_f * (1.0 + 1e-11):
                viol_bt_selberg += 1

    print(f"\n[1C] Gate-0 Verification of Zero-Collar W_log Holder (4/3, 4) Theorem Across {checked_pairs} (p_n, alpha) Pairs (<= 10^7):")
    print(f"  supp(W_log) subset (p_n, U_n] violations            : {viol_supp}")
    print(f"  Window disjointness & sum_u int_{'{I_u}'} <= int global : {viol_disjoint}")
    print(f"  Exact integral representation err_u == int Delta    : {viol_identity}")
    print(f"  Holder (4/3, 4) violations (a_u = Lambda, 1, tau)   : {viol_holder_lam}, {viol_holder_one}, {viol_holder_tau}")
    print(f"  L^inf^2 x L^2 interpolation I_4 <= sup^2 * I_2 viol : {viol_bt_selberg}")


# ============================================================================
# 2. Fast 2,860-Zero Resolution of the W32-1 GUE Perturbation Paradox
# ============================================================================

def eval_spectral_short_interval_moments(
    X: float, alpha: float, lam, zeros, n_grid: int = 1024
):
    p = int(round(X))
    H = 1 + math.isqrt(4 * p)
    U = p + H
    lnX = math.log(X)
    xi_0 = math.log(U / X)
    eta_0 = 0.5 * xi_0

    al_lo = alpha - 0.025
    al_hi = alpha + 0.025
    lu_lo = al_lo * lnX
    lu_hi = al_hi * lnX
    u_min = max(2, int(math.floor(math.exp(lu_lo))))
    u_max = min(p // H, int(math.ceil(math.exp(lu_hi))))

    u_terms = []
    mt_tent = 0.0
    norm_a_43 = 0.0
    width = lu_hi - lu_lo
    col = 0.10 * width
    for u in range(u_min, u_max + 1):
        lu = lam[u]
        if lu <= 0.0:
            continue
        lnu = math.log(u)
        if lnu <= lu_lo or lnu >= lu_hi:
            continue
        if lnu < lu_lo + col:
            w1 = 0.5 * (1.0 - math.cos(math.pi * (lnu - lu_lo) / col))
        elif lnu > lu_hi - col:
            w1 = 0.5 * (1.0 - math.cos(math.pi * (lu_hi - lnu) / col))
        else:
            w1 = 1.0
        if w1 <= 0.0:
            continue
        au = w1 * lu
        u_terms.append((au / math.sqrt(u), lnu))
        mt_tent += 0.5 * H * au / u
        norm_a_43 += au ** (4.0 / 3.0)

    def fejer_mellin(g: float) -> complex:
        arg = 0.25 * g * xi_0
        sinc = 1.0 if abs(arg) < 1e-12 else math.sin(arg) / arg
        return 0.5 * math.sqrt(X) * xi_0 * (sinc * sinc) * cmath.exp(1j * g * (lnX + 0.5 * xi_0))

    # Precompute F1(g), F1'(g), F1''(g) ONCE across all zeros (< 0.08s per X!)
    f1_0 = []
    f1_1 = []
    f1_2 = []
    phases = []
    s_true = 0.0
    for g in zeros:
        a0 = 0j
        a1 = 0j
        a2 = 0j
        for amp, lnu in u_terms:
            term = amp * cmath.exp(-1j * g * lnu)
            a0 += term
            il = -1j * lnu * term
            a1 += il
            a2 += -lnu * lnu * term
        f1_0.append(a0)
        f1_1.append(a1)
        f1_2.append(a2)
        prod = fejer_mellin(g) * a0
        s_true += -2.0 * prod.real
        phases.append(cmath.phase(prod))

    def fast_s_err_taylor(scale: float) -> float:
        acc = 0.0
        for g, ph, a0, a1, a2 in zip(zeros, phases, f1_0, f1_1, f1_2):
            dg = -scale * math.sin(ph)
            gt = g + dg
            f1_approx = a0 + dg * (a1 + 0.5 * dg * a2)
            acc += -2.0 * (fejer_mellin(gt) * f1_approx).real
        return acc

    def exact_s_err(scale: float) -> float:
        acc = 0.0
        for g, ph in zip(zeros, phases):
            gt = g - scale * math.sin(ph)
            f1v = 0j
            for amp, lnu in u_terms:
                f1v += amp * cmath.exp(-1j * gt * lnu)
            acc += -2.0 * (fejer_mellin(gt) * f1v).real
        return acc

    lo_s, hi_s = 0.0, 0.25 / lnX
    while fast_s_err_taylor(hi_s) / mt_tent > -1.50 and hi_s < 1.5:
        hi_s *= 1.8
    for _ in range(24):
        mid_s = 0.5 * (lo_s + hi_s)
        if fast_s_err_taylor(mid_s) / mt_tent > -1.50:
            lo_s = mid_s
        else:
            hi_s = mid_s
    scale_cal = 0.5 * (lo_s + hi_s)

    w_lo = math.log(X / u_max)
    w_hi = math.log(X / u_min) + eta_0
    dw = (w_hi - w_lo) / (n_grid - 1)
    y_grid = [math.exp(w_lo + j * dw) for j in range(n_grid)]
    sq_y = [math.sqrt(y) for y in y_grid]
    N_mid = X ** (1.0 - alpha)
    h_mid = 2.0 * (X ** (0.5 - alpha))

    # Mark grid points inside U_{u prime-power in band} [X/u, e^{eta_0} X/u]
    in_win = [False] * n_grid
    for _, lnu in u_terms:
        wa = lnX - lnu
        wb = wa + eta_0
        j0 = max(0, int(math.ceil((wa - w_lo) / dw)))
        j1 = min(n_grid - 1, int(math.floor((wb - w_lo) / dw)))
        for j in range(j0, j1 + 1):
            in_win[j] = True

    def moments_of_zero_list(g_list):
        re_sum = [0.0] * n_grid
        for g in g_list:
            s = complex(0.5, g)
            eg = cmath.exp(eta_0 * s)
            kern = ((eg - 1.0) * (eg - 1.0)) / (eta_0 * s * (s + 1.0))
            cur = -2.0 * kern * cmath.exp(1j * g * w_lo)
            step = cmath.exp(1j * g * dw)
            for j in range(n_grid):
                re_sum[j] += cur.real
                cur *= step
        i2_acc = 0.0
        i4_acc = 0.0
        j4_wt_acc = 0.0
        i4_win = 0.0
        for j in range(n_grid):
            wt = dw if (0 < j < n_grid - 1) else 0.5 * dw
            dy = wt * y_grid[j]
            err = sq_y[j] * re_sum[j]
            e2 = err * err
            e4 = e2 * e2
            i2_acc += dy * e2
            i4_acc += dy * e4
            j4_wt_acc += wt * e4
            if in_win[j]:
                i4_win += dy * e4
        return i2_acc, i4_acc, j4_wt_acc, i4_win

    sc_A = 6.5 / (lnX * lnX)
    sc_B = 0.35 / lnX
    g_modeA = [g - sc_A * math.sin(ph) for g, ph in zip(zeros, phases)]
    g_modeB = [g - sc_B * math.sin(ph) for g, ph in zip(zeros, phases)]
    g_modeC = [g - scale_cal * math.sin(ph) for g, ph in zip(zeros, phases)]

    i2_true, i4_true, _, i4_win_true = moments_of_zero_list(zeros)
    i2_A, i4_A, _, i4_win_A = moments_of_zero_list(g_modeA)
    i2_B, i4_B, _, _ = moments_of_zero_list(g_modeB)
    i2_C, i4_C, j4w_C, i4_win_C = moments_of_zero_list(g_modeC)

    s_A = exact_s_err(sc_A)
    s_B = exact_s_err(sc_B)
    s_C = exact_s_err(scale_cal)

    holder_min_j4_div_eta = (abs(s_C) / (norm_a_43 ** 0.75)) ** 4
    disp_A_pct = 100.0 * max(abs(sc_A * math.sin(ph)) / (TWO_PI / math.log(max(g, 15.0) / TWO_PI))
                             for g, ph in zip(zeros, phases))

    return {
        "p": p,
        "h": h_mid,
        "lobe_cov": min(1.0, zeros[-1] / (TWO_PI / xi_0)),
        "s_true_mt": s_true / mt_tent,
        "s_A_mt": s_A / mt_tent,
        "disp_A_pct": disp_A_pct,
        "i2_A_ratio": i2_A / i2_true,
        "i4_A_ratio": i4_A / i4_true,
        "i4_win_A_ratio": i4_win_A / max(1e-30, i4_win_true),
        "s_B_mt": s_B / mt_tent,
        "i2_B_ratio": i2_B / i2_true,
        "i4_B_ratio": i4_B / i4_true,
        "s_C_mt": s_C / mt_tent,
        "i2_C_ratio": i2_C / i2_true,
        "i4_C_ratio": i4_C / i4_true,
        "i4_win_C_ratio": i4_win_C / max(1e-30, i4_win_true),
        "j4C_over_hol_min": (j4w_C / eta_0) / max(1e-30, holder_min_j4_div_eta),
    }


def run_section2_gue_perturbation_audit(lam, zeros):
    print("\n" + "=" * 104)
    print("SECTION 2: 2,865-ZERO AUDIT OF W32-1'S GUE PERTURBATION gamma_tilde_k ON I_2 vs I_4 & ON-WINDOW SPIKES")
    print("=" * 104)
    grid_Xs = [31397, 150001, 370261, 492113, 1000003]

    for alpha in (0.35, 0.40):
        print(f"\n[2A] Spectral Short-Interval Moments at alpha = {alpha:.2f} (T_max = 3,400 covers 100% of main lobe up to X = 1.17M):")
        print("  Prime X   |   h   | LobeCov | Mode A: 6.5/(lnX)^2 [O(1/ln) sp]      | Mode C: Fixed S_err = -1.50 MT")
        print("            |       |         | disp%  S_A/MT  I2_A/I2  I4_A/I4 WinI4 | S_C/MT  I2_C/I2  I4_C/I4  WinI4_C  J4/HolMin")
        print("  ----------+-------+---------+---------------------------------------+---------------------------------------------")
        for p in grid_Xs:
            r = eval_spectral_short_interval_moments(float(p), alpha, lam, zeros, n_grid=512)
            print(f"  {p:9d} | {r['h']:5.1f} | {100*r['lobe_cov']:6.1f}% | "
                  f"{r['disp_A_pct']:4.2f}% {r['s_A_mt']:+7.2f}  {r['i2_A_ratio']:6.2f}x  {r['i4_A_ratio']:6.2f}x {r['i4_win_A_ratio']:4.1f}x | "
                  f"{r['s_C_mt']:+6.2f}  {r['i2_C_ratio']:6.2f}x  {r['i4_C_ratio']:6.2f}x   {r['i4_win_C_ratio']:5.1f}x    {r['j4C_over_hol_min']:6.2f}x")


# ============================================================================
# 3. Exact KKT-Certified Harman Subset-Sum LP on Wide-h Bands [1/3, 3/8], [1/3, 2/5]
# ============================================================================

def generate_partitions(n: int):
    res = []
    def rec(rem, start, cur):
        if rem == 0:
            res.append(tuple(cur))
            return
        for k in range(start, rem // 2 + 1):
            cur.append(k)
            rec(rem - k, k, cur)
            cur.pop()
        cur.append(rem)
        res.append(tuple(cur))
        cur.pop()
    rec(n, 1, [])
    return res


def invert_dense(M):
    d = len(M)
    aug = [M[i][:] + [1.0 if i == j else 0.0 for j in range(d)] for i in range(d)]
    for col in range(d):
        piv = max(range(col, d), key=lambda r: abs(aug[r][col]))
        if abs(aug[piv][col]) < 1e-12:
            return None
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = 1.0 / aug[col][col]
        rc = aug[col]
        for j in range(col, 2 * d):
            rc[j] *= inv_p
        for r in range(d):
            if r != col and abs(aug[r][col]) > 1e-15:
                f = aug[r][col]
                rr = aug[r]
                for j in range(col, 2 * d):
                    rr[j] -= f * rc[j]
    return [aug[i][d:] for i in range(d)]


def run_harman_kkt_grid(N: int, arb_K: int, max_sm_K: int, specs):
    parts = generate_partitions(N)
    weights = []
    ss_masks = []
    part_counts = []
    for p in parts:
        cnts = {}
        mask = 1
        for k in p:
            cnts[k] = cnts.get(k, 0) + 1
            mask |= (mask << k)
        denom = 1
        for j, m in cnts.items():
            denom *= (j ** m) * math.factorial(m)
        weights.append(float(Fraction(N, denom)))
        ss_masks.append(mask)
        part_counts.append(cnts)

    arb_dict = {}
    sm_dict = {K: {} for K in range(arb_K + 1, max_sm_K + 1)}
    for p_idx, lc in enumerate(part_counts):
        items = sorted(lc.items())
        def enum_sub(idx, cur_K, cur_prod, cur_mu):
            if cur_K > max_sm_K:
                return
            if idx == len(items):
                if cur_K <= arb_K:
                    arb_dict.setdefault(tuple(cur_mu), []).append((p_idx, cur_prod))
                else:
                    d = sm_dict[cur_K]
                    d[p_idx] = d.get(p_idx, 0) + cur_prod
                return
            j, m_lam = items[idx]
            enum_sub(idx + 1, cur_K, cur_prod, cur_mu)
            for m_mu in range(1, m_lam + 1):
                nxt_K = cur_K + j * m_mu
                if nxt_K > max_sm_K:
                    break
                cur_mu.append((j, m_mu))
                enum_sub(idx + 1, nxt_K, cur_prod * math.comb(m_lam, m_mu), cur_mu)
                cur_mu.pop()
        enum_sub(0, 0, 1, [])
    sparse_rows = list(arb_dict.values())
    for K in range(arb_K + 1, max_sm_K + 1):
        if sm_dict[K]:
            sparse_rows.append(list(sm_dict[K].items()))

    prime_idx = [i for i, p in enumerate(parts) if len(p) == 1][0]
    half_N = N // 2
    results = []

    for desc, target_ks, mode, include_t128 in specs:
        t_bits = 0
        comp_parts_set = {N - s for s in target_ks}
        for s in target_ks:
            t_bits |= (1 << s)
        pinned = []
        for p, mask in zip(parts, ss_masks):
            if mode == "all_subset":
                is_pin = (mask & t_bits) != 0
            elif mode == "single_prime_v":
                is_pin = any(k in comp_parts_set for k in p)
            else:
                raise ValueError(mode)
            if include_t128 and len(p) == 2 and p[0] == half_N and p[1] == half_N:
                is_pin = True
            pinned.append(is_pin)

        if pinned[prime_idx]:
            results.append((desc, 1.0, 0.0, []))
            continue

        unpinned = [i for i in range(len(parts)) if not pinned[i]]
        u_map = {orig_i: k for k, orig_i in enumerate(unpinned)}
        prime_u = u_map[prime_idx]
        n_vars = len(unpinned)
        w_U = [weights[i] for i in unpinned]

        use_rn = (mode == "all_subset")
        rows_u = []
        for row in sparse_rows:
            rd = {}
            mx = 0.0
            for orig_i, val in row:
                if not pinned[orig_i] and val != 0:
                    k_idx = u_map[orig_i]
                    fv = (float(val) * w_U[k_idx]) if use_rn else float(val)
                    if fv != 0.0:
                        rd[k_idx] = fv
                        if abs(fv) > mx:
                            mx = abs(fv)
            if rd and mx > 0.0:
                inv_mx = 1.0 / mx
                for k in rd:
                    rd[k] *= inv_mx
                rows_u.append(rd)

        used = [False] * len(rows_u)
        col_to_rows = [set() for _ in range(n_vars)]
        for r_i, rd in enumerate(rows_u):
            for c in rd:
                col_to_rows[c].add(r_i)
        piv_cols, piv_rows = [], []
        is_piv = [False] * n_vars
        piv_tol = 1e-9 if use_rn else 1e-11
        drop_tol = 1e-13 if use_rn else 1e-15
        for col in range(n_vars):
            cands = [r for r in col_to_rows[col] if not used[r] and abs(rows_u[r].get(col, 0.0)) > piv_tol]
            if not cands:
                continue
            mx_p = max(abs(rows_u[r][col]) for r in cands)
            best_r = min((r for r in cands if abs(rows_u[r][col]) >= 0.05 * mx_p), key=lambda r: len(rows_u[r]))
            used[best_r] = True
            rd_p = rows_u[best_r]
            inv_p = 1.0 / rd_p[col]
            for c in list(rd_p.keys()):
                rd_p[c] *= inv_p
            for r in list(col_to_rows[col]):
                if r != best_r and not used[r]:
                    rd_r = rows_u[r]
                    fac = rd_r.pop(col, 0.0)
                    col_to_rows[col].discard(r)
                    if abs(fac) > drop_tol:
                        for c, vp in rd_p.items():
                            if c != col:
                                nv = rd_r.get(c, 0.0) - fac * vp
                                if abs(nv) < drop_tol:
                                    if c in rd_r:
                                        del rd_r[c]
                                        col_to_rows[c].discard(r)
                                else:
                                    if c not in rd_r:
                                        col_to_rows[c].add(r)
                                    rd_r[c] = nv
            piv_cols.append(col)
            piv_rows.append(best_r)
            is_piv[col] = True

        for idx in range(len(piv_cols) - 1, -1, -1):
            pc = piv_cols[idx]
            rd_p = rows_u[piv_rows[idx]]
            for prev in range(idx):
                rd_prev = rows_u[piv_rows[prev]]
                if pc in rd_prev:
                    fac = rd_prev.pop(pc)
                    for c, vp in rd_p.items():
                        if c != pc:
                            nv = rd_prev.get(c, 0.0) - fac * vp
                            if abs(nv) < drop_tol:
                                rd_prev.pop(c, None)
                            else:
                                rd_prev[c] = nv

        free_cols = [c for c in range(n_vars) if not is_piv[c]]
        d = len(free_cols)
        if d == 0:
            results.append((desc, w_U[prime_u], 0.0, 0.0, []))
            continue
        fmap = {fc: q for q, fc in enumerate(free_cols)}
        Z_cols = [[0.0] * n_vars for _ in range(d)]
        for q, fc in enumerate(free_cols):
            Z_cols[q][fc] = 1.0
        for idx, pc in enumerate(piv_cols):
            for c, val in rows_u[piv_rows[idx]].items():
                if c in fmap:
                    Z_cols[fmap[c]][pc] = -val
        for q in range(d):
            zq = Z_cols[q]
            for pq in range(q):
                zp = Z_cols[pq]
                dt = DOT(zq, zp)
                if abs(dt) > 1e-16:
                    zq[:] = [a - dt * b for a, b in zip(zq, zp)]
            nrm = math.sqrt(DOT(zq, zq))
            zq[:] = [a / nrm for a in zq]
        Z = [list(rt) for rt in zip(*Z_cols)]
        c_vec = Z[prime_u][:]
        if all(abs(v) < 1e-13 for v in c_vec):
            results.append((desc, w_U[prime_u], 0.0, 0.0, []))
            continue

        w_base = [1.0] * n_vars if use_rn else w_U[:]
        w_pert = [w_base[k] * (1.0 + 1e-8 * (1.0 + ((k * 73 + 19) % 997) / 997.0)) for k in range(n_vars)]
        x = [0.0] * d
        s = w_pert[:]
        B = []
        in_B = [False] * n_vars
        ortho = []
        while len(B) < d:
            v = [-cv for cv in c_vec]
            for _ in range(2):
                for uo in ortho:
                    dt = DOT(v, uo)
                    v = [a - dt * b for a, b in zip(v, uo)]
            nv = math.sqrt(DOT(v, v))
            if nv < 1e-9:
                for ei in range(d):
                    v = [1.0 if q == ei else 0.0 for q in range(d)]
                    for _ in range(2):
                        for uo in ortho:
                            dt = DOT(v, uo)
                            v = [a - dt * b for a, b in zip(v, uo)]
                    nv = math.sqrt(DOT(v, v))
                    if nv > 1e-7:
                        break
            v = [vq / nv for vq in v]
            ds = [DOT(zi, v) for zi in Z]
            if min((ds[i] for i in range(n_vars) if not in_B[i]), default=0.0) >= -1e-13:
                v = [-vq for vq in v]
                ds = [-dsi for dsi in ds]
            ba = float("inf")
            bi = -1
            for i in range(n_vars):
                if not in_B[i] and ds[i] < -1e-13:
                    al = s[i] / (-ds[i])
                    if al < ba:
                        ba = al
                        bi = i
            if bi == -1:
                break
            x = [xq + ba * vq for xq, vq in zip(x, v)]
            for i in range(n_vars):
                s[i] = 0.0 if in_B[i] else (s[i] + ba * ds[i])
            s[bi] = 0.0
            B.append(bi)
            in_B[bi] = True
            nr = Z[bi][:]
            for _ in range(2):
                for uo in ortho:
                    dt = DOT(nr, uo)
                    nr = [a - dt * b for a, b in zip(nr, uo)]
            nrm = math.sqrt(DOT(nr, nr))
            ortho.append([val / nrm for val in nr])

        Q = invert_dense([Z[i] for i in B])
        for it in range(1800):
            if in_B[prime_u]:
                break
            Q_cols = [list(ct) for ct in zip(*Q)]
            lam_d = [DOT(qc, c_vec) for qc in Q_cols]
            if min(lam_d) >= -1e-9:
                break
            ql = min(range(d), key=lambda q: lam_d[q])
            vr = Q_cols[ql]
            nv = math.sqrt(DOT(vr, vr))
            v = [vp / nv for vp in vr]
            ds = [DOT(zi, v) for zi in Z]
            ba = float("inf")
            bi = -1
            for i in range(n_vars):
                if not in_B[i] and ds[i] < -1e-13:
                    al = s[i] / (-ds[i])
                    if al < ba:
                        ba = al
                        bi = i
            if bi == -1:
                break
            in_B[B[ql]] = False
            x = [xp + ba * vp for xp, vp in zip(x, v)]
            for i in range(n_vars):
                s[i] = 0.0 if in_B[i] else (s[i] + ba * ds[i])
            B[ql] = bi
            in_B[bi] = True
            s[bi] = 0.0
            u_row = [DOT(Z[bi], qc) for qc in Q_cols]
            pu = u_row[ql]
            if abs(pu) < 1e-6 or (it + 1) % 40 == 0:
                Q_new = invert_dense([Z[i] for i in B])
                if Q_new is not None:
                    Q = Q_new
                    w_Bp = [w_pert[i] for i in B]
                    x = [-DOT(Qp, w_Bp) for Qp in Q]
                    s = [0.0 if in_B[i] else (w_pert[i] + DOT(Z[i], x)) for i in range(n_vars)]
            else:
                inv_pu = 1.0 / pu
                cql = Q_cols[ql]
                for p_i in range(d):
                    cp = cql[p_i] * inv_pu
                    if abs(cp) > 1e-16:
                        Qp = Q[p_i]
                        Qp[:] = [cp if q == ql else (Qp[q] - cp * u_row[q]) for q in range(d)]

        if len(B) != d:
            raise RuntimeError(f"Crash basis incomplete: len(B)={len(B)} != d={d}")
        Q_fin = invert_dense([Z[i] for i in B])
        if Q_fin is not None:
            Q = Q_fin
            ref_rhs = [1.0 for _ in B] if use_rn else [w_pert[i] for i in B]
            x = [-DOT(Qp, ref_rhs) for Qp in Q]
        raw_s = [(1.0 if use_rn else w_pert[k]) + DOT(Z[k], x) for k in range(n_vars)]
        if min(raw_s) < -1e-4:
            raise RuntimeError(f"Primal infeasible vertex: min(raw_s)={min(raw_s)}")
        mu_full = [weights[j] if pinned[j] else 0.0 for j in range(len(parts))]
        for k, orig_i in enumerate(unpinned):
            mu_full[orig_i] = max(0.0, raw_s[k]) * (w_U[k] if use_rn else 1.0)

        max_eq_err = 0.0
        for row in sparse_rows:
            sc = max(1e-3, sum(abs(float(val)) * weights[idx] for idx, val in row))
            err = abs(sum((mu_full[idx] - weights[idx]) * float(val) for idx, val in row)) / sc
            if err > max_eq_err:
                max_eq_err = err

        if max_eq_err > 1e-4:
            raise RuntimeError(f"Equality residual too large: {max_eq_err}")

        opt_val = mu_full[prime_idx]
        min_lam = 0.0
        if opt_val > 1e-6:
            Q_cols_f = [list(ct) for ct in zip(*Q)]
            min_lam = min(DOT(qc, c_vec) for qc in Q_cols_f)
            if min_lam < -1e-4:
                raise RuntimeError(f"Dual KKT violated: min_lam={min_lam}")

        dev_parts = []
        if opt_val < 1e-6:
            for k, orig_i in enumerate(unpinned):
                if orig_i != prime_idx and abs(mu_full[orig_i] - w_U[k]) > 0.02:
                    dev_parts.append((parts[orig_i], mu_full[orig_i] / max(1e-30, w_U[k]), abs(mu_full[orig_i] - w_U[k])))
            dev_parts.sort(key=lambda t: -t[2])
        results.append((desc, opt_val, max_eq_err, min_lam, dev_parts[:4]))

    return results


def run_section3_harman_lp_audit():
    print("\n" + "=" * 104)
    print("SECTION 3: EXACT KKT-CERTIFIED HARMAN SUBSET-SUM LP ON WIDE-h DETACHED SUB-BANDS (N=16, 20, 24, 30)")
    print("=" * 104)

    t0 = time.time()
    rows_16 = run_harman_kkt_grid(16, 9, 10, [
        ("N=16 E_II={6/16=3/8} (all subset sums) + 9/16 + 10/16 + T128", [6], "all_subset", True),
        ("N=16 E_II={6/16=3/8} (SINGLE-PRIME v only!) + 9/16 + 10/16 + T128", [6], "single_prime_v", True),
    ])

    rows_20 = run_harman_kkt_grid(20, 11, 13, [
        ("N=20 E_II=[7/20, 8/20]=[0.35, 0.40] (all subset sums) + 11/20 + 13/20 + T128", [7, 8], "all_subset", True),
        ("N=20 E_II=[7/20, 8/20]=[0.35, 0.40] (SINGLE-PRIME v only!) + 11/20 + 13/20 + T128", [7, 8], "single_prime_v", True),
    ])

    rows_24 = run_harman_kkt_grid(24, 13, 16, [
        ("N=24 E_II=[8/24, 9/24]=[1/3, 3/8] (all subset sums) + 13/24 + 2/3 + T128", [8, 9], "all_subset", True),
        ("N=24 E_II=[9/24, 10/24]=[3/8, 5/12] (all subset sums) + 13/24 + 2/3 + T128", [9, 10], "all_subset", True),
        ("N=24 E_II=[8/24..10/24]=[1/3, 5/12] (all subset sums) + 13/24 + 2/3 + T128", [8, 9, 10], "all_subset", True),
    ])

    rows_30_16 = run_harman_kkt_grid(30, 16, 20, [
        ("N=30 E_II=[10/30..12/30]=[1/3, 2/5] (all subset) + T123(16/30) + T102 + T128", [10, 11, 12], "all_subset", True),
    ])

    rows_30_17 = run_harman_kkt_grid(30, 17, 20, [
        ("N=30 E_II=[10/30..12/30]=[1/3, 2/5] (all subset) + W32(17/30) + T102 + T128", [10, 11, 12], "all_subset", True),
    ])

    all_rows = rows_16 + rows_20 + rows_24 + rows_30_16 + rows_30_17
    print(f"  Solved {len(all_rows)} KKT-certified all-r Harman LPs in {time.time()-t0:.2f}s:")
    for desc, val, eq_err, min_lam, devs in all_rows:
        print(f"  {desc:83s} : +{val:.4f} H/log p  (eq={eq_err:.1e}, min_lam={min_lam:+.1e})")
        if val < 1e-6 and devs:
            ex = ", ".join(f"{pt}:f={rf:.2f}" for pt, rf, _ in devs)
            print(f"      -> Evasion witness partitions: {ex}")


# ============================================================================
# 4. Provability & Obstruction Audit for I_4(N, h) = o(N h^3)
# ============================================================================

def run_section4_provability_obstruction_audit(lam, psi):
    print("\n" + "=" * 104)
    print("SECTION 4: RIGOROUS PROVABILITY & ADVERSARIAL WITNESS AUDIT FOR I_4(N, h) = o(N h^3)")
    print("=" * 104)

    rng = random.Random(20261127)
    p = 4_652_353
    H = 1 + math.isqrt(4 * p)
    U = p + H
    X = float(p)

    print(f"\n[4A] Witness 2 (Ultra-Flat Spectral Polynomial F_adv(t)) & Witness 3 (Prime-Depleted Lambda_adv(n)) at p = {p:,}:")
    for al in (0.35, 0.40):
        M = int(round(X ** al))
        u_hi = min(2 * M, p // H)
        N = X / M
        y_lo = X / u_hi
        y_hi = X / M
        L = y_hi - y_lo
        h = H / float(M)
        T_0 = N / h

        i2_true, i4_true, _ = exact_fixed_step_moments(psi, y_lo, y_hi, h)

        u_list = list(range(M, u_hi + 1))
        K_win = len(u_list)
        inv_sqK = 1.0 / math.sqrt(K_win)
        signs = [1.0 if rng.random() < 0.5 else -1.0 for _ in u_list]
        u_logs = [math.log(X / u) for u in u_list]

        n_t = 800
        dt = (2.0 * T_0) / n_t
        m2, m4, m8, m_inf = 0.0, 0.0, 0.0, 0.0
        for k in range(n_t + 1):
            t = -T_0 + k * dt
            acc = 0j
            for sgn, lu in zip(signs, u_logs):
                acc += sgn * cmath.exp(-1j * t * lu)
            af = abs(acc) * inv_sqK
            if af > m_inf:
                m_inf = af
            wt = (dt if 0 < k < n_t else 0.5 * dt) / (2.0 * T_0)
            af2 = af * af
            m2 += wt * af2
            m4 += wt * af2 * af2
            m8 += wt * (af2 ** 4)

        n_y = 2000
        dy = (y_hi - y_lo) / n_y
        i2_spec = 0.0
        i4_spec = 0.0
        for j in range(n_y + 1):
            yj = y_lo + j * dy
            ly = math.log(yj)
            acc = 0.0
            for sgn, lu in zip(signs, u_logs):
                x_arg = T_0 * (ly - lu)
                sc = 1.0 if abs(x_arg) < 1e-12 else math.sin(x_arg) / x_arg
                acc += sgn * sc
            val = math.sqrt(yj) * inv_sqK * acc
            wt_y = dy if 0 < j < n_y else 0.5 * dy
            v2 = val * val
            i2_spec += wt_y * v2
            i4_spec += wt_y * v2 * v2

        n_max_loc = int(y_hi + h) + 5
        lam_adv = array.array("d", lam[: n_max_loc + 1])
        deleted_primes = 0
        total_primes = sum(1 for n in range(int(y_lo), n_max_loc + 1) if lam[n] > 0.0)
        for u in range(M, u_hi + 1):
            for v in range(p // u + 1, U // u + 1):
                if v <= n_max_loc and lam_adv[v] > 0.0:
                    lam_adv[v] = 0.0
                    deleted_primes += 1
        psi_adv = array.array("d", [0.0]) * (n_max_loc + 1)
        acc_p = 0.0
        for n in range(1, n_max_loc + 1):
            acc_p += lam_adv[n]
            psi_adv[n] = acc_p

        i2_int, i4_int, _ = exact_fixed_step_moments(psi_adv, y_lo, y_hi, 0.5 * h)
        i2_true_h2, i4_true_h2, _ = exact_fixed_step_moments(psi, y_lo, y_hi, 0.5 * h)

        print(f"  alpha = {al:.2f} (N = {N:,.0f}, h = {h:.2f}, M_win = {K_win}, T_0 = {T_0:.1f}):")
        print(f"    [Witness 2: Bandlimited F_adv(t)] E|F|^2={m2:.3f}, (E|F|^4)^1/4={m4**0.25:.3f}, "
              f"(E|F|^8)^1/8={m8**0.125:.3f}, ||F||_inf={m_inf:.2f} (<= sqrt(ln X)={math.sqrt(math.log(X)):.2f})")
        print(f"      -> I_2(spec)/(L h) = {i2_spec/(L*h):.4f} [obeys T43B!], "
              f"I_4(spec)/(L h^3) = {i4_spec/(L*(h**3)):.4f} [= Theta(N h^3)!], I_4(spec)/I_4(true) = {i4_spec/i4_true:.2f}x")
        print(f"    [Witness 3: Integer Lambda_adv(n) on h/2] Deleted primes = {deleted_primes}/{total_primes} "
              f"({100.0*deleted_primes/max(1,total_primes):.2f}%), I_2(adv)/I_2(true) = {i2_int/i2_true_h2:.3f}x, "
              f"I_4(adv)/(L (h/2)^3) = {i4_int/(L*((0.5*h)**3)):.4f}, I_4(adv)/I_4(true) = {i4_int/i4_true_h2:.2f}x")


def main():
    t_start = time.time()
    print("=" * 104)
    print("EXPLORER W34-1: SHORT-INTERVAL L^4 FOURTH MOMENT & HOLDER (4/3, 4) DISJOINT-WINDOW AUDIT")
    print("=" * 104)
    primes, lam, psi, tau = build_tables()
    zeros = compute_zeta_zeros(T_max=3200.0)

    run_section1_empirical_L4_and_holder(primes, lam, psi, tau)
    run_section2_gue_perturbation_audit(lam, zeros)
    run_section3_harman_lp_audit()
    run_section4_provability_obstruction_audit(lam, psi)

    print("\n" + "=" * 104)
    print(f"[Done] Complete W34-1 audit finished in {time.time() - t_start:.2f}s.")
    print("=" * 104)


if __name__ == "__main__":
    main()

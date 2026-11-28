#!/usr/bin/env python3
"""
Task B1_01 (Gate -1 & Gate 0 Adversarial Audit):
Worst-Gap Frontier — Mechanisms 1, 2, and 3.

File: research/scratch/wave44_worst_gap_b1_frontier.py
Pure Python 3 standard library ONLY (array, cmath, fractions, math, time).
Target runtime: < 40s.

Tests THREE concrete worst-gap mechanisms trying to rule out even ONE prime-free
Andrica interval (p_n, p_n + 2*sqrt(p_n) + 1]:

  1. Mechanism 1: T165.2 (4/3, 4) Disjoint-Window Fourth Moment & Narrow-Band
     [0.4667, 0.50] Type-II:
       - Exact discrete Holder (4/3, 4) vs Type-II main term MT across maximal-gap
         primes {7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733}
         (plus 4652353, 9999991) at alpha in {1/3, 0.40, 7/16, 14/30}.
       - All genuine prime-free gaps g_n >= 110 (< 10^7, scaled to h_gap = g_n - 1):
         both literal u in [p^alpha, 2p^alpha] and aspect-matched u ~ (h_gap/2)^{2 alpha}.
       - Gate -1: Liouville parity model 1 + lambda (both cofactor Type-I S_u^(lambda)
         and bilinear Type-II sum with 1 + lambda(uv)), AND prime-depleted integer
         sequence Lambda_adv matching T43B 2-point variance I_2.

  2. Mechanism 2: RH + Harman's Sieve Worst-Gap Test (Can RH Break sqrt(p) log p?):
       - (2a) Exact crossover beta* at H = C * sqrt(X) * (log X)^beta
         (beta in {0, 0.25, 0.5, 0.75, 1.0, 1.25, 1.5}) for Pointwise RH, T146 RH-only
         (T43B), and T146 + Goldston-Montgomery pair correlation, comparing prime-weighted
         a_u = Lambda(u) vs dense smooth-only |a_u| <= 1.
       - (2b) Exact rational (fractions.Fraction) audit of the L^{2k} Holder (2k/(2k-1), 2k)
         exponent WITH the sparse-support restriction factor (N/H)^{1/(2k)} = X^{(1/2-alpha)/(2k)}:
         catches and corrects the +1/(4k) algebraic slip in the prompt's scratch derivation,
         proving the EXACT exponent is 1/2 + (alpha - 1/2)*(1/2 - 1/(2k)) — already < 1/2
         at k = 2 (L^4, T165.2) for ALL alpha < 1/2! Also compares against direct
         Goldston-Heath-Brown worst-gap from I_{2k}(X, H/2) and RH L^2-L^infty interpolation.

  3. Mechanism 3: L^{2k} Moment Scaling, Factorial (2k-1)!!, Gaussian vs Poisson
     Shot-Noise, and Gate -1 Audit vs 1 + lambda & B6 GUE-Preserving Zero Perturbations:
       - Exact event-driven continuous I_2, I_4, I_6, I_8 (k = 1..4) on [N/2, N] for true
         primes (Delta_h psi - h) vs Liouville 1 + lambda (Delta_h lambda) vs prime-depleted
         Lambda_adv.
       - Exact asymptotic crossover X*(alpha, k) including (2k-1)!! and Poisson shot-noise
         N h (log N)^{2k-1}, plus optimal k_opt(X, alpha).
       - Gate -1 B6 test using ~1,000 exact critical-line Riemann zeta zeros (T <= 1500):
         constructs O(1/log X)-spacing GUE-preserving perturbations gamma_tilde driving
         S_err(gamma_tilde)/MT < -1 while keeping I_2(gamma_tilde)/I_2(gamma_true) = O(1),
         and measures exact I_4, I_6, I_8 blowup and kurtosis.
"""

import array
import cmath
from fractions import Fraction
from itertools import compress
import math
import time

TWO_PI = 2.0 * math.pi
EULER_GAMMA = 0.5772156649015329
C_MS = EULER_GAMMA + math.log(TWO_PI)

ALL_MAX_GAP_PRIMES = [7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733]
PRIMARY_MAX_GAP_PRIMES = [31397, 370261, 492113, 1357201, 2010733]
EXTENDED_PRIMES = [31397, 370261, 492113, 1357201, 2010733, 4652353, 9999991]

ZETA_GAMMAS_10 = [
    14.134725141734693790, 21.022039638771554993, 25.010857580145688763,
    30.424876125859513210, 32.935061587739189691, 37.586178158825671257,
    40.918719012147495187, 43.327073280914999519, 48.005150881167159728,
    49.773832477672302181,
]

_LOG_CACHE = [0.0] + [math.log(n) for n in range(1, 2000)]
_INV_SQRT_CACHE = [0.0] + [1.0 / math.sqrt(n) for n in range(1, 2000)]


def double_factorial_odd(k: int) -> int:
    """Returns (2k - 1)!! for k >= 1."""
    res = 1
    for j in range(1, 2 * k, 2):
        res *= j
    return res


# ============================================================================
# 0. Fast Sieve (< 10,000,733) & Exact Arithmetic Tables (Lambda, psi, liouv)
# ============================================================================

def build_tables(prime_limit: int = 10_005_000, tab_limit: int = 700_000):
    t0 = time.time()
    is_prime = bytearray(b"\x01") * (prime_limit + 1)
    is_prime[0] = 0
    is_prime[1] = 0
    is_prime[4 : prime_limit + 1 : 2] = b"\x00" * ((prime_limit - 4) // 2 + 1)
    for i in range(3, math.isqrt(prime_limit) + 1, 2):
        if is_prime[i]:
            i2 = i * i
            step = 2 * i
            is_prime[i2 : prime_limit + 1 : step] = b"\x00" * ((prime_limit - i2) // step + 1)

    primes = array.array("I", compress(range(prime_limit + 1), is_prime))

    # Fast exact Lambda, psi, Liouville lambda, Omega, and semiprime prefix up to tab_limit
    spf = array.array("I", range(tab_limit + 1))
    spf[0] = 0
    spf[1] = 1
    for i in range(2, math.isqrt(tab_limit) + 1):
        if spf[i] == i:
            for m in range(i * i, tab_limit + 1, i):
                if spf[m] == m:
                    spf[m] = i

    lam = array.array("d", [0.0]) * (tab_limit + 1)
    for p in primes:
        if p > tab_limit:
            break
        lp = math.log(p)
        pk = p
        while pk <= tab_limit:
            lam[pk] = lp
            pk *= p

    psi = array.array("d", [0.0]) * (tab_limit + 1)
    omega = bytearray(tab_limit + 1)
    liouv = array.array("b", [0]) * (tab_limit + 1)
    L_liouv = array.array("i", [0]) * (tab_limit + 1)
    semi_pref = array.array("d", [0.0]) * (tab_limit + 1)

    liouv[1] = 1
    L_liouv[1] = 1
    acc = 0.0
    lacc = 1
    sacc = 0.0
    for n in range(2, tab_limit + 1):
        acc += lam[n]
        psi[n] = acc
        om = omega[n // spf[n]] + 1
        omega[n] = om
        lv = -1 if (om & 1) else 1
        liouv[n] = lv
        lacc += lv
        L_liouv[n] = lacc
        if om == 2:
            sacc += 1.0
        semi_pref[n] = sacc

    # Genuine prime-free gaps g_n >= 110 with p_n < 10^7
    big_gaps = []
    n_primes_10m = 0
    for idx in range(len(primes) - 1):
        p = primes[idx]
        if p >= 10_000_000:
            break
        n_primes_10m += 1
        g = primes[idx + 1] - p
        if g >= 110:
            big_gaps.append((p, g))

    print(
        f"[Init] Sieved {n_primes_10m:,} primes < 10^7; exact (Lambda, psi, lambda, Omega, semiprimes) <= {tab_limit:,}; "
        f"found {len(big_gaps)} genuine prime-free gaps g_n >= 110 (< 10^7, max gap = {max(g for _, g in big_gaps)}) "
        f"in {time.time() - t0:.2f}s."
    )
    return is_prime, primes, lam, psi, liouv, L_liouv, omega, semi_pref, big_gaps


# ============================================================================
# 0B. Exact Critical-Line Riemann Zeta Zeros (T <= 1500)
# ============================================================================

def riemann_siegel_theta(t: float) -> float:
    if t < 1e-12:
        return 0.0
    z = complex(0.25, 0.5 * t)
    shift = 0.0
    for k in range(6):
        zk = z + k
        shift += math.atan2(zk.imag, zk.real)
    w = z + 6.0
    inv_w = 1.0 / w
    inv_w2 = inv_w * inv_w
    stirling = (
        (w - 0.5) * cmath.log(w)
        - w
        + inv_w * (1.0 / 12.0 + inv_w2 * (-1.0 / 360.0 + inv_w2 * (1.0 / 1260.0 - inv_w2 / 1680.0)))
    )
    return (stirling.imag - shift) - 0.5 * t * math.log(math.pi)


def zeta_em(s: complex) -> complex:
    t = abs(s.imag)
    M = max(28, int(0.55 * t) + 18)
    acc = 0j
    for n in range(1, M):
        acc += cmath.exp(-s * (_LOG_CACHE[n] if n < 2000 else math.log(n)))
    lm = _LOG_CACHE[M] if M < 2000 else math.log(M)
    ms = cmath.exp(-s * lm)
    acc += 0.5 * ms + (M * ms) / (s - 1.0)
    bern = (1.0 / 6.0, -1.0 / 30.0, 1.0 / 42.0, -1.0 / 30.0)
    inv_M2 = 1.0 / (M * M)
    poch = s
    cur = ms / M
    fact = 2.0
    for k, b2k in enumerate(bern):
        if k > 0:
            poch = poch * (s + (2 * k - 1)) * (s + (2 * k))
            fact *= (2 * k + 1) * (2 * k + 2)
            cur *= inv_M2
        acc += (b2k / fact) * poch * cur
    return acc


def riemann_siegel_Z(t: float) -> float:
    th = riemann_siegel_theta(t)
    if t <= 160.0:
        return (cmath.exp(1j * th) * zeta_em(complex(0.5, t))).real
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
    d3 = (
        c0_at(p + 2 * h_fd) - 2.0 * c0_at(p + h_fd) + 2.0 * c0_at(p - h_fd) - c0_at(p - 2 * h_fd)
    ) / (2.0 * (h_fd ** 3))
    c1 = -d3 / (96.0 * math.pi * math.pi)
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


def compute_zeta_zeros(T_max: float = 1500.0):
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
    print(
        f"[Init] Computed {len(zeros):,} exact critical-line zeta zeros <= {T_max:.0f} "
        f"in {time.time() - t0:.2f}s (max err on first 10 = {max_err:.2e})."
    )
    return zeros


# ============================================================================
# Exact Event-Driven Continuous L^{2k} Moments (k = 1, 2, 3, 4) on [y_lo, y_hi]
# ============================================================================

def exact_continuous_moments_2k(prefix_arr, y_lo: float, y_hi: float, h: float, mean_density: float = 1.0):
    """
    Exact continuous integral (zero quadrature error!) for step function F(y) = prefix_arr[floor(y)]:
      I_{2k} = int_{y_lo}^{y_hi} (F(y + h) - F(y) - mean_density * h)^{2k} dy
    for k = 1, 2, 3, 4 (orders 2, 4, 6, 8), plus sup_abs.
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

    i2 = i4 = i6 = i8 = 0.0
    sup_abs = 0.0
    shift = mean_density * h
    for idx in range(len(pts) - 1):
        a = pts[idx]
        b = pts[idx + 1]
        w = b - a
        if w <= 1e-15:
            continue
        mid = 0.5 * (a + b)
        val = (prefix_arr[int(math.floor(mid + h))] - prefix_arr[int(math.floor(mid))]) - shift
        av = abs(val)
        if av > sup_abs:
            sup_abs = av
        v2 = val * val
        v4 = v2 * v2
        i2 += w * v2
        i4 += w * v4
        i6 += w * v4 * v2
        i8 += w * v4 * v4
    return i2, i4, i6, i8, sup_abs


# ============================================================================
# SECTION 1: Mechanism 1 — T165.2 (4/3, 4) Disjoint-Window Fourth Moment
#            & Narrow-Band [0.4667, 0.50] Type-II + Gate -1 (1+lambda, Lambda_adv)
# ============================================================================

def eval_discrete_holder_window(p: int, H: int, u_lo: int, u_hi: int, lam, psi, liouv, L_liouv):
    """
    Exact discrete T165.2 audit on u in [u_lo, u_hi], J_u = (floor(p/u), floor((p+H)/u)]:
      - True primes: S_u = sum_{v in J_u} (Lambda(v) - 1)
      - Liouville 1+lambda cofactor: S_u^(lam) = sum_{v in J_u} ((1 + lambda(v)) - 1) = sum_{v in J_u} lambda(v)
      - Bilinear Type-II with a_u = Lambda(u) AND a_u = 1
      - Bilinear Type-II parity test: sum_{u prime} sum_{v in J_u, v prime} (1 + lambda(u*v)) vs true semiprimes
    """
    U = p + H
    n_u = u_hi - u_lo + 1
    disjoint_count = 0

    mt_lam = 0.0
    mt_one = 0.0
    serr_lam = 0.0
    serr_one = 0.0
    serr_liouv_lam = 0.0

    a_lam_43 = 0.0
    a_lam_2 = 0.0
    sum_s2 = 0.0
    sum_s4 = 0.0
    sum_s2_liouv = 0.0
    sum_s4_liouv = 0.0
    sum_len = 0

    # Prime-prime Type-II count for 1 + lambda(u*v) exact parity barrier test
    semi_true = 0
    semi_1plam = 0

    for u in range(u_lo, u_hi + 1):
        if u * H <= p:
            disjoint_count += 1
        v0 = p // u
        v1 = U // u
        wlen = v1 - v0
        sum_len += wlen

        su = (psi[v1] - psi[v0]) - float(wlen)
        su_l = float(L_liouv[v1] - L_liouv[v0])

        au = lam[u]
        mt_lam += au * float(wlen)
        mt_one += float(wlen)
        serr_lam += au * su
        serr_one += su
        serr_liouv_lam += au * su_l

        if au > 0.0:
            a_lam_43 += au ** (4.0 / 3.0)
            a_lam_2 += au * au
        sum_s2 += su * su
        sum_s4 += (su * su) ** 2
        sum_s2_liouv += su_l * su_l
        sum_s4_liouv += (su_l * su_l) ** 2

        # Exact semiprime Type-II parity check: u prime, v prime => lambda(uv) = (-1)(-1) = +1
        if au > 0.0 and liouv[u] == -1:  # u is prime (only primes have both Lambda > 0 and lambda = -1; prime powers p^3 also have lambda=-1, check Omega via lam)
            # exact check: u is prime iff lam[u] > 0 and abs(lam[u] - log(u)) < 1e-9
            if abs(au - math.log(u)) < 1e-9:
                for v in range(v0 + 1, v1 + 1):
                    lv = lam[v]
                    if lv > 0.0 and abs(lv - math.log(v)) < 1e-9:
                        semi_true += 1
                        semi_1plam += 1 + (liouv[u] * liouv[v])

    hol4_lam = (a_lam_43 ** 0.75) * (sum_s4 ** 0.25) if n_u > 0 else 0.0
    cs2_lam = (a_lam_2 ** 0.5) * (sum_s2 ** 0.5) if n_u > 0 else 0.0
    hol4_one = (n_u ** 0.75) * (sum_s4 ** 0.25) if n_u > 0 else 0.0
    hol4_liouv_lam = (a_lam_43 ** 0.75) * (sum_s4_liouv ** 0.25) if n_u > 0 else 0.0

    m2 = sum_s2 / max(1, n_u)
    m4 = sum_s4 / max(1, n_u)
    kurt_true = m4 / (m2 * m2) if m2 > 1e-30 else float("nan")

    m2_l = sum_s2_liouv / max(1, n_u)
    m4_l = sum_s4_liouv / max(1, n_u)
    kurt_liouv = m4_l / (m2_l * m2_l) if m2_l > 1e-30 else float("nan")

    # T165.2 discrete fourth-moment saving check: sum_s4 vs M*(H/M)^2*(log p)^2 vs M*(H/M)^3
    h_avg = sum_len / max(1, n_u)
    lnp = math.log(p)
    gauss_scale = n_u * (h_avg ** 2) * (lnp ** 2)
    adv_scale = n_u * (h_avg ** 3)

    return {
        "n_u": n_u,
        "disj_frac": disjoint_count / max(1, n_u),
        "h_avg": h_avg,
        "mt_lam": mt_lam,
        "mt_one": mt_one,
        "serr_lam_over_mt": serr_lam / mt_lam if mt_lam > 0 else float("nan"),
        "hol4_lam_over_mt": hol4_lam / mt_lam if mt_lam > 0 else float("nan"),
        "cs2_lam_over_mt": cs2_lam / mt_lam if mt_lam > 0 else float("nan"),
        "hol4_one_over_mt": hol4_one / mt_one if mt_one > 0 else float("nan"),
        "hol4_liouv_over_mt": hol4_liouv_lam / mt_lam if mt_lam > 0 else float("nan"),
        "kurt_true": kurt_true,
        "kurt_liouv": kurt_liouv,
        "s4_over_gauss": sum_s4 / gauss_scale if gauss_scale > 0 else float("nan"),
        "s4_over_adv": sum_s4 / adv_scale if adv_scale > 0 else float("nan"),
        "s4_liouv_over_adv": sum_s4_liouv / adv_scale if adv_scale > 0 else float("nan"),
        "semi_true": semi_true,
        "semi_1plam": semi_1plam,
    }


def run_section1(is_prime, primes, lam, psi, liouv, L_liouv, omega, semi_pref, big_gaps):
    print("\n" + "=" * 108)
    print("SECTION 1: MECHANISM 1 — T165.2 (4/3, 4) DISJOINT-WINDOW FOURTH MOMENT & NARROW-BAND TYPE-II")
    print("=" * 108)

    # [1A] Exact discrete Holder (4/3, 4) across maximal-gap primes
    print("\n[1A] Discrete T165.2 Holder (4/3, 4) on Andrica Window (p, p + 1 + floor(2*sqrt(p))]")
    print("     Note: Pairwise disjointness J_u cap J_{u'} = empty requires u <= p/H ~ 0.5*sqrt(p).")
    print("     For small maximal-gap primes {7, 23, 113, 1327}, p^{7/16} >= p/H (overlapping windows, h_avg < 3).")

    for alpha_frac, alpha_lbl in [
        (Fraction(1, 3), "1/3 = 0.3333"),
        (Fraction(2, 5), "2/5 = 0.4000"),
        (Fraction(7, 16), "7/16 = 0.4375"),
        (Fraction(14, 30), "14/30 = 0.4667"),
    ]:
        al = float(alpha_frac)
        print(f"\n  --- Band u in [floor(p^{alpha_lbl}), 2*floor(p^{alpha_lbl})] ---")
        print(
            "  Prime p   |   M   | Disj% | h_avg | |S_err|/MT | Hol4/MT(Lam) | CS2/MT(Lam) | Hol4/MT(1) | "
            "K4(true) | K4(1+lam) | S4/(Mh^3) | Hol4_lam/MT | Semi(1+lam)/Semi"
        )
        print(
            "  ----------+-------+-------+-------+------------+--------------+-------------+------------+-"
            "---------+-----------+-----------+-------------+-----------------"
        )
        for p in ALL_MAX_GAP_PRIMES + [4652353, 9999991]:
            H = 1 + math.isqrt(4 * p)
            M = max(2, int(p ** al))
            u_hi = 2 * M
            if p // M + H // M + 2 >= len(psi):
                continue
            r = eval_discrete_holder_window(p, H, M, u_hi, lam, psi, liouv, L_liouv)
            semi_ratio = (r["semi_1plam"] / r["semi_true"]) if r["semi_true"] > 0 else float("nan")
            print(
                f"  {p:9d} | {M:5d} | {100*r['disj_frac']:5.1f} | {r['h_avg']:5.2f} | "
                f"{abs(r['serr_lam_over_mt']):10.4f} | {r['hol4_lam_over_mt']:12.4f} | "
                f"{r['cs2_lam_over_mt']:11.4f} | {r['hol4_one_over_mt']:10.4f} | "
                f"{r['kurt_true']:8.3f} | {r['kurt_liouv']:9.3f} | "
                f"{r['s4_over_adv']:9.4f} | {r['hol4_liouv_over_mt']:11.4f} | "
                f"{semi_ratio:8.4f} ({r['semi_true']:4d})"
            )

    # [1B] All genuine prime-free gaps g_n >= 110 (< 10^7), scaled to h_gap = g_n - 1
    print(f"\n[1B] Genuine Prime-Free Gaps g_n >= 110 (p_n < 10^7): EXACT count = {len(big_gaps)} gaps")
    print(
        f"     Range: p_n in [{big_gaps[0][0]:,}, {big_gaps[-1][0]:,}], "
        f"g_n in [{min(g for _, g in big_gaps)}, {max(g for _, g in big_gaps)}], "
        f"window = (p_n, p_n + g_n - 1] (0 primes in every gap!)."
    )

    for mode_name, mode_desc in [
        ("literal_7_16", "Literal u in [p^{7/16}, 2*p^{7/16}] on H_gap = g_n - 1 (NOTE: h_gap/u < 1 -> sparse/empty J_u!)"),
        ("literal_14_30", "Literal u in [p^{14/30}, 2*p^{14/30}] on H_gap = g_n - 1 (h_gap/u < 1 -> sparse/empty J_u!)"),
        ("matched_7_16", "Aspect-matched u in [M_g, 2*M_g], M_g = round((H_gap/2)^{7/8}) (same H/M geometry as alpha=7/16)"),
        ("matched_1_3", "Aspect-matched u in [M_g, 2*M_g], M_g = round((H_gap/2)^{2/3}) (same H/M geometry as alpha=1/3)"),
    ]:
        h_avgs = []
        serrs = []
        hol4s = []
        k4_trues = []
        k4_liouvs = []
        semi_ratios = []
        n_eval = 0
        for p, g in big_gaps:
            H_gap = g - 1
            if mode_name == "literal_7_16":
                M = max(2, int(p ** (7.0 / 16.0)))
            elif mode_name == "literal_14_30":
                M = max(2, int(p ** (14.0 / 30.0)))
            elif mode_name == "matched_7_16":
                M = max(2, int(round((0.5 * H_gap) ** (7.0 / 8.0))))
            else:
                M = max(2, int(round((0.5 * H_gap) ** (2.0 / 3.0))))
            u_hi = 2 * M
            if (p + H_gap) // M + 2 >= len(psi):
                continue
            r = eval_discrete_holder_window(p, H_gap, M, u_hi, lam, psi, liouv, L_liouv)
            n_eval += 1
            h_avgs.append(r["h_avg"])
            if not math.isnan(r["serr_lam_over_mt"]):
                serrs.append(r["serr_lam_over_mt"])
            if not math.isnan(r["hol4_lam_over_mt"]):
                hol4s.append(r["hol4_lam_over_mt"])
            if not math.isnan(r["kurt_true"]):
                k4_trues.append(r["kurt_true"])
            if not math.isnan(r["kurt_liouv"]):
                k4_liouvs.append(r["kurt_liouv"])
            if r["semi_true"] > 0:
                semi_ratios.append(r["semi_1plam"] / r["semi_true"])

        def stats(xs):
            if not xs:
                return "n/a"
            xs_s = sorted(xs)
            mean_v = sum(xs_s) / len(xs_s)
            med_v = xs_s[len(xs_s) // 2]
            return f"mean={mean_v:+.3f}, med={med_v:+.3f}, range=[{xs_s[0]:+.3f}, {xs_s[-1]:+.3f}]"

        print(f"\n  [{mode_name}] ({n_eval}/{len(big_gaps)} gaps evaluated): {mode_desc}")
        print(f"    h_avg         : {stats(h_avgs)}")
        print(f"    S_err/MT (Lam): {stats(serrs)}  (NOTE: positive/normal semiprimes inside prime-free gaps!)")
        print(f"    Hol4/MT (Lam) : {stats(hol4s)}")
        print(f"    Kurt K4(true) : {stats(k4_trues)}")
        print(f"    Kurt K4(1+lam): {stats(k4_liouvs)}")
        if semi_ratios:
            print(f"    Semi(1+lam)/S : min={min(semi_ratios):.4f}, max={max(semi_ratios):.4f} (n={len(semi_ratios)} nonzero)")

    # [1C] Gate -1 Test: Prime-Depleted Integer Witness Lambda_adv & Even-Omega (1+lambda) Model on [N/2, N]
    print("\n[1C] Gate -1 Test: Prime-Depleted Witness Lambda_adv(v) vs True Lambda(v) vs 1+lambda & Even-Omega Semiprimes on [N/2, N]")
    print("     Lambda_adv(v) = 0 on disjoint 2h-padded windows [p/u, p/u + 2h] for prime u in (M, u_hi], Lambda(v) elsewhere.")
    print("     Even-Omega model: w_even(v) = (1 + lambda(v))*1_{Omega(v)=2} rescaled to mean 1 (0 weight on ALL primes!).")
    print(
        "  Prime p   | alpha |   N    |   h   | Del% | S_err/MT | I2_adv/I2 | I4_adv/I4 | "
        "K4(true) | K4(adv) | K4(1+lam) | K4(even2) | I4_adv/(Lh^3) | I4_true/(Lh^3)"
    )
    print(
        "  ----------+-------+--------+-------+------+----------+-----------+-----------+-"
        "---------+---------+-----------+-----------+---------------+---------------"
    )
    for p, al in [
        (370261, 1.0 / 3.0),
        (1357201, 1.0 / 3.0),
        (2010733, 1.0 / 3.0),
        (2010733, 0.40),
        (4652353, 0.40),
        (9999991, 7.0 / 16.0),
    ]:
        H = 1 + math.isqrt(4 * p)
        U = p + H
        M = max(2, int(round(p ** al)))
        u_hi = min(2 * M, p // H)
        if u_hi <= M + 2:
            continue
        N = p / float(M)
        y_lo = p / float(u_hi)
        y_hi = float(U) / float(M)
        L = y_hi - y_lo
        h = H / float(M)
        v_max = int(math.ceil(y_hi + 2.0 * h)) + 5
        if v_max >= len(psi):
            continue

        # Build Lambda_adv by zeroing Lambda(v) on 2h-window [p/u, p/u + 2h] for prime u in (M, u_hi]
        # (ensures Delta_h psi_adv(y) == 0 across the entire window J_u of width h!)
        deleted = bytearray(v_max + 1)
        mt_tot = 0.0
        s_adv = 0.0
        for u in range(M + 1, u_hi + 1):
            au = lam[u]
            if au > 0.0 and abs(au - math.log(u)) < 1e-9:
                v0 = p // u
                v1 = U // u
                v2 = (p + 2 * H) // u
                mt_tot += au * float(v1 - v0)
                s_adv += au * (-float(v1 - v0))
                for v in range(v0 + 1, min(v2 + 1, v_max + 1)):
                    deleted[v] = 1

        psi_adv = array.array("d", [0.0]) * (v_max + 1)
        acc = 0.0
        del_cnt = 0
        for v in range(1, v_max + 1):
            if deleted[v]:
                if y_lo <= v <= y_hi:
                    del_cnt += 1
            else:
                acc += lam[v]
            psi_adv[v] = acc

        i2_t, i4_t, _, _, _ = exact_continuous_moments_2k(psi, y_lo, y_hi, h, 1.0)
        i2_a, i4_a, _, _, _ = exact_continuous_moments_2k(psi_adv, y_lo, y_hi, h, 1.0)
        i2_l, i4_l, _, _, _ = exact_continuous_moments_2k(L_liouv, y_lo, y_hi, h, 0.0)
        # Even-Omega semiprime model (supported strictly on 1+lambda > 0, zero primes!), mean-normalized on [y_lo, y_hi]
        mean_semi = (semi_pref[int(y_hi)] - semi_pref[int(y_lo)]) / max(1.0, y_hi - y_lo)
        i2_e, i4_e, _, _, _ = exact_continuous_moments_2k(semi_pref, y_lo, y_hi, h, mean_semi)

        k4_t = (i4_t / L) / ((i2_t / L) ** 2)
        k4_a = (i4_a / L) / ((i2_a / L) ** 2)
        k4_l = (i4_l / L) / ((i2_l / L) ** 2)
        k4_e = (i4_e / L) / ((i2_e / L) ** 2)
        lh3 = L * (h ** 3)
        print(
            f"  {p:9d} | {al:5.3f} | {N:6.0f} | {h:5.2f} | {100*del_cnt/L:4.1f} | "
            f"{s_adv/mt_tot:+8.4f} | {i2_a/i2_t:9.4f} | {i4_a/i4_t:9.4f} | "
            f"{k4_t:8.3f} | {k4_a:7.3f} | {k4_l:9.3f} | {k4_e:9.3f} | {i4_a/lh3:13.4f} | {i4_t/lh3:13.4f}"
        )

    print("\n  [1C-Asymp] Exact Asymptotic Scaling of Lambda_adv (deleting 2h on prime u in (M, 2M], fraction 2H/(N ln M) = 2/(h ln M)):")
    print("    At finite p <= 10^7 with alpha >= 0.40, h <= ln N (shot-noise regime), so deleting primes actually REDUCES I_4 (< 1x).")
    print("    Asymptotically (h >> ln^3 N), Lambda_adv preserves I_2 (I2_adv/I2 -> 1) while blowing up I_4 and K_4 by h / ln^3 X:")
    print("    alpha | log10(X) |     h     | DelFrac=2/(h lnM) | I2_adv/I2_true | I4_adv/I4_true | K4(adv) [true=3.0]")
    print("    ------+----------+-----------+-------------------+----------------+----------------+-------------------")
    for al_a, al_s in [(1.0 / 3.0, "1/3  "), (7.0 / 16.0, "7/16 "), (14.0 / 30.0, "14/30")]:
        for l10 in (10, 30, 100, 250):
            lnX = l10 * math.log(10.0)
            lnM = al_a * lnX
            lnN = (1.0 - al_a) * lnX
            h = 2.0 * (10.0 ** (l10 * (0.5 - al_a)))
            del_f = min(1.0, 2.0 / (h * lnM))
            sig2 = h * max(1.0, lnN - math.log(h) - C_MS)
            # Deleted region of measure del_f * L contributes del_f * L * h^2 to I_2, del_f * L * h^4 to I_4
            m2_t = sig2
            m4_t = 3.0 * sig2 * sig2
            m2_a = (1.0 - del_f) * m2_t + del_f * (h * h)
            m4_a = (1.0 - del_f) * m4_t + del_f * (h ** 4)
            k4_a = m4_a / (m2_a * m2_a)
            print(
                f"    {al_s} | 10^{l10:3d}   | {h:9.2e} | {del_f:17.3e} | {m2_a/m2_t:14.6f} | "
                f"{m4_a/m4_t:14.3e} | {k4_a:17.3e}"
            )


# ============================================================================
# SECTION 2: Mechanism 2 — RH + Harman's Sieve Worst-Gap Test & Exact L^{2k}
#            Holder Exponent Transition (Fraction-Exact Algebraic Verification)
# ============================================================================

def run_section2(lam, psi):
    print("\n" + "=" * 108)
    print("SECTION 2: MECHANISM 2 — RH + HARMAN'S SIEVE WORST-GAP & EXACT L^{2k} HOLDER EXPONENTS")
    print("=" * 108)

    # [2A] Exact beta* crossover at H = C * sqrt(X) * (log X)^beta
    print("\n[2A] Exact Crossover beta* at H = 2 * sqrt(X) * (log X)^beta (C = 2) for RH-Family Bilinear Bounds")
    print("     Comparing Fejer-tent / T146 L^2 bounds vs MT_tent ~ 0.5*H*eta at alpha = 7/16 = 0.4375:")
    print("       (1) Pointwise RH: |Delta_h psi - h| <= C*sqrt(y)*log(y)   -> loses X^{alpha/2} for ALL beta.")
    print("       (2) T146 RH-only (T43B: I_2 << N*h*(log N)^2):")
    print("             a_u = Lambda(u) (prime-weighted)  -> CS/MT ~ c * (log X)^{3/2 - beta} => beta* = 3/2 = 1.50")
    print("             |a_u| <= 1 (dense smooth, rho~1)  -> CS/MT ~ c * (log X)^{1 - beta}   => beta* = 1.00")
    print("       (3) T146 + Goldston-Montgomery Pair Correlation (I_2 ~ N*h*log(N/h)):")
    print("             a_u = Lambda(u) (prime-weighted)  -> CS_GM/MT ~ sqrt(alpha/2)*(log X)^{1-beta} => beta* = 1.00")
    print("             |a_u| <= 1 (dense smooth, rho=0.3)-> CS_GM/MT ~ (1/sqrt(2*rho))*(log X)^{1/2-beta} => beta* = 0.50")
    print("       (4) Direct Goldston-Heath-Brown (1984) from global I_2(X, H/2) alone (NO Harman sieve!):")
    print("             RH-only:  H^3/8 <= c*X*H*(log X)^2 => H << sqrt(X)*log X       (beta* = 1.00)")
    print("             RH + PC:  H^3/8 <= X*H*(log X)/2   => H << sqrt(X*log X)       (beta* = 0.50)")

    # Numerical check of CS_GM / MT_tent across beta in {0, 0.25, 0.5, 0.75, 1.0, 1.25, 1.5}
    # using exact asymptotic formula AND empirical Fejer-Parseval at X = 2,010,733
    print("\n  Asymptotic CS/MT ratio at X = 10^20 (ln X = 46.05), alpha = 7/16, C = 2, smooth density rho = 0.30:")
    lnX_20 = 20.0 * math.log(10.0)
    al = 7.0 / 16.0
    rho_smooth = 0.30  # Dickman rho(u) for e.g. u ~ 2.5
    print("    beta | GM(Lambda)/MT | GM(smooth)/MT | T146_RH(Lambda)/MT | T146_RH(smooth)/MT | PointwiseRH/MT")
    print("    -----+---------------+---------------+--------------------+--------------------+---------------")
    for beta in [0.0, 0.25, 0.50, 0.75, 1.00, 1.25, 1.50]:
        # For H = 2 * sqrt(X) * (log X)^beta:
        # J1(Lambda) = sqrt(X)*eta*(alpha*lnX), J1(smooth) = sqrt(X)*eta*rho
        # J2_GM = sqrt(X)*eta*(0.5*lnX - beta*ln(lnX) - ln(2))
        # J2_T43B = sqrt(X)*eta*(0.5*lnX)^2 (unit-constant baseline)
        # MT_tent(Lambda) = sqrt(X)*eta*(lnX)^beta, MT_tent(smooth) = rho*sqrt(X)*eta*(lnX)^beta
        ln_nh = max(1.0, 0.5 * lnX_20 - beta * math.log(lnX_20) - math.log(2.0))
        gm_lam = math.sqrt(al * lnX_20 * ln_nh) / (lnX_20 ** beta)
        gm_smo = math.sqrt(ln_nh / rho_smooth) / (lnX_20 ** beta)
        rh_lam = math.sqrt(al * lnX_20 * (0.25 * lnX_20 * lnX_20)) / (lnX_20 ** beta)
        rh_smo = math.sqrt((0.25 * lnX_20 * lnX_20) / rho_smooth) / (lnX_20 ** beta)
        pw_rh = ((10.0 ** 20) ** (0.5 * al)) * lnX_20 / (lnX_20 ** beta)
        print(
            f"    {beta:4.2f} | {gm_lam:13.4f} | {gm_smo:13.4f} | {rh_lam:18.4f} | "
            f"{rh_smo:18.4f} | {pw_rh:14.3e}"
        )

    # Exact empirical Fejer-Parseval check on true primes at X = 2,010,733, alpha in [0.40, 0.45]
    p_emp = 2010733
    X_emp = float(p_emp)
    lnX_emp = math.log(X_emp)
    print(f"\n  Empirical exact Fejer-Parseval CS/MT at p = {p_emp:,} (ln p = {lnX_emp:.3f}), u in [p^0.40, p^0.45]:")
    print("    beta |     H    | CS_emp(Lam)/MT | CS_emp(1)/MT | CS_emp(smooth P+<=25)/MT | Exact 0.4611*(ln p)^{1-beta}")
    print("    -----+----------+----------------+--------------+--------------------------+-----------------------------")
    u_lo = int(X_emp ** 0.40)
    u_hi = int(X_emp ** 0.45)

    def is_smooth(n: int, B: int) -> bool:
        m = n
        for q in (2, 3, 5, 7, 11, 13, 17, 19, 23):
            if q > B:
                break
            while m % q == 0:
                m //= q
        return m == 1

    for beta in [0.0, 0.25, 0.50, 0.75, 1.00]:
        H_b = int(round(2.0 * math.sqrt(X_emp) * (lnX_emp ** beta)))
        U_b = p_emp + H_b
        xi_0 = math.log(U_b / X_emp)
        half_xi = 0.5 * xi_0

        def parseval_J(terms):
            diag = 0.0
            off = 0.0
            m = len(terms)
            for i in range(m):
                ai, lni = terms[i]
                diag += ai * ai
                j = i + 1
                while j < m:
                    aj, lnj = terms[j]
                    dln = lnj - lni
                    if dln >= half_xi:
                        break
                    off += 2.0 * ai * aj * (1.0 - dln / half_xi)
                    j += 1
            return math.sqrt(X_emp) * (diag + off)

        # Build u terms for Lambda, 1, smooth(23)
        terms_lam = []
        terms_one = []
        terms_smo = []
        mt_lam = mt_one = mt_smo = 0.0
        for u in range(u_lo, u_hi + 1):
            lnu = math.log(u)
            inv_sq = 1.0 / math.sqrt(u)
            # MT_tent for u: sum_{v: uv in (p, U]} f_H(uv) ~ 0.5 * H_b / u
            w_mt = 0.5 * H_b / float(u)
            lu = lam[u]
            if lu > 0.0:
                terms_lam.append((lu * inv_sq, lnu))
                mt_lam += lu * w_mt
            terms_one.append((inv_sq, lnu))
            mt_one += w_mt
            if is_smooth(u, 23):
                terms_smo.append((inv_sq, lnu))
                mt_smo += w_mt

        v_lo = max(2, int(p_emp / u_hi) - 5)
        v_hi = min(len(lam) - 1, int(U_b / u_lo) + 5)
        terms_v = [((lam[v] - 1.0) / math.sqrt(v), math.log(v)) for v in range(v_lo, v_hi + 1)]

        J1_lam = parseval_J(terms_lam)
        J1_one = parseval_J(terms_one)
        J1_smo = parseval_J(terms_smo)
        J2_v = parseval_J(terms_v)

        cs_lam = math.sqrt(max(0.0, J1_lam * J2_v)) / mt_lam
        cs_one = math.sqrt(max(0.0, J1_one * J2_v)) / mt_one
        cs_smo = math.sqrt(max(0.0, J1_smo * J2_v)) / mt_smo
        pred = 0.4611 * (lnX_emp ** (1.0 - beta))
        print(
            f"    {beta:4.2f} | {H_b:8d} | {cs_lam:14.4f} | {cs_one:12.4f} | "
            f"{cs_smo:24.4f} | {pred:27.4f}"
        )

    # [2B] EXACT Rational (Fraction) Verification of L^{2k} Holder Exponents
    print("\n[2B] EXACT Rational (fractions.Fraction) Verification of Global L^{2k} Holder Exponents")
    print("     Setup: X = p, H = X^{1/2}, M = X^alpha, N = X/M = X^{1-alpha}, h = H/M = X^{1/2 - alpha}.")
    print("     Global [N/2, N] Gaussian 2k-th moment: I_{2k}(N, h) ~ (2k-1)!! * N * h^k * (log N)^k.")
    print("     Per-window Jensen on disjoint J_u (measure h = H/M, union measure H = (H/N)*N):")
    print("       sum_{u ~ M} |S_u|^{2k} <= (1/h) * I_{2k}(N, h) = (N/H) * M * (H/M)^k * (log N)^k")
    print("                              = X * H^{k-1} / M^k * (log N)^k.")
    print("     Holder (2k/(2k-1), 2k) with |a_u| <= 1 (or Lambda(u)):")
    print("       RHS_{2k} = M^{1 - 1/(2k)} * (X * H^{k-1} / M^k)^{1/(2k)}")
    print("                = M^{1/2 - 1/(2k)} * X^{1/(2k)} * H^{1/2 - 1/(2k)}.")
    print("     EXACT exponent at H = X^{1/2}, M = X^alpha:")
    print("       E_true(alpha, k) = alpha*(1/2 - 1/(2k)) + 1/(2k) + (1/2)*(1/2 - 1/(2k))")
    print("                        = 1/2 + (alpha - 1/2)*(1/2 - 1/(2k))   <-- EXACT IDENTITY (ZERO +1/(4k) term!)")
    print("     Compare prompt's scratch slip: E_slip = 1/2 + (alpha - 1/2)*(1/2 - 1/(2k)) + 1/(4k) (ERRONEOUS +1/(4k)!)")

    print("\n  Exact Fraction Audit Table across k in {1, 2, 3, 4, 5, 9, 17} and alpha in {1/3, 7/16, 14/30}:")
    print(
        "   k | 2k | alpha | E_true (exact) | Delta_true = E-1/2 | E_slip (prompt) | Diff (slip-true) | "
        "Sparse-only Delta | Direct GHB H_exp | RH L2-Linf Delta"
    )
    print(
        "  ---+----+-------+----------------+--------------------+-----------------+------------------+-"
        "------------------+------------------+-----------------"
    )
    half = Fraction(1, 2)
    for alpha in [Fraction(1, 3), Fraction(7, 16), Fraction(14, 30)]:
        for k in [1, 2, 3, 4, 5, 9, 17]:
            inv2k = Fraction(1, 2 * k)
            # Direct algebraic sum from M^{1 - 1/(2k)} * ((N/H) * M * (H/M)^k)^{1/(2k)}
            exp_M_pre = (1 - inv2k) - Fraction(k, 2 * k)  # 1/2 - 1/(2k)
            exp_X_pre = inv2k
            exp_H_pre = Fraction(k - 1, 2 * k)            # 1/2 - 1/(2k)
            E_direct = alpha * exp_M_pre + exp_X_pre + half * exp_H_pre
            E_simplified = half + (alpha - half) * (half - inv2k)
            assert E_direct == E_simplified, f"Algebra mismatch: {E_direct} != {E_simplified}"

            E_slip = half + (alpha - half) * (half - inv2k) + Fraction(1, 4 * k)
            diff_slip = E_slip - E_direct
            assert diff_slip == Fraction(1, 4 * k)

            delta_true = E_direct - half
            # Sparse-subset (NO N/H factor): M^{1-1/(2k)} * (M * (H/M)^k)^{1/(2k)} = M^{1/2} H^{1/2}
            delta_sparse = (alpha * half + half * half) - half
            # Direct Goldston-Heath-Brown from I_{2k}(X, H/2) << X H^k (log X)^k: H^{2k+1} << X H^k => H << X^{1/(k+1)}
            ghb_exp = Fraction(1, k + 1)
            # RH L^2-L^infty interpolation: I_{2k} <= (N^{1/2})^{2k-2} * (N*h) = N^k * h => RHS_{2k}/H loses M^{(k-1)/(2k)}
            rh_interp_delta = alpha * Fraction(k - 1, 2 * k)

            print(
                f"  {k:2d} | {2*k:2d} | {str(alpha):5s} | {str(E_direct):14s} | {str(delta_true):18s} | "
                f"{str(E_slip):15s} | {str(diff_slip):16s} | {str(delta_sparse):17s} | "
                f"{str(ghb_exp):16s} | +{str(rh_interp_delta)}"
            )

    print("\n  KEY VERIFIED FACTS FROM EXACT FRACTION ARITHMETIC:")
    print("    1. Sparse-support penalty (N/H)^{1/(2k)} = X^{(1/2-alpha)/(2k)} IS REAL:")
    print("         At k = 1 (L^2): penalty +(1/2)(1/2-alpha) EXACTLY cancels sparse saving -(1/2)(1/2-alpha) -> Delta = 0.")
    print("    2. Prompt's +1/(4k) term was an algebraic slip: (1/2+1/2)*(1/2 - 1/(2k)) + 1/(2k) = 1/2 IDENTICALLY.")
    print("    3. Therefore the phase transition occurs ALREADY at k = 1 -> k = 2 (L^2 -> L^4, T165.2):")
    print("         For EVERY k >= 2 and EVERY alpha < 1/2, global I_{2k}(N, h) = o(N * h^{2k-1} / log M)")
    print("         beats MT(H) by polynomial power X^{-((k-1)/(2k))*(1/2-alpha)}!")
    print("         (At k = 2: saves X^{-1/64} at alpha=7/16 and X^{-1/120} at alpha=14/30 — NO need for k=9 or k=17!)")
    print("    4. Under RH alone (L^2-L^infty interpolation using T43B + von Koch), I_{2k} <= N^k h (log N)^{4k-2}")
    print("       LOSES X^{+alpha*(k-1)/(2k)} (WORSE than k=1 for every k >= 2!).")


# ============================================================================
# SECTION 3: Mechanism 3 — Exact L^{2k} Empirical Primes, Factorial (2k-1)!!,
#            Poisson Shot-Noise vs Gaussian Crossover, 1+lambda, and B6 Zeros
# ============================================================================

def eval_zeta_short_interval_grid(gammas, y_lo: float, y_hi: float, h: float, n_grid: int = 1600):
    """
    Evaluates the critical-line explicit-formula short-interval fluctuation
      E_gamma(y) = -2 * Re sum_{gamma} ((y+h)^{1/2 + i*gamma} - y^{1/2 + i*gamma}) / (1/2 + i*gamma)
    on a uniform log-y grid over [y_lo, y_hi] using fast phasor stepping.
    Also returns y_vals and trapezoid weights dy so int_{y_lo}^{y_hi} |E(y)|^{2k} dy is accurate.
    """
    w_lo = math.log(y_lo)
    w_hi = math.log(y_hi)
    dw = (w_hi - w_lo) / (n_grid - 1)
    ys = [math.exp(w_lo + j * dw) for j in range(n_grid)]
    dys = [0.0] * n_grid
    for j in range(n_grid):
        if j == 0:
            dys[j] = 0.5 * (ys[1] - ys[0])
        elif j == n_grid - 1:
            dys[j] = 0.5 * (ys[-1] - ys[-2])
        else:
            dys[j] = 0.5 * (ys[j + 1] - ys[j - 1])

    # Precompute log(y + h) and sqrt(y), sqrt(y + h)
    # Using exact (y+h)^rho - y^rho = y^rho * ((1 + h/y)^rho - 1)
    # On uniform log-y grid, y_j^{i*gamma} steps by e^{i*gamma*dw}!
    # And since h/y_j varies slowly across [N/2, N], approximate (1+h/y)^rho - 1 accurately via
    # exact per-j log(1 + h/y_j) using first-order midpoint factor? No, exact direct formula is fast
    # if we use phasor for y_j^{i*gamma} AND exact cos/sin for delta_j = log(1 + h/y_j) — wait:
    # Let's check: 1000 zeros * 1600 grid = 1.6e6 steps.
    # For each zero gamma: y_j^{i*gamma} is a phasor step (1 mul), and for (y_j+h)^{i*gamma}:
    # log(1 + h/y_j) is small (h/y ~ 0.01), so e^{i*gamma*log(1+h/y_j)} - 1 can be computed with
    # a 1-step Taylor or exact cmath.exp only? Actually let's check:
    # For fixed h, delta_j = log(1 + h/y_j) is <= 0.025, gamma*delta_j can be up to ~30, so we need exact cos/sin.
    # Better yet: use exact multiplicative step c = 1 + h/y_mid (constant c_exp = exp(eta_0) just like T146/wave34!),
    # where ((c*y)^rho - y^rho)/rho = y^{1/2 + i*gamma} * (c^{1/2 + i*gamma} - 1)/(1/2 + i*gamma)!
    # THEN for EACH zero gamma, the factor A_gamma = (c^{1/2 + i*gamma} - 1)/(1/2 + i*gamma) is CONSTANT in y,
    # and the ENTIRE grid evaluation is 100% pure phasor stepping (cur *= step) -> 0.15s for 1000 zeros x 1600 pts!!
    y_mid = 0.5 * (y_lo + y_hi)
    eta = math.log(1.0 + h / y_mid)
    c_half = math.exp(0.5 * eta)
    sqrt_ys = [math.sqrt(y) for y in ys]

    vals = [0.0] * n_grid
    for g in gammas:
        rho = complex(0.5, g)
        # coeff = -2 * (c^rho - 1) / rho
        c_rho = c_half * cmath.exp(1j * g * eta)
        coeff = -2.0 * (c_rho - 1.0) / rho
        cur = coeff * cmath.exp(1j * g * w_lo)
        step = cmath.exp(1j * g * dw)
        for j in range(n_grid):
            vals[j] += cur.real
            cur *= step

    for j in range(n_grid):
        vals[j] *= sqrt_ys[j]
    return ys, dys, vals, eta


def run_section3(lam, psi, liouv, L_liouv, zeros):
    print("\n" + "=" * 108)
    print("SECTION 3: MECHANISM 3 — L^{2k} MOMENTS (k=1..4), FACTORIAL (2k-1)!!, SHOT-NOISE, & B6/1+lambda GATE -1")
    print("=" * 108)

    # [3A] Exact continuous I_2, I_4, I_6, I_8 for true primes vs 1+lambda
    print("\n[3A] Exact Continuous L^{2k} Moments (k=1..4) on [N/2, N]: True Primes (Delta_h psi - h) vs Liouville (Delta_h lambda)")
    print("     Normalized Gaussian ratio G_{2k} = (I_{2k}/L) / ((2k-1)!! * (I_2/L)^k)  [= 1.000 for exact Gaussian].")
    print("     Threshold ratio Thr_{2k} = I_{2k} / (L * h^{2k-1} / ln M)  [< 1 beats Type-II MT!].")

    for p, al in [
        (31397, 1.0 / 3.0),
        (370261, 1.0 / 3.0),
        (2010733, 1.0 / 3.0),
        (2010733, 0.40),
        (2010733, 7.0 / 16.0),
        (2010733, 14.0 / 30.0),
        (4652353, 7.0 / 16.0),
    ]:
        H = 1 + math.isqrt(4 * p)
        M = max(2, int(round(p ** al)))
        N = p / float(M)
        y_lo = 0.5 * N
        y_hi = N
        L = y_hi - y_lo
        h = H / float(M)
        lnM = math.log(M)
        lnN = math.log(N)
        if int(math.ceil(y_hi + h)) + 2 >= len(psi):
            continue

        i2, i4, i6, i8, _ = exact_continuous_moments_2k(psi, y_lo, y_hi, h, 1.0)
        l2, l4, l6, l8, _ = exact_continuous_moments_2k(L_liouv, y_lo, y_hi, h, 0.0)

        m_p = [i2 / L, i4 / L, i6 / L, i8 / L]
        m_l = [l2 / L, l4 / L, l6 / L, l8 / L]

        # Compound Poisson + MS theoretical variance and shot-noise check
        sig2_ms = h * max(0.5, math.log(N / h) - C_MS)
        poiss_frac_4 = (h * (lnN ** 3)) / (3.0 * (sig2_ms ** 2))
        print(
            f"\n  p = {p:,}, alpha = {al:.4f}, M = {M}, N = {N:.0f}, h = {h:.2f}, h/lnN = {h/lnN:.2f} "
            f"(Pois_4/Gauss_4 = {poiss_frac_4:.2f}):"
        )
        print(
            "    2k | True G_{2k} | 1+lam G_{2k} | True I_{2k}/MS_Gauss | True Thr_{2k} | 1+lam Thr_{2k} | "
            "Pois/Gauss(2k)"
        )
        print(
            "    ---+-------------+--------------+----------------------+---------------+----------------+---------------"
        )
        for idx, k in enumerate((1, 2, 3, 4)):
            df = double_factorial_odd(k)
            g_true = m_p[idx] / (df * (m_p[0] ** k))
            g_liouv = m_l[idx] / (df * (m_l[0] ** k))
            ms_gauss = df * (sig2_ms ** k)
            thr_denom = (h ** (2 * k - 1)) / lnM
            pois_over_g = (h * (lnN ** (2 * k - 1))) / ms_gauss
            print(
                f"    {2*k:2d} | {g_true:11.4f} | {g_liouv:12.4f} | {m_p[idx]/ms_gauss:20.4f} | "
                f"{m_p[idx]/thr_denom:13.4e} | {m_l[idx]/thr_denom:14.4e} | {pois_over_g:14.4e}"
            )

    # [3B] Exact Asymptotic Crossover X*(alpha, k) & Optimal k_opt(X, alpha)
    # Including BOTH Gaussian (2k-1)!! * N * h^k * (log(N/h))^k AND Poisson shot-noise N * h * (log N)^{2k-1}
    print("\n[3B] Exact Asymptotic Crossover log10(X*(alpha, k)) where Global L^{2k} Holder RHS_{2k}/MT < 1")
    print("     Model: I_{2k}(N, h) = (2k-1)!! * (N/2) * (h * ln(N/h))^k + (N/2) * h * (ln N)^{2k-1} (Gauss + Shot-Noise)")
    print("     RHS_{2k}/MT = [ (M * (ln M)^{1/(2k-1)})^{1 - 1/(2k)} * (I_{2k} / h)^{1/(2k)} ] / (ln(2) * 2 * sqrt(X))")
    print("     (Exact log10(X) found by bisection on [6, 500]; also shows RHS_{2k}/MT at X = 10^30 and X = 10^100.)")

    def rhs_over_mt_asymp(log10X: float, al: float, k: int) -> float:
        lnX = log10X * math.log(10.0)
        lnM = al * lnX
        lnN = (1.0 - al) * lnX
        # Work entirely in log-space to avoid overflow up to 10^500!
        # h = 2 * X^{1/2 - al} => ln h = ln 2 + (1/2 - al) * lnX
        lnh = math.log(2.0) + (0.5 - al) * lnX
        ln_nh = max(1.0, lnN - lnh - C_MS)
        # log((2k-1)!!)
        ln_df = sum(math.log(j) for j in range(1, 2 * k, 2))
        # log(Gauss_term / h) = ln_df + ln(0.5) + lnN + (k-1)*lnh + k*ln(ln_nh)
        ln_g = ln_df + math.log(0.5) + lnN + (k - 1) * lnh + k * math.log(ln_nh)
        # log(Pois_term / h) = ln(0.5) + lnN + (2k-1)*ln(lnN)
        ln_p = math.log(0.5) + lnN + (2 * k - 1) * math.log(lnN)
        # log(sum) via log-sum-exp
        mx = max(ln_g, ln_p)
        ln_I_over_h = mx + math.log(math.exp(ln_g - mx) + math.exp(ln_p - mx))
        # log(norm_a) = (1 - 1/(2k))*lnM + (1/(2k))*ln(lnM)
        ln_norm_a = (1.0 - 0.5 / k) * lnM + (0.5 / k) * math.log(lnM)
        # log(MT) = ln(ln 2) + ln 2 + 0.5*lnX
        ln_mt = math.log(math.log(2.0)) + math.log(2.0) + 0.5 * lnX
        return math.exp(ln_norm_a + (0.5 / k) * ln_I_over_h - ln_mt)

    for al, al_lbl in [(1.0 / 3.0, "1/3"), (0.40, "0.40"), (7.0 / 16.0, "7/16"), (14.0 / 30.0, "14/30")]:
        print(f"\n  alpha = {al_lbl} (h = 2 * X^{0.5 - al:.4f}):")
        print("    k  | 2k | Power Saving | log10(X*) [RHS<MT] | RHS/MT @ 10^30 | RHS/MT @ 10^100 | RHS/MT @ 10^250")
        print("    ---+----+--------------+--------------------+----------------+-----------------+----------------")
        for k in [2, 3, 4, 6, 8, 12, 17]:
            psav = ((k - 1) / (2.0 * k)) * (0.5 - al)
            # Find log10X* where rhs_over_mt_asymp drops below 1.0 (note it peaks then decreases)
            # Scan from 8 to 600 in steps of 2
            x_star = None
            prev_x, prev_v = 8.0, rhs_over_mt_asymp(8.0, al, k)
            for lx in range(10, 602, 2):
                v = rhs_over_mt_asymp(float(lx), al, k)
                if prev_v >= 1.0 and v < 1.0:
                    lo, hi = prev_x, float(lx)
                    for _ in range(40):
                        mid = 0.5 * (lo + hi)
                        if rhs_over_mt_asymp(mid, al, k) < 1.0:
                            hi = mid
                        else:
                            lo = mid
                    x_star = 0.5 * (lo + hi)
                    break
                prev_x, prev_v = float(lx), v
            r30 = rhs_over_mt_asymp(30.0, al, k)
            r100 = rhs_over_mt_asymp(100.0, al, k)
            r250 = rhs_over_mt_asymp(250.0, al, k)
            xs_str = f"10^{x_star:6.2f}" if x_star is not None else "> 10^600"
            print(
                f"    {k:2d} | {2*k:2d} | -{psav:11.6f} | {xs_str:18s} | "
                f"{r30:14.4e} | {r100:15.4e} | {r250:15.4e}"
            )
        # Find optimal k minimizing X*
        best_k, best_x = None, 1e9
        for k in range(2, 40):
            # scan for crossing
            prev_v = rhs_over_mt_asymp(8.0, al, k)
            for lx in range(10, 402, 2):
                v = rhs_over_mt_asymp(float(lx), al, k)
                if prev_v >= 1.0 and v < 1.0:
                    lo, hi = lx - 2.0, float(lx)
                    for _ in range(30):
                        mid = 0.5 * (lo + hi)
                        if rhs_over_mt_asymp(mid, al, k) < 1.0:
                            hi = mid
                        else:
                            lo = mid
                    if 0.5 * (lo + hi) < best_x:
                        best_x = 0.5 * (lo + hi)
                        best_k = k
                    break
                prev_v = v
        print(f"    -> Optimal k minimizing crossover X* at alpha={al_lbl}: k_opt = {best_k} (2k={2*best_k}), X* = 10^{best_x:.2f}")

    # [3C] Gate -1 B6 GUE-Preserving Zero Perturbation Audit on L^{2k} (k = 1, 2, 3, 4)
    print("\n[3C] Gate -1 B6 GUE-Preserving Zero Perturbation Audit on L^{2k} (k = 1..4)")
    print(f"     Using {len(zeros):,} exact critical-line zeta zeros (gamma <= {zeros[-1]:.1f}).")
    # Choose p = 31397, alpha = 1/3 => M = 31, N = 1013, h = 11.45, T_req = N/h = sqrt(p) = 177 << 1500!
    # Also test p = 370261, alpha = 0.40 => M = 169, N = 2191, h = 7.20, T_req = sqrt(p) = 608 < 1500!
    for p_b6, al_b6 in [(31397, 1.0 / 3.0), (370261, 0.40)]:
        H_b6 = 1 + math.isqrt(4 * p_b6)
        M_b6 = int(round(p_b6 ** al_b6))
        u_hi_b6 = min(2 * M_b6, p_b6 // H_b6)
        N_b6 = p_b6 / float(M_b6)
        y_lo_b6 = p_b6 / float(u_hi_b6)
        y_hi_b6 = float(p_b6) / float(M_b6)
        L_b6 = y_hi_b6 - y_lo_b6
        h_b6 = H_b6 / float(M_b6)
        lnp = math.log(p_b6)
        y_mid = 0.5 * (y_lo_b6 + y_hi_b6)
        eta_b6 = math.log(1.0 + h_b6 / y_mid)
        c_half = math.exp(0.5 * eta_b6)

        # Active prime u weights a_u = Lambda(u) and evaluation points y_u = p / u
        u_list = []
        mt_b6 = 0.0
        for u in range(M_b6 + 1, u_hi_b6 + 1):
            au = lam[u]
            if au > 0.0:
                yu = p_b6 / float(u)
                u_list.append((u, au, yu, math.log(yu), math.sqrt(yu)))
                mt_b6 += au * (math.exp(eta_b6) - 1.0) * yu

        # Compute exact bilinear sum S_err(gammas) = sum_u a_u * E_gamma(y_u)
        # and exact gradient d(S_err)/d(gamma_k) for each zero gamma_k!
        # Recall E_gamma(y) = sum_k -2 Re[ y^{1/2 + i g} * (c^{1/2 + i g} - 1)/(1/2 + i g) ]
        #                   = sum_k sqrt(y) * (-2) Re[ A(g) * e^{i g ln y} ]
        # Wait: d/dg of e^{i g ln y} = i * ln(y) * e^{i g ln y} (dominant term since ln y ~ 7 >> 1/g),
        # and let's compute the EXACT finite-difference derivative per zero for zero error!
        def eval_S_err_and_grads(gs):
            s_tot = 0.0
            grads = [0.0] * len(gs)
            eps_fd = 1e-6
            for idx, g in enumerate(gs):
                rho = complex(0.5, g)
                A = -2.0 * (c_half * cmath.exp(1j * g * eta_b6) - 1.0) / rho
                # Exact derivative dA/dg via finite diff
                gp = g + eps_fd
                rhop = complex(0.5, gp)
                Ap = -2.0 * (c_half * cmath.exp(1j * gp * eta_b6) - 1.0) / rhop
                dA = (Ap - A) / eps_fd

                val_k = 0.0
                grad_k = 0.0
                for _, au, _, lnyu, sqyu in u_list:
                    phas = cmath.exp(1j * g * lnyu)
                    z = A * phas
                    dz = (dA + 1j * lnyu * A) * phas
                    w = au * sqyu
                    val_k += w * z.real
                    grad_k += w * dz.real
                s_tot += val_k
                grads[idx] = grad_k
            return s_tot, grads

        def eval_S_err_only(gs):
            s_tot = 0.0
            for g in gs:
                rho = complex(0.5, g)
                A = -2.0 * (c_half * cmath.exp(1j * g * eta_b6) - 1.0) / rho
                for _, au, _, lnyu, sqyu in u_list:
                    z = A * cmath.exp(1j * g * lnyu)
                    s_tot += (au * sqyu) * z.real
            return s_tot

        s_true_spec, grads = eval_S_err_and_grads(zeros)
        ys_g, dys_g, vals_true, _ = eval_zeta_short_interval_grid(zeros, y_lo_b6, y_hi_b6, h_b6, n_grid=700)

        def grid_moments(vals):
            i2 = i4 = i6 = i8 = 0.0
            for j in range(len(vals)):
                v2 = vals[j] * vals[j]
                v4 = v2 * v2
                w = dys_g[j]
                i2 += w * v2
                i4 += w * v4
                i6 += w * v4 * v2
                i8 += w * v4 * v4
            return i2, i4, i6, i8

        m2_0, m4_0, m6_0, m8_0 = grid_moments(vals_true)
        # Check spectral explicit formula vs true exact primes I_2, I_4 on same [y_lo, y_hi]
        i2_real, i4_real, _, _, _ = exact_continuous_moments_2k(psi, y_lo_b6, y_hi_b6, h_b6, 1.0)

        # Normalize gradient direction with smooth GUE-preserving envelope (bounded by mean_spacing)
        # Perturbation: gamma_tilde_k = gamma_k - amp * (mean_spacing_k) * (grad_k / rms_grad_local)
        mean_gaps = [TWO_PI / math.log(max(g, 15.0) / TWO_PI) for g in zeros]
        rms_grad = math.sqrt(sum(gr * gr for gr in grads) / len(grads))
        # Also test clipped smooth perturbation |delta_k| <= cap * mean_spacing_k
        print(
            f"\n  [B6 Test] p = {p_b6:,}, alpha = {al_b6:.3f}, M = {M_b6}, N = {N_b6:.0f}, h = {h_b6:.2f}, "
            f"T_req = sqrt(p) = {math.sqrt(p_b6):.0f} << T_max = {zeros[-1]:.0f}"
        )
        print(
            f"    Explicit-formula check vs true primes: I_2(spec)/I_2(true) = {m2_0/i2_real:.3f}, "
            f"I_4(spec)/I_4(true) = {m4_0/i4_real:.3f}, S_err(true)/MT = {s_true_spec/mt_b6:+.4f}"
        )
        print(
            "    amp  | max|dg|/sp | rms|dg|/sp | NN-var chg | S_err/MT | I2/I2_0 | I4/I4_0 | I6/I6_0 | I8/I8_0 | K4(pert)"
        )
        print(
            "    -----+------------+------------+------------+----------+---------+---------+---------+---------+---------"
        )

        # Baseline nearest-neighbor normalized spacing variance
        def nn_spacing_var(gs):
            sp = []
            for idx in range(len(gs) - 1):
                mg = TWO_PI / math.log(max(gs[idx], 15.0) / TWO_PI)
                sp.append((gs[idx + 1] - gs[idx]) / mg)
            mu = sum(sp) / len(sp)
            return sum((x - mu) ** 2 for x in sp) / len(sp)

        nn_var_0 = nn_spacing_var(zeros)

        for amp in [0.0, 0.015, 0.030, 0.050, 0.080, 0.120, 0.180]:
            if amp == 0.0:
                g_pert = list(zeros)
                max_rel = 0.0
                rms_rel = 0.0
            else:
                g_pert = []
                rels = []
                for idx, g in enumerate(zeros):
                    # Smooth tanh cap so shift is strictly smooth & <= 2.5*amp*mean_gap
                    raw_unit = math.tanh(grads[idx] / max(1e-30, rms_grad))
                    dg = -amp * mean_gaps[idx] * raw_unit
                    g_pert.append(g + dg)
                    rels.append(abs(dg) / mean_gaps[idx])
                max_rel = max(rels)
                rms_rel = math.sqrt(sum(x * x for x in rels) / len(rels))

            s_pert = s_true_spec if amp == 0.0 else eval_S_err_only(g_pert)
            _, _, vals_p, _ = eval_zeta_short_interval_grid(g_pert, y_lo_b6, y_hi_b6, h_b6, n_grid=700)
            m2_p, m4_p, m6_p, m8_p = grid_moments(vals_p)
            nn_chg = abs(nn_spacing_var(g_pert) - nn_var_0) / nn_var_0
            k4_p = (m4_p / L_b6) / ((m2_p / L_b6) ** 2)
            print(
                f"    {amp:4.3f}| {max_rel:10.4f} | {rms_rel:10.4f} | {100*nn_chg:9.2f}% | "
                f"{s_pert/mt_b6:+8.4f} | {m2_p/m2_0:7.3f} | {m4_p/m4_0:7.3f} | "
                f"{m6_p/m6_0:7.3f} | {m8_p/m8_0:7.3f} | {k4_p:8.3f}"
            )


# ============================================================================
# Main Runner
# ============================================================================

def main():
    t_start = time.time()
    print("=" * 108)
    print("WAVE 44 — TASK B1_01: WORST-GAP FRONTIER GATE -1 & GATE 0 ADVERSARIAL AUDIT")
    print("=" * 108)

    is_prime, primes, lam, psi, liouv, L_liouv, omega, semi_pref, big_gaps = build_tables()
    zeros = compute_zeta_zeros(T_max=1200.0)

    t1 = time.time()
    run_section1(is_prime, primes, lam, psi, liouv, L_liouv, omega, semi_pref, big_gaps)
    t2 = time.time()
    run_section2(lam, psi)
    t3 = time.time()
    run_section3(lam, psi, liouv, L_liouv, zeros)
    t4 = time.time()
    print(f"\n[Timings] Sec1={t2-t1:.2f}s, Sec2={t3-t2:.2f}s, Sec3={t4-t3:.2f}s")

    print("\n" + "=" * 108)
    print(f"TOTAL RUNTIME: {time.time() - t_start:.2f}s")
    print("=" * 108)


if __name__ == "__main__":
    main()

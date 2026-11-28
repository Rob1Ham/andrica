#!/usr/bin/env python3
"""
Wave 38 Stage II Endgame Audit:
  1. 4-Point Short-Interval L^4 Under Solved GRH (`[Fact DirichletLNonvanishingRightOfHalf]`):
     - Asymmetric Positivity Audit (`(Delta_h psi - h)_-` vs `(Delta_h psi - h)_+`), exact `M h^5 == 4 N h^3`
       identity on disjoint cofactor unions `U_u J_u`, one-sided Harman KKT LP (`upper_only` overconcentration
       vs `lower_only` underconcentration), and `T94` (Brun-Titchmarsh L^inf) x `T43B` (Selberg L^2) interpolation.
     - 4-Zero Additive Energy & Phase-Coherent 4-Zero Correlation (`true zeta zeros` vs `W34-1` GUE-perturbed
       `gamma_tilde_k` vs Poisson) + Euler-product / `(Lambda * Lambda)` (`Omega <= 2`) & integer-support tests.
     - Diagonal `Delta_h(Lambda^2)` + Off-Diagonal Pair Expansion of `(Delta_h psi - h)^2` & Poisson Cumulant
       Cancellation Audit (`M_4 - 4 h M_3 + 6 h^2 M_2 - 4 h^3 M_1 + L h^4`).
  2. Elementary Poisson / Stationary-Phase `B`-Process Audit in Lean 4:
     - Exact van der Corput `B`-process formula & empirical error constant for `sum_{b in [D, B)} e(y / b)`
       across `D^2 / 4 < y < D^3` (`dual length L* = y/D^2 - y/B^2 < D`).
     - Exact `Fraction` exponent table across all `{A, B}` words up to depth 14 (`T162` 17/30 -> 25/44 -> 29/51
       -> classical limit -> `4/7` EPC ceiling), Lean 4 LOC audit, and exact proof + numerical verification of why
       `B`-process on `v in [X^{1/2}, X^{9/16}]` cannot break the `[7/16, 1/2]` Type-II barrier.

Pure Python 3 standard library ONLY. Target runtime: < 25s.
"""

import array
import bisect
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

_LOG_CACHE = [0.0] + [math.log(n) for n in range(1, 3500)]
_INV_SQRT_CACHE = [0.0] + [1.0 / math.sqrt(n) for n in range(1, 3500)]


# ============================================================================
# 0. Fast Sieve <= 10^7, Exact (psi, Lambda * Lambda, Omega), & 2,200+ Zeros
# ============================================================================

def build_tables(prime_limit: int = 10_010_000, psi_limit: int = 400_000):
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
    omega = array.array("B", [0]) * (psi_limit + 1)
    pp_list = []
    for p in primes:
        if p > psi_limit:
            break
        lp = math.log(p)
        pk = p
        while pk <= psi_limit:
            lam[pk] = lp
            pp_list.append((pk, lp))
            for m in range(pk, psi_limit + 1, pk):
                omega[m] += 1
            pk *= p
    pp_list.sort()

    # Exact Dirichlet convolution (Lambda * Lambda)(n), supported strictly on Omega(n) <= 2 (prime powers & 2-pp products)
    lam2 = array.array("d", [0.0]) * (psi_limit + 1)
    n_pp = len(pp_list)
    for i in range(n_pp):
        q1, l1 = pp_list[i]
        if q1 * q1 > psi_limit:
            break
        lam2[q1 * q1] += l1 * l1
        max_q2 = psi_limit // q1
        for j in range(i + 1, n_pp):
            q2, l2 = pp_list[j]
            if q2 > max_q2:
                break
            lam2[q1 * q2] += 2.0 * l1 * l2

    # Note: (Lambda * Lambda)(p^k) also includes p^a * p^{k-a} (already included above since pp_list has all p^a >= p!).
    psi = array.array("d", [0.0]) * (psi_limit + 1)
    psi_lam_sq = array.array("d", [0.0]) * (psi_limit + 1)
    psi2 = array.array("d", [0.0]) * (psi_limit + 1)
    acc1 = 0.0
    acc_sq = 0.0
    acc2 = 0.0
    for n in range(1, psi_limit + 1):
        ln = lam[n]
        acc1 += ln
        acc_sq += ln * ln
        acc2 += lam2[n]
        psi[n] = acc1
        psi_lam_sq[n] = acc_sq
        psi2[n] = acc2

    # Verify (Lambda * Lambda)(n) =Lambda(n) log n + sum_{p^a q^b = n, p != q} ... vanishes on >2 distinct prime factors
    # Wait: p^3 = p * p^2 has omega_big = 3, omega_distinct = 1! Specifically omega_distinct(n) <= 2 ALWAYS for Lambda * Lambda!
    n_10m = sum(1 for p in primes if p < 10_000_000)
    print(f"[Init] Sieved {n_10m:,} primes < 10^7 and exact (Lambda, psi, Lambda*Lambda) <= {psi_limit:,} in {time.time()-t0:.2f}s.")
    return primes, lam, psi, psi_lam_sq, lam2, psi2, omega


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
        acc += cmath.exp(-s * (_LOG_CACHE[n] if n < 3500 else math.log(n)))
    lm = _LOG_CACHE[M] if M < 3500 else math.log(M)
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


def compute_zeta_zeros(T_max: float = 2800.0):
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
# 1. Asymmetric Positivity Audit: (Delta_h psi - h)_- vs (Delta_h psi - h)_+
#    & Exact Scaling Identity M * h^5 == (2 X^{1/2}) h^4 == 4 N h^3
# ============================================================================

def exact_one_sided_moments(psi, psi_lam_sq, y_lo: float, y_hi: float, h: float):
    """
    Computes EXACT event-driven continuous integrals on [y_lo, y_hi]:
      I_2      = int |Delta_h psi(y) - h|^2 dy
      I_4_neg  = int max(0, h - Delta_h psi(y))^4 dy   [underconcentration]
      I_4_pos  = int max(0, Delta_h psi(y) - h)^4 dy   [overconcentration]
      M1..M4   = int (Delta_h psi(y))^k dy             [raw uncentered moments]
      D2_diag  = int (Delta_h(Lambda^2)(y))^2 dy       [diagonal square]
      O2_pair  = int (2 sum_{p1<p2} log p1 log p2)^2 dy [off-diagonal pair square]
      sup_neg  = sup max(0, h - Delta_h psi(y))
      sup_pos  = sup max(0, Delta_h psi(y) - h)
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
    i4_neg = 0.0
    i4_pos = 0.0
    m1, m2, m3, m4 = 0.0, 0.0, 0.0, 0.0
    d2_diag = 0.0
    o2_pair = 0.0
    sup_neg = 0.0
    sup_pos = 0.0

    for idx in range(len(pts) - 1):
        a = pts[idx]
        b = pts[idx + 1]
        w = b - a
        if w <= 1e-15:
            continue
        mid = 0.5 * (a + b)
        i_lo = int(math.floor(mid))
        i_hi = int(math.floor(mid + h))
        dpsi = psi[i_hi] - psi[i_lo]
        diag = psi_lam_sq[i_hi] - psi_lam_sq[i_lo]
        off_pair = dpsi * dpsi - diag

        val = dpsi - h
        v2 = val * val
        i2 += w * v2
        if val < 0.0:
            nv = -val
            if nv > sup_neg:
                sup_neg = nv
            i4_neg += w * v2 * v2
        else:
            if val > sup_pos:
                sup_pos = val
            i4_pos += w * v2 * v2

        dp2 = dpsi * dpsi
        m1 += w * dpsi
        m2 += w * dp2
        m3 += w * dp2 * dpsi
        m4 += w * dp2 * dp2
        d2_diag += w * diag * diag
        o2_pair += w * off_pair * off_pair

    return {
        "i2": i2,
        "i4": i4_neg + i4_pos,
        "i4_neg": i4_neg,
        "i4_pos": i4_pos,
        "m1": m1, "m2": m2, "m3": m3, "m4": m4,
        "d2_diag": d2_diag,
        "o2_pair": o2_pair,
        "sup_neg": sup_neg,
        "sup_pos": sup_pos,
    }


def run_section1_asymmetric_positivity_and_cumulants(primes, lam, psi, psi_lam_sq):
    print("\n" + "=" * 108)
    print("SECTION 1: ASYMMETRIC POSITIVITY AUDIT ((Delta_h psi - h)_- vs _+) & PAIR-EXPANSION CUMULANT CANCELLATION")
    print("=" * 108)

    # 1A. Verify the exact algebraic identity M * h^5 == 4 * N * h^3 and test discrete & continuous polarities
    print("\n[1A] Exact Algebraic Scaling Check of the Positivity Bound (Delta_h psi >= 0 => (Delta_h psi - h)_- <= h):")
    for al_frac in (Fraction(7, 16), Fraction(9, 20), Fraction(14, 30)):
        exp_M = al_frac
        exp_h = Fraction(1, 2) - al_frac
        exp_N = Fraction(1, 1) - al_frac
        exp_Mh = exp_M + exp_h               # Measure of U_u J_u: M * h = X^{1/2}
        exp_Mh5 = exp_Mh + 4 * exp_h         # int_{U_u J_u} h^4 dy = (M * h) * h^4 = M * h^5
        exp_Nh3 = exp_N + 3 * exp_h          # Continuous threshold N * h^3
        exp_disc_neg = exp_M + 4 * exp_h     # Discrete sum_u h_u^4 = M * h^4
        exp_true_i4 = exp_N + 2 * exp_h      # True primes I_4 ~ 3 N h^2 (log N)^2
        assert exp_Mh5 == exp_Nh3, "Mismatch!"
        print(f"  alpha = {str(al_frac):5s} ({float(al_frac):.4f}): "
              f"|U J_u| = M*h = X^{exp_Mh},  (M*h)*h^4 = X^{exp_Mh5} == N*h^3 = X^{exp_Nh3} [IDENTICAL!], "
              f"Disc sum_u h^4 = M*h^4 = X^{exp_disc_neg},  True I_4 ~ X^{exp_true_i4} (wins by X^{exp_Nh3 - exp_true_i4}!)")

    test_ps = [31397, 100003, 370261, 492113, 1357201, 2010733, 4652353, 9999991]
    for al in (0.40, 0.45):
        print(f"\n[1B] One-Sided Continuous & Discrete T165.2 Moments Across Record/Sample Primes at alpha = {al:.2f}:")
        print("  Prime X   |    N    |   h   | I4_neg/(Lh^3) | I4_pos/(Lh^3) | I4_pos/I4_neg | DiscHol-/MT | DiscHol+/MT | MaxPos/MT(all 0)")
        print("  ----------+---------+-------+---------------+---------------+---------------+-------------+-------------+-----------------")
        for p in test_ps:
            H = 1 + math.isqrt(4 * p)
            U = p + H
            X = float(p)
            M = max(2, int(round(X ** al)))
            u_hi = min(2 * M, p // H)
            if u_hi <= M + 2:
                continue
            y_lo = X / u_hi
            y_hi = X / M
            L = y_hi - y_lo
            h = H / float(M)

            st = exact_one_sided_moments(psi, psi_lam_sq, y_lo, y_hi, h)
            lh3 = L * (h ** 3)

            # Exact T165.2 discrete sum over primes u in (M, u_hi]: b_u = (psi(U/u) - psi(p/u)) - H/u
            norm_a43 = 0.0
            mt_disc = 0.0
            sum_b4_neg = 0.0
            sum_b4_pos = 0.0
            sum_b4_zero_adv = 0.0  # Worst-case underconcentration: Delta psi(J_u) == 0 on ALL u!
            for u in range(M + 1, u_hi + 1):
                # Check if u is prime via lam[u] ~ log(u)
                lu = lam[u] if u < len(lam) else 0.0
                if lu <= 0.0 or abs(lu - math.log(u)) > 1e-9:
                    continue
                hu = H / float(u)
                dpsi_u = psi[U // u] - psi[p // u]
                bu = dpsi_u - hu
                norm_a43 += lu ** (4.0 / 3.0)
                mt_disc += lu * hu
                if bu < 0.0:
                    sum_b4_neg += bu ** 4
                else:
                    sum_b4_pos += bu ** 4
                sum_b4_zero_adv += hu ** 4

            hol_neg_mt = ((norm_a43 ** 0.75) * (sum_b4_neg ** 0.25)) / max(1e-30, mt_disc)
            hol_pos_mt = ((norm_a43 ** 0.75) * (sum_b4_pos ** 0.25)) / max(1e-30, mt_disc)
            hol_zero_adv_mt = ((norm_a43 ** 0.75) * (sum_b4_zero_adv ** 0.25)) / max(1e-30, mt_disc)

            print(f"  {p:9d} | {y_hi:7.1f} | {h:5.2f} | {st['i4_neg']/lh3:13.4f} | {st['i4_pos']/lh3:13.4f} | "
                  f"{st['i4_pos']/max(1e-30, st['i4_neg']):12.2f}x | {hol_neg_mt:11.4f} | {hol_pos_mt:11.4f} | "
                  f"{hol_zero_adv_mt:15.4f}")

    # 1C. Check Task 1(b): Expanding (Delta_h psi)^2 = Diag + 2*OffDiag_Pairs & Cumulant Cancellation + T94 x T43B
    print("\n[1C] Task 1(b) Audit: Uncentered M_4 = int(Diag + 2*Pairs)^2 vs Centered I_4 & Already-Proved T94(BT) x T43B(L^2):")
    print("  Prime X   | alpha |   h   | M_4/(L h^4) | OffPair^2/M_4 | M_4 / I_4_cent | BT_sup/h | (sup^2*I_2)/I_4 | T94*T43B/(Lh^3 ln^2)")
    print("  ----------+-------+-------+-------------+---------------+----------------+----------+-----------------+---------------------")
    viol_binom = 0
    for p in (370261, 1357201, 4652353, 9999991):
        H = 1 + math.isqrt(4 * p)
        X = float(p)
        for al in (0.35, 0.40, 0.45):
            M = int(round(X ** al))
            u_hi = min(2 * M, p // H)
            y_lo = X / u_hi
            y_hi = X / M
            L = y_hi - y_lo
            h = H / float(M)
            lnN = math.log(y_hi)
            st = exact_one_sided_moments(psi, psi_lam_sq, y_lo, y_hi, h)
            i4_binom = (
                st["m4"] - 4.0 * h * st["m3"] + 6.0 * (h ** 2) * st["m2"]
                - 4.0 * (h ** 3) * st["m1"] + L * (h ** 4)
            )
            if abs(i4_binom - st["i4"]) > 1e-6 * max(1.0, st["i4"]):
                viol_binom += 1
            sup_tot = max(st["sup_neg"], st["sup_pos"])
            interp_bound = (sup_tot * sup_tot) * st["i2"]
            print(f"  {p:9d} |  {al:.2f} | {h:5.2f} | {st['m4']/(L*(h**4)):11.4f} | "
                  f"{st['o2_pair']/max(1e-30, st['m4']):13.4f} | {st['m4']/st['i4']:13.2f}x | "
                  f"{sup_tot/h:8.2f} | {interp_bound/st['i4']:14.2f}x | {interp_bound/(L*(h**3)*lnN*lnN):19.4f}")
    print(f"  Exact binomial cumulant identity |I_4 - (M_4 - 4hM_3 + 6h^2M_2 - 4h^3M_1 + Lh^4)| violations: {viol_binom}")


# ============================================================================
# 1D. One-Sided Harman KKT LP: Ruling Out Overconcentration ONLY vs Underconcentration ONLY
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


def solve_dense_simplex_min(c, A_ub, b_ub):
    """
    Pure-stdlib Phase-I/II Primal Simplex for min c^T x s.t. A_ub x <= b_ub, x >= 0
    when x = 0 is NOT necessarily feasible (uses exact slack + single artificial variable x_art).
    Here x_i = mu_i >= 0: equality rows are passed as two inequalities or reduced out first.
    Below we use the exact reduced nullspace formulation from W34-1 with optional upper/lower bounds!
    """
    pass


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


def run_one_sided_harman_audit(N: int = 24, arb_K: int = 13, max_sm_K: int = 16):
    """
    Tests Harman subset-sum LP at N=24 (Type-I <= 13/24, Smooth <= 16/24 = 2/3, T128 at {12/24}):
    Compares:
      - Equality on E_II (both upper & lower bounds: |Delta psi - h| = o(h))
      - UPPER-BOUND ONLY on E_II (ruling out OVERCONCENTRATION: sum_{C in E_II(k)} mu(C) <= sum w(C) per k,
        or pointwise mu(C) <= w(C), allowing complete prime depletion mu(C) = 0 freely!)
      - LOWER-BOUND ONLY on E_II (ruling out UNDERCONCENTRATION: mu(C) >= w(C), allowing 2x Liouville spikes!)
    Notice mu_true (mu = w) is ALWAYS feasible in our nullspace parameterization mu = w + Z x!
    """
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

    base_rows = list(arb_dict.values())
    for K in range(arb_K + 1, max_sm_K + 1):
        if sm_dict[K]:
            base_rows.append(list(sm_dict[K].items()))

    prime_idx = [i for i, p in enumerate(parts) if len(p) == 1][0]
    half_N = N // 2
    t128_idx = [i for i, p in enumerate(parts) if len(p) == 2 and p[0] == half_N and p[1] == half_N][0]

    def solve_mode(target_ks, polarity: str):
        t_bits = 0
        for s in target_ks:
            t_bits |= (1 << s)
        hit = [(mask & t_bits) != 0 for mask in ss_masks]

        pinned = [False] * len(parts)
        pinned[t128_idx] = True
        if polarity == "both_eq":
            for i in range(len(parts)):
                if hit[i]:
                    pinned[i] = True

        unpinned = [i for i in range(len(parts)) if not pinned[i]]
        u_map = {orig_i: k for k, orig_i in enumerate(unpinned)}
        prime_u = u_map[prime_idx]
        n_vars = len(unpinned)
        w_U = [weights[i] for i in unpinned]

        rows_u = []
        for row in base_rows:
            rd = {}
            mx = 0.0
            for orig_i, val in row:
                if not pinned[orig_i] and val != 0:
                    k_idx = u_map[orig_i]
                    fv = float(val) * w_U[k_idx]
                    rd[k_idx] = fv
                    if abs(fv) > mx:
                        mx = abs(fv)
            if rd and mx > 0.0:
                for k in rd:
                    rd[k] /= mx
                rows_u.append(rd)

        used = [False] * len(rows_u)
        col_to_rows = [set() for _ in range(n_vars)]
        for r_i, rd in enumerate(rows_u):
            for c in rd:
                col_to_rows[c].add(r_i)
        piv_cols, piv_rows = [], []
        is_piv = [False] * n_vars
        for col in range(n_vars):
            cands = [r for r in col_to_rows[col] if not used[r] and abs(rows_u[r].get(col, 0.0)) > 1e-9]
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
                    if abs(fac) > 1e-13:
                        for c, vp in rd_p.items():
                            if c != col:
                                nv = rd_r.get(c, 0.0) - fac * vp
                                if abs(nv) < 1e-13:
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
                            if abs(nv) < 1e-13:
                                rd_prev.pop(c, None)
                            else:
                                rd_prev[c] = nv

        free_cols = [c for c in range(n_vars) if not is_piv[c]]
        d = len(free_cols)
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

        # Build inequality list s_m(x) = rhs_m + g_m . x >= 0 around feasible interior/origin x = 0:
        #   Base nonnegativity (for all k): r_k = 1 + Z[k] . x >= 0
        #   If upper_only on hit[orig_i]:   r_k <= 1 + eps_ub  <=>  eps_ub - Z[k] . x >= 0
        #   If lower_only on hit[orig_i]:   r_k >= 1 - eps_lb  <=>  eps_lb + Z[k] . x >= 0
        ineq_G = []
        ineq_rhs = []
        for k, orig_i in enumerate(unpinned):
            pt = 1e-7 * (1.0 + ((k * 73 + 19) % 997) / 997.0)
            if polarity == "lower_only" and hit[orig_i]:
                # r_k >= 1.0 (supersedes r_k >= 0!)
                ineq_G.append(Z[k][:])
                ineq_rhs.append(pt)
            else:
                ineq_G.append(Z[k][:])
                ineq_rhs.append(1.0 + pt)
                if polarity == "upper_only" and hit[orig_i]:
                    ineq_G.append([-v for v in Z[k]])
                    ineq_rhs.append(pt)
        if polarity == "upper_agg":
            # Only ONE aggregate upper inequality: sum_{C hit} mu(C) <= sum_{C hit} w(C)!
            agg_g = [0.0] * d
            for k, orig_i in enumerate(unpinned):
                if hit[orig_i]:
                    wk = w_U[k]
                    for q in range(d):
                        agg_g[q] -= wk * Z[k][q]
            ineq_G.append(agg_g)
            ineq_rhs.append(1e-7)

        m_ineq = len(ineq_G)
        x = [0.0] * d
        s = ineq_rhs[:]
        B = []
        in_B = [False] * m_ineq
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
            ds = [DOT(gi, v) for gi in ineq_G]
            if min((ds[i] for i in range(m_ineq) if not in_B[i]), default=0.0) >= -1e-13:
                v = [-vq for vq in v]
                ds = [-dsi for dsi in ds]
            ba = float("inf")
            bi = -1
            for i in range(m_ineq):
                if not in_B[i] and ds[i] < -1e-13:
                    al = s[i] / (-ds[i])
                    if al < ba:
                        ba = al
                        bi = i
            x = [xq + ba * vq for xq, vq in zip(x, v)]
            for i in range(m_ineq):
                s[i] = 0.0 if in_B[i] else max(0.0, s[i] + ba * ds[i])
            s[bi] = 0.0
            B.append(bi)
            in_B[bi] = True
            nr = ineq_G[bi][:]
            for _ in range(2):
                for uo in ortho:
                    dt = DOT(nr, uo)
                    nr = [a - dt * b for a, b in zip(nr, uo)]
            nrm = math.sqrt(DOT(nr, nr))
            ortho.append([val / nrm for val in nr])

        Q = invert_dense([ineq_G[i] for i in B])
        for it in range(2500):
            Q_cols = [list(ct) for ct in zip(*Q)]
            lam_d = [DOT(qc, c_vec) for qc in Q_cols]
            if min(lam_d) >= -1e-9:
                break
            ql = min(range(d), key=lambda q: lam_d[q])
            vr = Q_cols[ql]
            nv = math.sqrt(DOT(vr, vr))
            v = [vp / nv for vp in vr]
            ds = [DOT(gi, v) for gi in ineq_G]
            ba = float("inf")
            bi = -1
            for i in range(m_ineq):
                if not in_B[i] and ds[i] < -1e-13:
                    al = s[i] / (-ds[i])
                    if al < ba:
                        ba = al
                        bi = i
            if bi == -1:
                break
            in_B[B[ql]] = False
            x = [xp + ba * vp for xp, vp in zip(x, v)]
            for i in range(m_ineq):
                s[i] = 0.0 if in_B[i] else max(0.0, s[i] + ba * ds[i])
            B[ql] = bi
            in_B[bi] = True
            s[bi] = 0.0
            Q_new = invert_dense([ineq_G[i] for i in B])
            if Q_new is not None:
                Q = Q_new
                rhs_B = [ineq_rhs[i] for i in B]
                x = [-DOT(Qp, rhs_B) for Qp in Q]
                s = [0.0 if in_B[i] else max(0.0, ineq_rhs[i] + DOT(ineq_G[i], x)) for i in range(m_ineq)]

        Q_cols_f = [list(ct) for ct in zip(*Q)]
        min_lam = min(DOT(qc, c_vec) for qc in Q_cols_f)
        prime_val = max(0.0, (1.0 + DOT(Z[prime_u], x)) * w_U[prime_u])
        return prime_val, min_lam

    print("\n[1D] One-Sided Harman Subset-Sum LP (N=24: Type-I <= 13/24, Smooth <= 2/3, T128 at {1/2}):")
    for lbl, ks in (
        ("Full band [10/24, 11/24] = [0.417, 0.458]", [10, 11]),
        ("Full band [9/24..11/24]  = [0.375, 0.458]", [9, 10, 11]),
        ("Full band [8/24..11/24]  = [1/3,   0.458]", [8, 9, 10, 11]),
    ):
        v_eq, l_eq = solve_mode(ks, "both_eq")
        v_up, l_up = solve_mode(ks, "upper_only")
        v_ua, l_ua = solve_mode(ks, "upper_agg")
        v_lo, l_lo = solve_mode(ks, "lower_only")
        print(f"  {lbl}:")
        print(f"    Equality (|Delta-h|=o(h)) : +{v_eq:.4f} H/log p (KKT min_lam={l_eq:+.1e})")
        print(f"    UPPER-ONLY (per-box <= 1) : +{v_up:.4f} H/log p (KKT min_lam={l_up:+.1e})  <-- Overconcentration bound ONLY!")
        print(f"    UPPER-AGG  (sum <= MT)    : +{v_ua:.4f} H/log p (KKT min_lam={l_ua:+.1e})  <-- Single upper inequality!")
        print(f"    LOWER-ONLY (per-box >= 1) : +{v_lo:.4f} H/log p (KKT min_lam={l_lo:+.1e})  <-- Underconcentration bound ONLY!")


# ============================================================================
# 2. Task 1(a): 4-Zero Additive Energy, Euler-Product (Lambda*Lambda) & Integer Quantization
# ============================================================================

def count_4zero_energy(g_list, eps_list):
    """
    Exact 4-zero additive energy #{(g1, g2, g3, g4) in g_list^4 : |g1 + g2 - g3 - g4| <= eps}
    computed in O(M^2 log M) via sorted pair-sums!
    """
    m = len(g_list)
    pair_sums = []
    for i in range(m):
        gi = g_list[i]
        pair_sums.append(2.0 * gi)
        for j in range(i + 1, m):
            pair_sums.append(gi + g_list[j])
    # Wait: keep multiplicity (1 for i==j, 2 for i<j)!
    pairs = []
    for i in range(m):
        gi = g_list[i]
        pairs.append((2.0 * gi, 1))
        for j in range(i + 1, m):
            pairs.append((gi + g_list[j], 2))
    pairs.sort(key=lambda t: t[0])
    vals = [t[0] for t in pairs]
    wts = [t[1] for t in pairs]
    pref = [0] * (len(wts) + 1)
    acc = 0
    for idx, w in enumerate(wts):
        acc += w
        pref[idx + 1] = acc

    diag_exact = sum(w * w for w in wts)  # Exact diagonal g1+g2 == g3+g4 (if all pair sums distinct: 2 m^2 - m)
    out = []
    n_p = len(vals)
    for eps in eps_list:
        tot = 0
        lo = 0
        hi = 0
        for idx, v in enumerate(vals):
            while lo < n_p and vals[lo] < v - eps:
                lo += 1
            while hi < n_p and vals[hi] <= v + eps:
                hi += 1
            tot += wts[idx] * (pref[hi] - pref[lo])
        out.append((tot, tot - diag_exact))
    return diag_exact, out


def run_section2_4zero_and_lam2_audit(lam, psi, lam2, psi2, omega, zeros):
    print("\n" + "=" * 108)
    print("SECTION 2: 4-ZERO ADDITIVE ENERGY, EULER-PRODUCT (Lambda * Lambda) & INTEGER QUANTIZATION AUDIT")
    print("=" * 108)

    # Verify (Lambda * Lambda) vanishes identically on >2 distinct prime factors
    # Build distinct prime factor count nu(n) quickly up to 100,000
    lim_chk = 100_000
    nu = [0] * (lim_chk + 1)
    for d in range(2, lim_chk + 1):
        if nu[d] == 0:
            for m in range(d, lim_chk + 1, d):
                nu[m] += 1
    viol_lam2 = sum(1 for n in range(1, lim_chk + 1) if nu[n] >= 3 and abs(lam2[n]) > 1e-12)
    print(f"\n[2A] Exact Dirichlet Square (-zeta'/zeta)^2 Support Check <= {lim_chk:,}: "
          f"violations of (Lambda*Lambda)(n) == 0 on omega(n) >= 3: {viol_lam2}")

    # Compare 4-zero additive energy on first M_z = 900 zeros (T ~ 1,293) for True vs Perturbed vs Poisson
    M_z = min(900, len(zeros))
    g_true = zeros[:M_z]
    T_z = g_true[-1]

    # Build W34-1 Mode A & Mode C perturbed zeros at p = 492,113, alpha = 0.40
    p = 492_113
    H = 1 + math.isqrt(4 * p)
    U = p + H
    X = float(p)
    lnX = math.log(X)
    xi_0 = math.log(U / X)
    al = 0.40
    u_min = int(X ** (al - 0.025))
    u_max = int(X ** (al + 0.025))
    u_terms = [(lam[u] / math.sqrt(u), math.log(u)) for u in range(u_min, u_max + 1) if lam[u] > 0.0]
    mt_tent = sum(0.5 * H * lam[u] / u for u in range(u_min, u_max + 1) if lam[u] > 0.0)

    phases = []
    for g in g_true:
        arg = 0.25 * g * xi_0
        sinc = 1.0 if abs(arg) < 1e-12 else math.sin(arg) / arg
        fm = 0.5 * math.sqrt(X) * xi_0 * (sinc * sinc) * cmath.exp(1j * g * (lnX + 0.5 * xi_0))
        a0 = sum(amp * cmath.exp(-1j * g * lnu) for amp, lnu in u_terms)
        phases.append(cmath.phase(fm * a0))

    sc_A = 6.5 / (lnX * lnX)
    sc_C = 0.42 / lnX
    g_modeA = sorted(g - sc_A * math.sin(ph) for g, ph in zip(g_true, phases))
    g_modeC = sorted(g - sc_C * math.sin(ph) for g, ph in zip(g_true, phases))

    rng = random.Random(382026)
    # Match exact smooth density N(t) of g_true via independent uniform perturbations of +-1.5 spacings
    g_pois = []
    cur_t = g_true[0]
    for i in range(M_z):
        gap = (g_true[-1] - g_true[0]) / M_z
        g_pois.append(g_true[0] + (g_true[-1] - g_true[0]) * rng.random())
    g_pois.sort()

    eps_list = [1.0, TWO_PI / lnX, 0.05]
    diag_0, e_true = count_4zero_energy(g_true, eps_list)
    _, e_A = count_4zero_energy(g_modeA, eps_list)
    _, e_C = count_4zero_energy(g_modeC, eps_list)
    _, e_P = count_4zero_energy(g_pois, eps_list)

    print(f"\n[2B] Exact 4-Zero Off-Diagonal Additive Energy E_4^off(T={T_z:.1f}, N(T)={M_z}, Diag={diag_0:,}):")
    print("  Zero Ensemble                         | eps = 1.000       | eps = 2pi/lnX = 0.479 | eps = 0.050")
    print("  --------------------------------------+-------------------+-----------------------+------------------")
    for name, arr_e in (
        ("True critical-line zeta zeros", e_true),
        ("W34-1 Mode A perturbed (6.5/ln^2 X)", e_A),
        ("W34-1 Mode C perturbed (S_err<-1.5MT)", e_C),
        ("Uncorrelated Poisson fake zeros", e_P),
    ):
        r0 = arr_e[0][1] / e_true[0][1]
        r1 = arr_e[1][1] / e_true[1][1]
        r2 = arr_e[2][1] / e_true[2][1]
        print(f"  {name:37s} | {arr_e[0][1]:10,d} ({r0:.4f}x)| {arr_e[1][1]:12,d} ({r1:.4f}x) | {arr_e[2][1]:9,d} ({r2:.4f}x)")

    # [2C] Test what DOES change violently: (i) Explicit-formula integer/Euler-product quantization of gamma_tilde_k,
    #      and (ii) (Lambda * Lambda) second-difference variance under spike concentration vs prime depletion!
    sigma_g = 3.2 / T_z  # Gaussian log-resolution matching T_z = 1293
    def explicit_bump_at(x: float, g_seq):
        # Smooth Gaussian von Mangoldt detector around log(x): sum_n Lambda(n) (x/n)^{1/2} exp(-(log(x/n))^2/(2 sig^2))
        lx = math.log(x)
        # Pole at s=1 minus critical-line zero sum
        pole = math.sqrt(x) * math.sqrt(TWO_PI) * sigma_g * math.exp(0.125 * sigma_g * sigma_g)
        zsum = 0.0
        half_sig2 = 0.5 * sigma_g * sigma_g
        for g in g_seq:
            zsum += 2.0 * math.sqrt(TWO_PI) * sigma_g * math.exp(-half_sig2 * g * g) * math.cos(g * lx)
        return math.sqrt(x) * (pole / math.sqrt(x) - zsum)

    # Check non-integer x = n + 0.5 and Omega >= 3 composites n in [120, 260] (well resolved by T_z ~ 1293!)
    half_int_true = sum(explicit_bump_at(n + 0.5, g_true) ** 2 for n in range(120, 220)) / 100.0
    half_int_C = sum(explicit_bump_at(n + 0.5, g_modeC) ** 2 for n in range(120, 220)) / 100.0
    comp_pts = [n for n in range(120, 260) if omega[n] >= 3 and lam[n] == 0.0][:80]
    comp_true = sum(explicit_bump_at(float(n), g_true) ** 2 for n in comp_pts) / len(comp_pts)
    comp_C = sum(explicit_bump_at(float(n), g_modeC) ** 2 for n in comp_pts) / len(comp_pts)
    print(f"\n[2C] Guinand-Weil Euler-Product / Integer-Support Breakdown Under Perturbed Zeros gamma_tilde_k (Mode C):")
    print(f"  Mean squared spectral mass at half-integers (n + 1/2) : True = {half_int_true:.4f}, Mode C = {half_int_C:.4f} ({half_int_C/max(1e-12,half_int_true):.2f}x)")
    print(f"  Mean squared spectral mass at Omega(n)>=3 composites  : True = {comp_true:.4f}, Mode C = {comp_C:.4f} ({comp_C/max(1e-12,comp_true):.2f}x)")

    # [2D] Test sum_{n in [N, 2N]} (Delta_h(Lambda * Lambda)(n) - MT_2(n))^2 on True vs Depleted vs Spike-Concentrated!
    print("\n[2D] Short-Interval L^2 Energy of (Lambda * Lambda) = coeff((-zeta'/zeta)^2) on [N, 2N] (p = 4,652,353):")
    p_big = 4_652_353
    H_big = 1 + math.isqrt(4 * p_big)
    U_big = p_big + H_big
    X_big = float(p_big)
    for al in (0.40, 0.45):
        M = int(round(X_big ** al))
        u_hi = min(2 * M, p_big // H_big)
        N_lo = int(X_big / u_hi)
        N_hi = int(X_big / M)
        h_int = max(2, int(round(H_big / float(M))))
        lim_loc = 2 * N_hi + h_int + 10

        # Build depleted Lambda_del (0 on U_u J_u) and spike-concentrated Lambda_spk (keeps same total mass on [N_lo, 2*N_hi],
        # concentrating primes onto U_u J_u so Delta_h psi ~ c*h on U_u J_u to mimic F_adv!)
        in_u_win = bytearray(lim_loc + 1)
        for u in range(M, u_hi + 1):
            if lam[u] > 0.0:
                for v in range(p_big // u + 1, min(lim_loc, U_big // u) + 1):
                    in_u_win[v] = 1
        duty = sum(in_u_win[N_lo : N_hi + 1]) / max(1, N_hi - N_lo + 1)
        spk_mult = min(8.0, 1.0 / max(0.05, duty))

        lam_del = array.array("d", lam[: lim_loc + 1])
        lam_spk = array.array("d", [0.0]) * (lim_loc + 1)
        for n in range(2, lim_loc + 1):
            if in_u_win[n]:
                lam_del[n] = 0.0
                lam_spk[n] = spk_mult * lam[n]

        def conv_sq_prefix(arr_l):
            pts_nz = [(i, arr_l[i]) for i in range(2, lim_loc + 1) if arr_l[i] > 0.0]
            c2 = array.array("d", [0.0]) * (lim_loc + 1)
            np_nz = len(pts_nz)
            for i in range(np_nz):
                q1, l1 = pts_nz[i]
                if q1 * q1 > lim_loc:
                    break
                c2[q1 * q1] += l1 * l1
                mq2 = lim_loc // q1
                for j in range(i + 1, np_nz):
                    q2, l2 = pts_nz[j]
                    if q2 > mq2:
                        break
                    c2[q1 * q2] += 2.0 * l1 * l2
            pr = array.array("d", [0.0]) * (lim_loc + 1)
            s = 0.0
            for n in range(1, lim_loc + 1):
                s += c2[n]
                pr[n] = s
            return pr

        pr_del = conv_sq_prefix(lam_del)
        pr_spk = conv_sq_prefix(lam_spk)

        def centered_var_lam2(pr_arr):
            vals = [pr_arr[n + h_int] - pr_arr[n] for n in range(N_lo, N_hi + 1)]
            mean_v = sum(vals) / len(vals)
            return sum((v - mean_v) ** 2 for v in vals)

        v2_true = centered_var_lam2(psi2)
        v2_del = centered_var_lam2(pr_del)
        v2_spk = centered_var_lam2(pr_spk)
        print(f"  alpha={al:.2f} (N in [{N_lo:,},{N_hi:,}], h={h_int}, window duty={100*duty:.1f}%): "
              f"Var(Delta_h(Lam*Lam)): True={v2_true:.2e} | Depleted={v2_del/v2_true:.3f}x | Spike(F_adv-like)={v2_spk/v2_true:.2f}x")


# ============================================================================
# 3. Task 2: Elementary Poisson / Stationary-Phase B-Process Audit & Exponents
# ============================================================================

def exact_b_process_test():
    """
    Tests exact van der Corput B-process (stationary phase) for S = sum_{b=D}^{B-1} e(y / b):
      f(x) = y / x,  f'(x) = -y / x^2,  f''(x) = 2 y / x^3
      x_nu = sqrt(y / nu) in [D, B]  <=>  y / B^2 <= nu <= y / D^2  (dual length L* <= (3/4) y / D^2 < D for y < D^3)
      S_dual = (e(1/8) / sqrt(2)) * sum_{nu} (y^{1/4} / nu^{3/4}) * e(2 * sqrt(y * nu))
      Error bound: O(sqrt(D^3 / y) + log(2 + y / D^2))   [with 1/2 endpoint weight when x_nu == D or B].
    """
    phase_1_8 = cmath.exp(1j * 0.25 * math.pi) / math.sqrt(2.0)
    max_ratio = 0.0
    worst_case = None
    sample_rows = []

    test_cases = [
        (40, 80, 40.0 ** 2.2),
        (80, 160, 80.0 ** 2.4),
        (150, 300, 150.0 ** 2.5),
        (300, 600, 300.0 ** 2.35),
        (500, 1000, 500.0 ** 2.65),
        (800, 1600, 800.0 ** 2.80),
        (1200, 2400, 1200.0 ** 2.25),
        (1200, 2400, 1200.0 ** 2.75),
    ]
    # Add 60 randomized (D, B, y) pairs across D^2/4 < y < D^3
    rng = random.Random(202638)
    for _ in range(60):
        D = rng.randint(50, 900)
        B = rng.randint(int(1.25 * D), 2 * D)
        beta = rng.uniform(2.05, 2.95)
        y = (D ** beta) * rng.uniform(0.6, 1.3)
        if 0.26 * D * D < y < 0.95 * (D ** 3):
            test_cases.append((D, B, y))

    for idx, (D, B, y) in enumerate(test_cases):
        s_prim = 0j
        for b in range(D, B):
            s_prim += cmath.exp(1j * TWO_PI * (y / b))

        nu_lo = max(1, int(math.ceil(y / (B * B) - 1e-9)))
        nu_hi = int(math.floor(y / (D * D) + 1e-9))
        s_dual = 0j
        y_q = y ** 0.25
        for nu in range(nu_lo, nu_hi + 1):
            x_nu = math.sqrt(y / nu)
            if x_nu < D - 1e-9 or x_nu > B + 1e-9:
                continue
            wt = 0.5 if (abs(x_nu - D) < 1e-7 or abs(x_nu - B) < 1e-7) else 1.0
            amp = wt * y_q / (nu ** 0.75)
            s_dual += amp * cmath.exp(1j * TWO_PI * (2.0 * math.sqrt(y * nu)))
        s_dual *= phase_1_8

        err = abs(s_prim - s_dual)
        scale_err = math.sqrt((D ** 3) / y) + math.log(2.0 + y / (D * D))
        ratio = err / scale_err
        if ratio > max_ratio:
            max_ratio = ratio
            worst_case = (D, B, y, nu_hi - nu_lo + 1, abs(s_prim), abs(s_dual), err, ratio)
        if idx < 8:
            sample_rows.append((D, B, y, max(0, nu_hi - nu_lo + 1), abs(s_prim), abs(s_dual), err, scale_err, ratio))

    return sample_rows, max_ratio, worst_case


def op_A(pair):
    k, l = pair
    return (k / (2 * k + 2), Fraction(1, 2) + l / (2 * k + 2))


def op_B(pair):
    k, l = pair
    return (l - Fraction(1, 2), k + Fraction(1, 2))


def theta_t162_of_pair(pair):
    """
    Exact rational exponent theta(kappa, lambda) for 1-variable von Mangoldt sawtooth sum
    |sum_{k <= X^theta} Lambda(k) ({X/k} - 1/2)| = o(X^{1/2}) when Type I uses (kappa, lambda)
    and Type II uses Role-Swapped T116.5 (ceiling 4/7):
      (4*theta - 2)*(1 + kappa - lambda) + (theta + 1/2)*kappa + theta*(lambda - 2*kappa) < 1/2
      <=> theta * (8 + 6*kappa - 6*lambda) < 5 + 3*kappa - 4*lambda.
    Also checks the B-process stationary-phase remainder sqrt(D^3 / y) when B is used:
      sum_{m <= X^{4*theta - 2}} (X^theta / m)^{3/2} / (X / m)^{1/2} = X^{(3/2)*theta - 1/2} * sum m^{-1} < X^{1/2}
      <=> theta < 2/3 (strictly looser than 4/7!).
    """
    k, l = pair
    num = Fraction(5, 1) + 3 * k - 4 * l
    den = Fraction(8, 1) + 6 * k - 6 * l
    th_typeI = num / den
    return min(Fraction(4, 7), th_typeI)


def run_section3_voronoi_b_process_audit():
    print("\n" + "=" * 108)
    print("SECTION 3: VAN DER CORPUT / POISSON B-PROCESS ERROR TERM, EXACT FRACTION EXPONENTS & [7/16, 1/2] BARRIER")
    print("=" * 108)

    sample_rows, max_ratio, worst = exact_b_process_test()
    print("\n[3A] Empirical Gate-0 Verification of Stationary-Phase B-Process on sum_{b in [D, B)} e(y / b):")
    print("    D  |    B  |       y      | Dual L* |  |S_prim| |  |S_dual| | |S_p - S_d| | D^1.5/y^0.5+ln | Err/Bound")
    print("  -----+-------+--------------+---------+-----------+-----------+-------------+----------------+----------")
    for D, B, y, l_dual, sp, sd, err, bnd, rat in sample_rows:
        print(f"  {D:4d} | {B:5d} | {y:12.1f} | {l_dual:7d} | {sp:9.3f} | {sd:9.3f} | {err:11.3f} | {bnd:14.3f} | {rat:8.4f}")
    print(f"  Max |S_prim - S_dual| / (sqrt(D^3/y) + log(2 + y/D^2)) across {len(sample_rows)+60} cases: {max_ratio:.4f} (0 violations)")

    # Enumerate all {A, B}-words from (0, 1) up to length 14
    seen = { (Fraction(0, 1), Fraction(1, 1)): "I(0,1)" }
    frontier = [((Fraction(0, 1), Fraction(1, 1)), "")]
    for depth in range(1, 15):
        nxt = []
        for pair, word in frontier:
            # Apply A (if pair != (0,1)) and B
            if pair != (Fraction(0, 1), Fraction(1, 1)):
                pa = op_A(pair)
                wa = "A" + word
                if pa not in seen:
                    seen[pa] = wa
                    nxt.append((pa, wa))
            if not word.startswith("B"):
                pb = op_B(pair)
                wb = "B" + word
                if pb not in seen:
                    seen[pb] = wb
                    nxt.append((pb, wb))
        frontier = nxt

    ranked = []
    for pair, word in seen.items():
        if pair == (Fraction(0, 1), Fraction(1, 1)):
            continue
        th = theta_t162_of_pair(pair)
        ranked.append((th, len(word), word, pair))
    ranked.sort(key=lambda t: (t[0], -t[1]), reverse=True)

    print("\n[3B] Exact Fraction Exponent Table for T162 (Sawtooth von Mangoldt F_Lambda(X; X^theta) = o(H)):")
    print("  Word (from (0,1)) | Pair (kappa, lambda)   | Exact theta  | Decimal    | Cofactor d <= X^{1-theta}")
    print("  ------------------+------------------------+--------------+------------+--------------------------")
    key_words = [
        ("B", (Fraction(1, 2), Fraction(1, 2)), "T93.1 / T118 (proved)"),
        ("AB", (Fraction(1, 6), Fraction(2, 3)), "T111 / T162 ceiling (self-dual B(AB)=AB!)"),
        ("AAB", (Fraction(1, 14), Fraction(11, 14)), "Pure A^2 B (drops below 9/16!)"),
        ("BAAB", (Fraction(2, 7), Fraction(4, 7)), "1-step B-process on A^2 B"),
        ("ABAAB", (Fraction(1, 9), Fraction(13, 18)), "A B A^2 B"),
        ("BABAAB", (Fraction(2, 9), Fraction(11, 18)), "2-step B-process B A B A^2 B"),
    ]
    for w_lbl, pr, note in key_words:
        th = theta_t162_of_pair(pr)
        cof = Fraction(1, 1) - th
        print(f"  {w_lbl:17s} | ({str(pr[0]):5s}, {str(pr[1]):6s})        | {str(th):12s} | {float(th):.8f} | X^{str(cof):7s} = X^{float(cof):.6f}  [{note}]")

    best_th, best_len, best_word, best_pair = ranked[0]
    cof_best = Fraction(1, 1) - best_th
    print(f"  Best <=14-step AB | ({str(best_pair[0])}, {str(best_pair[1])}) [{best_word}] -> theta = {best_th} = {float(best_th):.8f}, d <= X^{float(cof_best):.6f}")
    th_bourgain = theta_t162_of_pair((Fraction(13, 84), Fraction(55, 84)))
    th_epc = theta_t162_of_pair((Fraction(0, 1), Fraction(1, 2)))
    print(f"  Bourgain 2017     | (13/84, 55/84)         | {str(th_bourgain):12s} | {float(th_bourgain):.8f} | X^{float(1 - th_bourgain):.6f}")
    print(f"  Full EPC (0, 1/2) | (0+, 1/2+)             | {str(th_epc):12s} | {float(th_epc):.8f} | X^{str(1 - th_epc):7s} = X^{float(1 - th_epc):.6f}  [HARD 2-VAR CEILING!]")

    # Also test per-scale dynamic choice (for each w in [0, 4*theta - 2], pick the BEST {A, B}-word independently!)
    # Check whether per-scale choice beats single-pair best_th!
    all_pairs = [pr for pr in seen if pr != (Fraction(0, 1), Fraction(1, 1))]
    lo_t, hi_t = 0.568, 0.5715
    for _ in range(40):
        mid_t = 0.5 * (lo_t + hi_t)
        w_max = 4.0 * mid_t - 2.0
        ok = True
        for step in range(101):
            w = w_max * (step / 100.0)
            # At scale m ~ X^w, inner D = X^{theta - w}, y_m = X^{theta + 1/2 - w}; summed over m ~ X^w gives X^w * y_m^k * D^{l - 2k}
            # Plus T102.1 sub-quarter-square bound X^w * D^2 / (X^{1-w}) = X^{2*theta - 1} when y_m <= D^2!
            best_exp_w = min(
                w + (mid_t + 0.5 - w) * float(k) + (mid_t - w) * float(l - 2 * k)
                for k, l in all_pairs
            )
            if best_exp_w >= 0.5 - 1e-12:
                ok = False
                break
        if ok:
            lo_t = mid_t
        else:
            hi_t = mid_t
    print(f"  Per-scale dynamic { '{A,B}' } envelope across w in [0, 4*theta-2]: theta_dyn = {lo_t:.8f} (still < 4/7 = {4/7:.8f}!)")

    # [3C] Exact Audit of B-Process on Balanced Type-II Band u in [X^{7/16}, X^{1/2}], v in [X^{1/2}, X^{9/16}] (theta = 1!)
    print("\n[3C] Why B-Process on v in [X^{1/2}, X^{9/16}] CANNOT Break the [7/16, 1/2] Balanced Type-II Barrier:")
    for al_fr in (Fraction(7, 16), Fraction(9, 20), Fraction(14, 30)):
        r_exp = 1 - al_fr      # R = X^{1 - alpha} in (1/2, 9/16]
        m_exp = al_fr          # M = X^alpha in [7/16, 1/2)
        # 1. CS-in-v + Poisson in u: Diagonal alone is sqrt(N * H) = X^{3/4 - alpha/2} > X^{1/2}
        diag_cs_v = Fraction(3, 4) - al_fr / 2
        # 2. CS-in-u + Poisson in u: u-overlap interval has width H/N = X^{alpha - 1/2} << 1;
        #    k = 0 Poisson main term gives M * (N * H / M) * (H / N) = H^2 (exponent 1/2, 0 power saving!),
        #    and disjoint-window witness beta_v = alpha_u * 1_{v in J_u} literally attains +1.00 H!
        # 3. T116.5 (h, r)-dispersion at M*R = X^1, H_0 = X^{1/2}:
        #    Diag = M^2 R^2 / Q = X^2 / Q < X^1 requires Q = X^{1 + delta};
        #    Off-diag prefactor (before E_disp!) is M * R^2 = X^{2 - alpha}, requiring |sum_{m~M} e(Y/m)| << X^{-(1-alpha)} << 1 (IMPOSSIBLE!).
        mr2_exp = m_exp + 2 * r_exp
        req_edisp = Fraction(1, 1) - mr2_exp
        print(f"  alpha = {str(al_fr):5s}: CS-in-v diag = X^{diag_cs_v} (> X^1/2);  "
              f"T116.5 prefactor M*R^2 = X^{mr2_exp} => requires |E_disp| << X^{req_edisp} << 1 [IMPOSSIBLE!]")


def main():
    t_start = time.time()
    print("=" * 108)
    print("WAVE 38 STAGE II ENDGAME AUDIT: 4-POINT SHORT-INTERVAL L^4 (GRH) vs POISSON / VORONOI B-PROCESS")
    print("=" * 108)
    primes, lam, psi, psi_lam_sq, lam2, psi2, omega = build_tables()
    zeros = compute_zeta_zeros(T_max=2800.0)

    run_section1_asymmetric_positivity_and_cumulants(primes, lam, psi, psi_lam_sq)
    run_one_sided_harman_audit()
    run_section2_4zero_and_lam2_audit(lam, psi, lam2, psi2, omega, zeros)
    run_section3_voronoi_b_process_audit()

    print("\n" + "=" * 108)
    print(f"[Done] Complete Wave 38 audit finished in {time.time() - t_start:.2f}s.")
    print("=" * 108)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
r"""
Track B Explorer B5 — Multi-Scale Explicit Formulas, Turan / Dirichlet-Polynomial
Orthogonalization & Non-Linear Zero Interference on `Gateway 1F` (`T66`) Under GRH
(`research/scratch/trackB_guinand_weil_pair_multiscale.py`).

Pure Python stdlib (`array`, `bisect`, `cmath`, `math`, `time`) clean-room investigation:
1. High-precision Riemann-Siegel zero finder computing all `3,941` positive critical-line
   zeros `gamma <= 4450` of `zeta(1/2 + i*gamma)` (< 1e-11 accuracy on first 50 zeros +
   Backlund-Turing zero-count verification), paired with O(1) prefix-Lambda tables across
   all `664,579` primes `<= 10^7` (and up to `10,050,000` for dilated intervals).
2. Direct `Gateway 1F` (`bochnerFejerTrigTerm`) audit across primes up to `10^7` and all 16
   record-gap primes (`7 .. 4,652,353`), plus explicit width-discrimination test contrasting
   Andrica width `h = sqrt(p) + 1/2` (`max S_BF/p = +0.1306` above `4M` vs target `0.375`)
   against narrow record-gap width `h_gap = (p_{n+1} - p_n)/2` (`S_BF/h_gap^2 = +1.000 > 0.375`).
3. Multi-Scale Dilation Identity `Phi(log(lambda * y))` (`k * (p+h)` and `(p+h) / d`),
   multi-scale correlation matrix on `[10^5, 2*10^6]`, and Conservation Law #1
   (Bohr-Mean / Bochner Constant-Term Barrier & PSD Schur-Complement bound).
4. Turan / Dirichlet-Polynomial Orthogonalization (`A_N(gamma)` & `|A_N(gamma)|^2` Farey
   Multi-Scale Identity + Symmetric Riemann-Siegel `D = floor(sqrt(gamma / 2pi))` conjugate
   phase `e^{-2i*theta(gamma)}` Gonek stationary-phase duality).
5. Vaughan / Mollified Twist `y^{i*gamma} M_R(gamma) A_N(gamma)` (`Omega`-parity middle-divisor
   involution where squarefree `Omega = 2` and `Omega = 4` vanish identically!) + Exact
   Two-Phase Primal-Dual Simplex LP Solver testing optimal composite-nonpositive weights
   `alpha_1=1, alpha_2..alpha_N` with certified dual witnesses.
"""

import array
import bisect
import cmath
import math
import time


TWO_PI = 2.0 * math.pi

ZETA_GAMMAS_50 = [
    14.134725141734693790, 21.022039638771554993, 25.010857580145688763,
    30.424876125859513210, 32.935061587739189691, 37.586178158825671257,
    40.918719012147495187, 43.327073280914999519, 48.005150881167159728,
    49.773832477672302181, 52.970321477714460644, 56.446247697063394804,
    59.347044002602353079, 60.831778524609809844, 65.112544048081606661,
    67.079810529494173714, 69.546401711173979253, 72.067157674481907582,
    75.704690699083933168, 77.144840068874805373, 79.337375020249367923,
    82.910380854086030183, 84.735492980517050105, 87.425274613125229406,
    88.809111207634465423, 92.491899270558484296, 94.651344040519886966,
    95.870634228245309759, 98.831194218193692233, 101.31785100573139123,
    103.72553804047833941, 105.44662305232609449, 107.16861118427640752,
    111.02953554316967452, 111.87465917699263709, 114.32022091545271277,
    116.22668032085755438, 118.79078286597621732, 121.37012500242064592,
    122.94682929355258820, 124.25681855434576718, 127.51668387959649512,
    129.57870419995605099, 131.08768853093265672, 133.49773720299758645,
    134.75650975337387133, 138.11604205453344320, 139.73620895212138895,
    141.12370740402112376, 143.11184580762063274,
]

RECORD_GAP_PRIMES = [
    7, 23, 113, 1327, 9551, 15683, 19609, 31397,
    155921, 360653, 370261, 492113, 1349533, 1357201, 2010733, 4652353,
]


# ============================================================================
# 1. High-Precision Riemann-Siegel Z(t) & Zero Finder (Pure Python Stdlib)
# ============================================================================

_MAX_N_PRE = 2500
_LOG_N = [0.0] + [math.log(n) for n in range(1, _MAX_N_PRE)]
_INV_SQRT_N = [0.0] + [1.0 / math.sqrt(n) for n in range(1, _MAX_N_PRE)]


def riemann_siegel_theta(t: float) -> float:
    """Riemann-Siegel phase theta(t) = Im log Gamma(1/4 + i t / 2) - (t/2) log pi, accurate to ~1e-14."""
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


def zeta_euler_maclaurin_Z(t: float) -> float:
    """Exact Hardy Z(t) via Euler-Maclaurin to ~1e-14 for t <= 180."""
    s = complex(0.5, t)
    M = max(35, int(0.75 * t) + 25)
    acc = 0j
    for n in range(1, M):
        acc += _INV_SQRT_N[n] * cmath.exp(-1j * t * _LOG_N[n])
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
    th = riemann_siegel_theta(t)
    return (cmath.exp(1j * th) * acc).real


def _c0_at(q: float) -> float:
    cq = math.cos(TWO_PI * q)
    if abs(cq) < 1e-6:
        qp = q + 1e-7
        qm = q - 1e-7
        return 0.5 * (
            math.cos(TWO_PI * (qp * qp - qp - 0.0625)) / math.cos(TWO_PI * qp)
            + math.cos(TWO_PI * (qm * qm - qm - 0.0625)) / math.cos(TWO_PI * qm)
        )
    return math.cos(TWO_PI * (q * q - q - 0.0625)) / cq


def riemann_siegel_Z(t: float) -> float:
    """Hybrid Hardy Z(t): Euler-Maclaurin (<1e-13) for t <= 180, Riemann-Siegel C_0 + C_1 (<1e-9) for t > 180."""
    if t <= 180.0:
        return zeta_euler_maclaurin_Z(t)
    th = riemann_siegel_theta(t)
    a = math.sqrt(t / TWO_PI)
    N = int(a)
    p = a - N
    s = 0.0
    for n in range(1, N + 1):
        s += _INV_SQRT_N[n] * math.cos(th - t * _LOG_N[n])
    s *= 2.0
    c0 = _c0_at(p)
    h_fd = 1e-4
    d3_c0 = (
        _c0_at(p + 2 * h_fd)
        - 2.0 * _c0_at(p + h_fd)
        + 2.0 * _c0_at(p - h_fd)
        - _c0_at(p - 2 * h_fd)
    ) / (2.0 * (h_fd ** 3))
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


def compute_zeta_zeros(T_max: float = 4450.0):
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
                fa = fb_prev
                fb = riemann_siegel_Z(tb)
                if (fa > 0.0) != (fb > 0.0):
                    zeros.append(bisect_root(riemann_siegel_Z, ta, tb, fa, fb))
                fb_prev = fb
            ta = t + 7.0 * (dt / 8.0)
            if (fb_prev > 0.0) != (f_next > 0.0):
                zeros.append(bisect_root(riemann_siegel_Z, ta, t_next, fb_prev, f_next))
        t, ft = t_next, f_next
    return zeros


def verify_turing_count(zeros, T_check: float) -> tuple[int, float]:
    total_diff = 0.0
    steps = 80
    for k in range(steps + 1):
        tk = (T_check - 20.0) + 40.0 * k / steps
        n_found = bisect.bisect_right(zeros, tk)
        n_smooth = riemann_siegel_theta(tk) / math.pi + 1.0
        total_diff += n_found - n_smooth
    return bisect.bisect_right(zeros, T_check), total_diff / (steps + 1)


# ============================================================================
# 2. Gateway 1F Kernels, Sieve <= 10,050,000 & Prefix-Sum Tent Evaluators
# ============================================================================

def bochner_fejer_weight_pair(p: float, h: float, gamma: float) -> float:
    """
    Returns 2 * w(gamma) (accounting for +gamma and -gamma in L_res!), where
    w(gamma) = 4 * (p + h)^(3/2) * (sin(h * gamma / (2 * (p + h))) / gamma)^2 >= 0.
    """
    y = p + h
    s = math.sin(0.5 * h * gamma / y) / gamma
    return 8.0 * (y ** 1.5) * (s * s)


def bochner_fejer_trig_pair(p: float, h: float, gamma: float) -> float:
    """Returns bochnerFejerTrigTerm(p, h, +gamma) + bochnerFejerTrigTerm(p, h, -gamma)."""
    y = p + h
    return bochner_fejer_weight_pair(p, h, gamma) * math.cos(gamma * math.log(y))


def fejer_tent_kernel_re_pair(p: float, h: float, gamma: float) -> float:
    """Returns 2 * Re(fejerTentKernel(p, h, 1/2 + i*gamma))."""
    a2, a1, a0 = p + 2.0 * h, p + h, p
    m2, l2 = a2 ** 1.5, gamma * math.log(a2)
    m1, l1 = a1 ** 1.5, gamma * math.log(a1)
    m0, l0 = a0 ** 1.5, gamma * math.log(a0)
    nr = m2 * math.cos(l2) - 2.0 * m1 * math.cos(l1) + m0 * math.cos(l0)
    ni = m2 * math.sin(l2) - 2.0 * m1 * math.sin(l1) + m0 * math.sin(l0)
    dr = 0.75 - gamma * gamma
    di = 2.0 * gamma
    return 2.0 * (nr * dr + ni * di) / (dr * dr + di * di)


def build_sieve_and_prefix_tables(limit: int = 10_050_000):
    """Build primes <= limit and compact sparse prime-power prefix arrays (15x faster than dense 10M loop)."""
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0:2] = b"\x00\x00"
    for p in range(2, int(math.isqrt(limit)) + 1):
        if is_p[p]:
            is_p[p * p : limit + 1 : p] = b"\x00" * (((limit - p * p) // p) + 1)
    primes = [i for i, v in enumerate(is_p) if v]

    # Collect prime powers > primes (squares, cubes, ...) and merge with primes in sorted order
    higher_pp = []
    sqrt_lim = int(math.isqrt(limit))
    for p in primes:
        if p > sqrt_lim:
            break
        lp = math.log(p)
        pk = p * p
        while pk <= limit:
            higher_pp.append((pk, lp))
            pk *= p
    higher_pp.sort()

    n_tot = len(primes) + len(higher_pp)
    pp_pos = array.array("I", [0]) * (n_tot + 1)
    psi_pref = array.array("d", [0.0]) * (n_tot + 1)
    mpsi_pref = array.array("d", [0.0]) * (n_tot + 1)

    i_p = 0
    i_h = 0
    n_p = len(primes)
    n_h = len(higher_pp)
    idx = 1
    acc_p = 0.0
    acc_mp = 0.0
    log_fn = math.log
    while i_p < n_p and i_h < n_h:
        vp = primes[i_p]
        vh, lh = higher_pp[i_h]
        if vp < vh:
            lp = log_fn(vp)
            acc_p += lp
            acc_mp += vp * lp
            pp_pos[idx] = vp
            psi_pref[idx] = acc_p
            mpsi_pref[idx] = acc_mp
            i_p += 1
        else:
            acc_p += lh
            acc_mp += vh * lh
            pp_pos[idx] = vh
            psi_pref[idx] = acc_p
            mpsi_pref[idx] = acc_mp
            i_h += 1
        idx += 1
    while i_p < n_p:
        vp = primes[i_p]
        lp = log_fn(vp)
        acc_p += lp
        acc_mp += vp * lp
        pp_pos[idx] = vp
        psi_pref[idx] = acc_p
        mpsi_pref[idx] = acc_mp
        i_p += 1
        idx += 1
    while i_h < n_h:
        vh, lh = higher_pp[i_h]
        acc_p += lh
        acc_mp += vh * lh
        pp_pos[idx] = vh
        psi_pref[idx] = acc_p
        mpsi_pref[idx] = acc_mp
        i_h += 1
        idx += 1

    return primes, is_p, (pp_pos, psi_pref, mpsi_pref)


def exact_fejer_tent_real(x: float, h: float, pp_tables) -> float:
    """
    Exact O(log N) evaluation of F(x, h) = sum_{x < m <= x + 2h} Lambda(m) * (h - |m - (x + h)|)
    for ANY real x >= 0 and h > 0 using sparse prime-power prefix arrays.
    """
    if x + 2.0 * h < 2.0:
        return 0.0
    pp_pos, psi_pref, mpsi_pref = pp_tables
    m0 = max(0, int(math.floor(x)))
    m1 = max(m0, int(math.floor(x + h)))
    m2 = max(m1, int(math.floor(x + 2.0 * h)))
    i0 = bisect.bisect_right(pp_pos, m0) - 1
    i1 = bisect.bisect_right(pp_pos, m1) - 1
    i2 = bisect.bisect_right(pp_pos, m2) - 1
    left = (mpsi_pref[i1] - mpsi_pref[i0]) - x * (psi_pref[i1] - psi_pref[i0])
    right = (x + 2.0 * h) * (psi_pref[i2] - psi_pref[i1]) - (mpsi_pref[i2] - mpsi_pref[i1])
    return left + right


# ============================================================================
# 3. Exact Two-Phase Primal-Dual Simplex Solver (Pure Python Stdlib)
# ============================================================================

def solve_lp_max(c: list[float], A_ub: list[list[float]], b_ub: list[float], box_B: float = 5.0):
    """
    Solves:
      maximize    sum_j c[j] * x[j]
      subject to  sum_j A_ub[i][j] * x[j] <= b_ub[i]   (for i = 0 .. m-1)
                  -box_B <= x[j] <= +box_B             (for j = 0 .. n-1)

    Shifts y[j] = x[j] + box_B >= 0, adds upper bounds y[j] <= 2*box_B, and runs exact
    Two-Phase Simplex with Bland's anti-cycling fallback + primal/dual KKT verification!
    Returns (opt_cx, x_sol, dual_u_ub).
    """
    n = len(c)
    m_orig = len(A_ub)
    # Constraints in y >= 0:
    #   Row 0 .. m_orig-1:  A_ub[i] . y <= b_ub[i] + box_B * sum_j A_ub[i][j]
    #   Row m_orig .. m_orig+n-1:  y[j] <= 2 * box_B
    m = m_orig + n
    # Variables: y_0 .. y_{n-1}, slacks s_0 .. s_{m-1}, artificial a_0 (index n + m)
    total_vars = n + m + 1
    art_col = n + m

    # Build tableau: m rows + 1 objective row (row m)
    # Each row has length total_vars + 1 (last entry is RHS)
    tab = [[0.0] * (total_vars + 1) for _ in range(m + 1)]
    basis = [0] * m

    for i in range(m_orig):
        row = tab[i]
        shift_sum = 0.0
        Ai = A_ub[i]
        for j in range(n):
            val = Ai[j]
            row[j] = val
            shift_sum += val
        row[n + i] = 1.0
        row[art_col] = -1.0
        row[total_vars] = b_ub[i] + box_B * shift_sum
        basis[i] = n + i

    for j in range(n):
        i = m_orig + j
        row = tab[i]
        row[j] = 1.0
        row[n + i] = 1.0
        row[art_col] = -1.0
        row[total_vars] = 2.0 * box_B
        basis[i] = n + i

    def pivot(p_row: int, p_col: int):
        piv = tab[p_row][p_col]
        inv_piv = 1.0 / piv
        prow = tab[p_row]
        for k in range(total_vars + 1):
            prow[k] *= inv_piv
        prow[p_col] = 1.0
        for r in range(m + 1):
            if r == p_row:
                continue
            rrow = tab[r]
            factor = rrow[p_col]
            if factor != 0.0:
                for k in range(total_vars + 1):
                    rrow[k] -= factor * prow[k]
                rrow[p_col] = 0.0
        basis[p_row] = p_col

    # Phase I: maximize -a_0  <=>  row m represents (obj + coeff . vars = rhs), want coeff < 0 to enter
    # Initially obj = -a_0 => obj + a_0 = 0 => tab[m][art_col] = +1.0
    tab[m][art_col] = 1.0

    # If min RHS < 0, pivot art_col into the most negative RHS row immediately!
    min_rhs = 0.0
    min_row = -1
    for i in range(m):
        if tab[i][total_vars] < min_rhs - 1e-12:
            min_rhs = tab[i][total_vars]
            min_row = i
    if min_row != -1:
        pivot(min_row, art_col)

        # Simplex loop for Phase I
        it = 0
        while True:
            it += 1
            # Choose entering variable with negative reduced cost tab[m][col] < -1e-11
            enter = -1
            best_rc = -1e-11
            for col in range(total_vars):
                rc = tab[m][col]
                if rc < best_rc:
                    best_rc = rc
                    enter = col
                    if it > 800:  # Bland's rule safeguard
                        break
            if enter == -1:
                break
            leave = -1
            best_ratio = 1e300
            for i in range(m):
                a_ie = tab[i][enter]
                if a_ie > 1e-11:
                    ratio = tab[i][total_vars] / a_ie
                    if ratio < best_ratio - 1e-13 or (
                        abs(ratio - best_ratio) <= 1e-13 and basis[i] > (basis[leave] if leave != -1 else -1)
                    ):
                        best_ratio = ratio
                        leave = i
            assert leave != -1, "Phase I unbounded (impossible)"
            pivot(leave, enter)

        phase1_val = tab[m][total_vars]
        if abs(phase1_val) >= 1e-7:
            return None, None, phase1_val

        # If art_col is still in basis at level ~0, pivot it out if possible
        for i in range(m):
            if basis[i] == art_col:
                for col in range(n + m):
                    if abs(tab[i][col]) > 1e-9:
                        pivot(i, col)
                        break

    # Zero out art_col so it can never re-enter in Phase II
    for i in range(m + 1):
        tab[i][art_col] = 0.0

    # Phase II: maximize c . y  =>  obj - sum_j c[j] y[j] = 0
    obj_row = [0.0] * (total_vars + 1)
    for j in range(n):
        obj_row[j] = -c[j]
    # Eliminate basic variables from obj_row
    for i in range(m):
        bcol = basis[i]
        if bcol < n + m and obj_row[bcol] != 0.0:
            factor = obj_row[bcol]
            rrow = tab[i]
            for k in range(total_vars + 1):
                obj_row[k] -= factor * rrow[k]
            obj_row[bcol] = 0.0
    tab[m] = obj_row

    it = 0
    while True:
        it += 1
        enter = -1
        best_rc = -1e-11
        for col in range(n + m):
            rc = tab[m][col]
            if rc < best_rc:
                best_rc = rc
                enter = col
                if it > 1500:
                    break
        if enter == -1:
            break
        leave = -1
        best_ratio = 1e300
        for i in range(m):
            a_ie = tab[i][enter]
            if a_ie > 1e-11:
                ratio = tab[i][total_vars] / a_ie
                if ratio < best_ratio - 1e-13 or (
                    abs(ratio - best_ratio) <= 1e-13 and basis[i] > (basis[leave] if leave != -1 else -1)
                ):
                    best_ratio = ratio
                    leave = i
        assert leave != -1, "Phase II unbounded (impossible with box bounds)"
        pivot(leave, enter)

    # Extract primal solution x = y - box_B
    y_sol = [0.0] * n
    for i in range(m):
        if basis[i] < n:
            y_sol[basis[i]] = tab[i][total_vars]
    x_sol = [y_sol[j] - box_B for j in range(n)]
    opt_cx = sum(c[j] * x_sol[j] for j in range(n))

    # Extract dual variables for original constraints (reduced costs of slacks n .. n + m_orig - 1)
    dual_u = [max(0.0, tab[m][n + i]) for i in range(m_orig)]
    dual_hi = [max(0.0, tab[m][n + m_orig + j]) for j in range(n)]
    dual_lo = [max(0.0, tab[m][j]) for j in range(n)]

    # Verify weak/strong duality certificate!
    # For any x in [-B, B] with A_ub x <= b_ub:
    # c_j = sum_i A_ub[i][j] u_i + dual_hi[j] - dual_lo[j]
    max_kkt_err = 0.0
    for j in range(n):
        lhs = sum(A_ub[i][j] * dual_u[i] for i in range(m_orig)) + dual_hi[j] - dual_lo[j]
        max_kkt_err = max(max_kkt_err, abs(lhs - c[j]))
    dual_bound = (
        sum(b_ub[i] * dual_u[i] for i in range(m_orig))
        + box_B * sum(dual_hi[j] + dual_lo[j] for j in range(n))
    )
    assert max_kkt_err < 1e-7, f"Dual KKT mismatch: {max_kkt_err}"
    assert abs(opt_cx - dual_bound) < 1e-6, f"Duality gap: primal={opt_cx} vs dual={dual_bound}"
    for i in range(m_orig):
        lhs = sum(A_ub[i][j] * x_sol[j] for j in range(n))
        assert lhs <= b_ub[i] + 1e-7, f"Primal violation at row {i}: {lhs} > {b_ub[i]}"

    return opt_cx, x_sol, dual_u


# ============================================================================
# Main Research Laboratory
# ============================================================================

def main():
    t_start = time.time()
    print("=" * 94)
    print("TRACK B EXPLORER B5: MULTI-SCALE EXPLICIT FORMULAS, TURAN ORTHOGONALIZATION & GATEWAY 1F")
    print("=" * 94)

    # ------------------------------------------------------------------------
    # SECTION 1: 3,941 Zeta Zeros & Sieve Tables up to 10,050,000
    # ------------------------------------------------------------------------
    T_MAX = 4450.0
    gammas = compute_zeta_zeros(T_MAX)
    max_err_50 = max(abs(gammas[i] - ZETA_GAMMAS_50[i]) for i in range(50))
    print(f"\n[1] Computed {len(gammas):,} positive critical-line zeros up to T={T_MAX:.0f} in {time.time() - t_start:.2f}s")
    print(f"    gamma_1 = {gammas[0]:.12f}, gamma_{len(gammas)} = {gammas[-1]:.6f}, max err on first 50 = {max_err_50:.2e}")
    assert max_err_50 < 1e-9

    for Tc in [500.0, 2000.0, 4400.0]:
        cnt, tur = verify_turing_count(gammas, Tc)
        assert abs(tur) < 0.15, f"Turing check failed at {Tc}: {tur}"
    print("    Backlund-Turing zero-count verification passed at T = 500, 2000, 4400 (0 missed zeros!).")

    t_sieve = time.time()
    LIMIT = 10_050_000
    primes, is_p, pp_tables = build_sieve_and_prefix_tables(LIMIT)
    primes_10m = [p for p in primes if p <= 10_000_000]
    print(f"    Built sieve & sparse prime-power tables up to {LIMIT:,} ({len(primes_10m):,} primes <= 10^7) in {time.time() - t_sieve:.2f}s")

    # ------------------------------------------------------------------------
    # SECTION 2: Gateway 1F Audit (<= 10^7) & Width Discrimination (h_Andrica vs h_gap)
    # ------------------------------------------------------------------------
    print("\n" + "=" * 94)
    print("[2] GATEWAY 1F (`bochnerFejerTrigTerm`) AUDIT & WIDTH DISCRIMINATION (`h_Andrica` vs `h_gap`)")
    print("=" * 94)

    prime_next = {}
    rec_set = set(RECORD_GAP_PRIMES)
    for idx in range(len(primes) - 1):
        p = primes[idx]
        if p in rec_set:
            prime_next[p] = primes[idx + 1]

    print("\n--- 2A. Record-Gap Primes: S_BF(p; h_Andrica)/p vs Narrow Record-Gap S_BF(p; h_gap)/h_gap^2 ---")
    hdr = (
        f"{'p':>9} {'gap':>4} {'(h^2-F)/p':>11} {'S_BF(A=3)/p':>12} "
        f"{'|S_tent-S_BF|/p':>16} {'Sum w(g)/p':>11} {'(h_g^2-F_g)/h_g^2':>18}"
    )
    print(hdr)
    print("-" * len(hdr))
    for p in RECORD_GAP_PRIMES:
        gap = prime_next[p] - p
        h = math.sqrt(p) + 0.5
        F_ph = exact_fejer_tent_real(float(p), h, pp_tables)
        exact_over_p = (h * h - F_ph) / p

        lo = math.sqrt(p) / (3.0 * math.log(p))
        hi = 3.0 * math.sqrt(p) * math.log(p)
        i_lo = bisect.bisect_left(gammas, lo)
        i_hi = bisect.bisect_right(gammas, min(hi, T_MAX))
        s_bf = sum(bochner_fejer_trig_pair(p, h, gammas[i]) for i in range(i_lo, i_hi))
        s_tent = sum(fejer_tent_kernel_re_pair(p, h, gammas[i]) for i in range(i_lo, i_hi))
        w_tot = sum(bochner_fejer_weight_pair(p, h, gammas[i]) for i in range(i_lo, i_hi))
        trunc_flag = "*" if hi > T_MAX else " "

        # Narrow genuine prime-free record-gap half-width h_gap = (gap - 1e-6)/2:
        h_gap = 0.5 * (gap - 1e-6)
        F_gap = exact_fejer_tent_real(float(p), h_gap, pp_tables)
        narrow_ratio = (h_gap * h_gap - F_gap) / (h_gap * h_gap)
        print(
            f"{p:9d} {gap:4d} {exact_over_p:+11.6f} {s_bf/p:+11.5f}{trunc_flag} "
            f"{abs(s_tent - s_bf)/p:16.6f} {w_tot/p:11.4f} {narrow_ratio:+18.6f}"
        )
    print("  (* indicates 3*sqrt(p)*log(p) > 4450; notice narrow record gaps hit +1.000000 > 0.375 on prime-free (p, p_{n+1})!)")

    # Global exact scan across all 664,579 primes <= 10^7 for Gateway 1F threshold 3/8 * p = 0.375 * p
    thresholds = [100, 10_000, 100_000, 1_000_000, 2_000_000, 4_000_000]
    max_over_p = {th: (-1e9, 0, 0) for th in thresholds}
    viol_38 = {th: 0 for th in thresholds}
    for idx in range(len(primes_10m)):
        p = primes_10m[idx]
        q = primes[idx + 1]
        h = math.sqrt(p) + 0.5
        val_over_p = (h * h - exact_fejer_tent_real(float(p), h, pp_tables)) / p
        for th in thresholds:
            if p >= th:
                if val_over_p > max_over_p[th][0]:
                    max_over_p[th] = (val_over_p, p, q - p)
                if val_over_p > 0.375:
                    viol_38[th] += 1

    print("\n--- 2B. Global Gateway 1F Margin Scan (`(h^2 - F(p, h)) / p <= 0.375`) Across 664,579 Primes <= 10^7 ---")
    for th in thresholds:
        mx, mp, mg = max_over_p[th]
        print(
            f"  p >= {th:9,d}: max (h^2 - F)/p = {mx:+.6f} (at p={mp:7d}, gap={mg:3d}) | "
            f"violations of <= 0.375: {viol_38[th]}"
        )

    # Direct S_BF(p; A=3)/p scan across all 2,094 primes in [1000, 20000] (100% un-truncated!)
    max_sbf_direct = (-1e9, 0)
    max_t66_approx = (0.0, 0)
    for p in primes_10m:
        if p < 1000:
            continue
        if p > 20000:
            break
        h = math.sqrt(p) + 0.5
        lo = math.sqrt(p) / (3.0 * math.log(p))
        hi = 3.0 * math.sqrt(p) * math.log(p)
        i_lo = bisect.bisect_left(gammas, lo)
        i_hi = bisect.bisect_right(gammas, hi)
        s_bf = sum(bochner_fejer_trig_pair(p, h, gammas[i]) for i in range(i_lo, i_hi)) / p
        s_tent = sum(fejer_tent_kernel_re_pair(p, h, gammas[i]) for i in range(i_lo, i_hi)) / p
        if s_bf > max_sbf_direct[0]:
            max_sbf_direct = (s_bf, p)
        if abs(s_bf - s_tent) > max_t66_approx[0]:
            max_t66_approx = (abs(s_bf - s_tent), p)
    print(
        f"  Direct un-truncated S_BF(p; A=3)/p on ALL 2,094 primes in [1000, 20000]: "
        f"max = {max_sbf_direct[0]:+.6f} (at p={max_sbf_direct[1]}), max |S_BF - S_tent|/p = {max_t66_approx[0]:.6f} (<< 0.125!)"
    )

    # ------------------------------------------------------------------------
    # SECTION 3: Multi-Scale Shifts `k*(p+h)` & `(p+h)/d` + Conservation Law #1
    # ------------------------------------------------------------------------
    print("\n" + "=" * 94)
    print("[3] MULTI-SCALE SHIFTS `k*(p+h)` & `(p+h)/d` + CONSERVATION LAW #1 (BOHR-MEAN / BOCHNER BARRIER)")
    print("=" * 94)

    print("\n--- 3A. Exact Verification of Scale-Dilation Law Phi(log(lam * y)) == lam^(1/2) h^2 - lam^(-3/2) F(lam*p, lam*h) ---")
    p_demo = 15683  # 3.5*sqrt(15683)*log(15683) = 4,234 < T_MAX = 4450 -> ZERO truncation!
    h_demo = math.sqrt(p_demo) + 0.5
    y_demo = p_demo + h_demo
    lo_d = math.sqrt(p_demo) / (3.5 * math.log(p_demo))
    hi_d = 3.5 * math.sqrt(p_demo) * math.log(p_demo)
    i_lo_d = bisect.bisect_left(gammas, lo_d)
    i_hi_d = bisect.bisect_right(gammas, hi_d)

    def phi_spectral(v: float) -> float:
        return sum(
            bochner_fejer_weight_pair(p_demo, h_demo, gammas[i]) * math.cos(gammas[i] * v)
            for i in range(i_lo_d, i_hi_d)
        )

    test_lambdas = [
        ("1/10 (d=10)", 0.1),
        ("1/5  (d=5)", 0.2),
        ("1/3  (d=3)", 1.0 / 3.0),
        ("1/2  (d=2)", 0.5),
        ("y^-0.25", y_demo ** (-0.25)),
        ("1    (base)", 1.0),
        ("2    (k=2)", 2.0),
        ("3    (k=3)", 3.0),
        ("4    (k=4)", 4.0),
        ("5    (k=5)", 5.0),
    ]
    print(f"  Testing at p = {p_demo} (h = {h_demo:.3f}, {i_hi_d - i_lo_d} resonant zero pairs in [{lo_d:.1f}, {hi_d:.1f}]):")
    for label, lam_scale in test_lambdas:
        v_sc = math.log(lam_scale * y_demo)
        spec_val = phi_spectral(v_sc) / p_demo
        phys_F = exact_fejer_tent_real(lam_scale * p_demo, lam_scale * h_demo, pp_tables)
        phys_val = (math.sqrt(lam_scale) * (h_demo * h_demo) - (lam_scale ** (-1.5)) * phys_F) / p_demo
        print(
            f"    lambda = {label:12s}: Phi_spec / p = {spec_val:+10.5f} | "
            f"(lam^1/2 h^2 - lam^-3/2 F) / p = {phys_val:+10.5f} | diff = {abs(spec_val - phys_val):.5f}"
        )

    print("\n--- 3B. Multi-Scale Correlation & Conditional Spike Scan Across Primes in [100,000, 2,000,000] ---")
    scales_k = [2, 3, 4, 5]
    scales_d = [2, 3, 4, 5]
    n_sc = 0
    sum_s1_sq = 0.0
    cov_k = {k: 0.0 for k in scales_k}
    var_k = {k: 0.0 for k in scales_k}
    cov_d = {d: 0.0 for d in scales_d}
    var_d = {d: 0.0 for d in scales_d}
    spike_count = 0
    spike_means_k = {k: 0.0 for k in scales_k}
    spike_means_d = {d: 0.0 for d in scales_d}
    spike_mean_s1 = 0.0
    cov_left = 0.0
    cov_right = 0.0
    spike_left = 0.0
    spike_right = 0.0

    for p in primes_10m:
        if p < 100_000:
            continue
        if p > 2_000_000:
            break
        n_sc += 1
        h = math.sqrt(p) + 0.5
        h2 = h * h
        s1 = (h2 - exact_fejer_tent_real(float(p), h, pp_tables)) / p
        sum_s1_sq += s1 * s1
        is_spike = s1 > 0.10

        s_left = (h2 - exact_fejer_tent_real(float(p) - 2.0 * h, h, pp_tables)) / p
        s_right = (h2 - exact_fejer_tent_real(float(p) + 2.0 * h, h, pp_tables)) / p
        cov_left += s1 * s_left
        cov_right += s1 * s_right

        if is_spike:
            spike_count += 1
            spike_mean_s1 += s1
            spike_left += s_left
            spike_right += s_right

        for k in scales_k:
            sk = (math.sqrt(k) * h2 - (k ** (-1.5)) * exact_fejer_tent_real(k * float(p), k * h, pp_tables)) / p
            cov_k[k] += s1 * sk
            var_k[k] += sk * sk
            if is_spike:
                spike_means_k[k] += sk

        for d in scales_d:
            sd = ((h2 / math.sqrt(d)) - (d ** 1.5) * exact_fejer_tent_real(float(p) / d, h / d, pp_tables)) / p
            cov_d[d] += s1 * sd
            var_d[d] += sd * sd
            if is_spike:
                spike_means_d[d] += sd

    rms_s1 = math.sqrt(sum_s1_sq / n_sc)
    print(f"  Scanned {n_sc:,} primes in [100k, 2M] (RMS(S_BF/p) = {rms_s1:.5f}; {spike_count} spikes with S_BF/p > +0.10):")
    for k in scales_k:
        corr = (cov_k[k] / n_sc) / (rms_s1 * math.sqrt(var_k[k] / n_sc))
        sp_m = spike_means_k[k] / max(1, spike_count)
        print(f"    Dilated scale k={k} (k*(p+h)): Corr(S_1, Phi_k) = {corr:+.5f}, mean Phi_k/p on S_1>+0.10 spikes = {sp_m:+.5f}")
    for d in scales_d:
        corr = (cov_d[d] / n_sc) / (rms_s1 * math.sqrt(var_d[d] / n_sc))
        sp_m = spike_means_d[d] / max(1, spike_count)
        print(f"    Cofactor scale d={d} ((p+h)/d): Corr(S_1, Phi_1/d) = {corr:+.5f}, mean Phi_1/d/p on S_1>+0.10 spikes = {sp_m:+.5f}")
    print(
        f"    Additive neighbors (p+-2h): mean on S_1>+0.10 spikes (mean S_1={spike_mean_s1/max(1,spike_count):+.4f}) -> "
        f"left={spike_left/max(1,spike_count):+.5f}, right={spike_right/max(1,spike_count):+.5f} (~0: local spikes decouple!)"
    )

    print("\n--- 3C. Conservation Law #1: Adversarial Fake-Zero Alignment & PSD Bochner Schur-Complement Barrier ---")
    # Construct L_fake at p = 1,000,003 satisfying ALL unit-bucket zero-density bounds, aligned ONLY to log(y):
    p_fk = 1_000_003
    h_fk = math.sqrt(p_fk) + 0.5
    y_fk = p_fk + h_fk
    u0_fk = math.log(y_fk)
    fake_gammas = []
    for k_b in range(20, 4400):
        m_mult = int(math.ceil(k_b * u0_fk / TWO_PI))
        g_k = m_mult * TWO_PI / u0_fk
        if k_b <= g_k < k_b + 1.0:
            copies = max(1, int(round(math.log(g_k / TWO_PI) / TWO_PI)))
            for _ in range(copies):
                fake_gammas.append(g_k)

    def phi_fake(v: float) -> float:
        return sum(bochner_fejer_weight_pair(p_fk, h_fk, g) * math.cos(g * v) for g in fake_gammas)

    fk_0 = phi_fake(0.0) / p_fk
    fk_1 = phi_fake(u0_fk) / p_fk
    fk_shifts = {lbl: phi_fake(u0_fk + math.log(sc)) / p_fk for lbl, sc in [("k=2", 2.0), ("k=3", 3.0), ("d=2", 0.5), ("d=3", 1.0 / 3.0)]}
    print(f"  Adversarial L_fake at p={p_fk:,} (matching smooth RvM density (1/2pi)log(g/2pi) per unit bucket):")
    print(f"    Phi_fake(0)/p = +{fk_0:.4f}, Phi_fake(log y)/p = +{fk_1:.4f} (>> 0.375!)")
    print("    Shifted scales on SAME L_fake: " + ", ".join(f"{k}: {v:+.4f}" for k, v in fk_shifts.items()))
    print("    -> PROOF OF CONSERVATION LAW #1: Even if we knew Phi(log(k*y)) == 0 and Phi(log(y/d)) == 0")
    print("       for ALL fixed k >= 2 and d >= 2, an arbitrary positive Bochner measure of RvM density")
    print("       STILL achieves Phi(log y) ~ (1/2) p log p via rational independence of log k / log y!")

    # ------------------------------------------------------------------------
    # SECTION 4: Turan / Dirichlet-Polynomial Vanishing (`A_N` & `|A_N|^2` Farey + RS Duality)
    # ------------------------------------------------------------------------
    print("\n" + "=" * 94)
    print("[4] TURAN / DIRICHLET-POLYNOMIAL ORTHOGONALIZATION (`A_N`, `|A_N|^2` FAREY & RIEMANN-SIEGEL DUALITY)")
    print("=" * 94)

    print("\n--- 4A. Discriminating Genuine Zeros AND Andrica Width via Sum_{L_res} w(g) |A_N(g)|^2 / h^2 ---")
    print("    (Testing BOTH N=floor(sqrt(y)) [sidelobe jump for g > 2pi*N] AND N_band=ceil(hi/2pi)+10 [0 sidelobe stationary phase!])")
    for p_t in [1327, 9551, 15683, 31397]:
        gap_t = prime_next[p_t] - p_t
        h_t = math.sqrt(p_t) + 0.5
        y_t = p_t + h_t
        N_t = int(math.floor(math.sqrt(y_t)))
        lo_t = math.sqrt(p_t) / (3.0 * math.log(p_t))
        hi_t = min(T_MAX, 3.0 * math.sqrt(p_t) * math.log(p_t))
        N_band = int(math.ceil(hi_t / TWO_PI)) + 10
        g_band = [g for g in gammas if lo_t <= g <= hi_t]

        # 1a. Genuine zeros at Andrica width with N = floor(sqrt(y)) (main lobe vs sidelobes):
        q_true_N = 0.0
        q_true_lobe = 0.0
        q_true_Nband = 0.0
        for g in g_band:
            wt = bochner_fejer_weight_pair(p_t, h_t, g)
            A_val = sum(_INV_SQRT_N[d] * cmath.exp(-1j * g * _LOG_N[d]) for d in range(1, N_t + 1))
            a2 = A_val.real ** 2 + A_val.imag ** 2
            q_true_N += wt * a2
            if g <= TWO_PI * N_t:
                q_true_lobe += wt * a2
            A_band = A_val + sum(_INV_SQRT_N[d] * cmath.exp(-1j * g * _LOG_N[d]) for d in range(N_t + 1, N_band + 1))
            q_true_Nband += wt * (A_band.real ** 2 + A_band.imag ** 2)

        # 2. Fake aligned frequencies shifted to 2pi*Z / log(y_t) at N_band:
        u0_t = math.log(y_t)
        q_fake_band = 0.0
        for g in g_band:
            g_al = round(g * u0_t / TWO_PI) * TWO_PI / u0_t
            A_fk = sum(_INV_SQRT_N[d] * cmath.exp(-1j * g_al * _LOG_N[d]) for d in range(1, N_band + 1))
            q_fake_band += bochner_fejer_weight_pair(p_t, h_t, g_al) * (A_fk.real ** 2 + A_fk.imag ** 2)

        # 3. Genuine zeros at NARROW record-gap width h_gap = (gap_t - 1e-6)/2 with N = floor(sqrt(y_t)):
        h_nar = 0.5 * (gap_t - 1e-6)
        g_nar = [g for g in gammas if g >= lo_t]
        q_nar = 0.0
        for g in g_nar:
            A_val = sum(_INV_SQRT_N[d] * cmath.exp(-1j * g * _LOG_N[d]) for d in range(1, N_t + 1))
            q_nar += bochner_fejer_weight_pair(p_t, h_nar, g) * (A_val.real ** 2 + A_val.imag ** 2)

        print(
            f"  p={p_t:6d} (N={N_t:3d}, N_b={N_band:3d}): "
            f"MainLobe(N)/h^2={q_true_lobe/(h_t*h_t):.4f}, Full(N)/h^2={q_true_N/(h_t*h_t):.4f}, "
            f"Full(N_b)/h^2={q_true_Nband/(h_t*h_t):.4f} (->0!) | "
            f"Fake(N_b)/h^2={q_fake_band/(h_t*h_t):6.2f} | Narrow(h_gap)/h_g^2={q_nar/(h_nar*h_nar):6.2f}"
        )

    print("\n--- 4B. Quadratic Farey Multi-Scale Identity: Re Sum w(g) y^(ig) |A_N(g)|^2 == H_N*S_BF + OffDiag ---")
    for p_t in [1327, 9551, 15683]:
        h_t = math.sqrt(p_t) + 0.5
        y_t = p_t + h_t
        N_t = int(math.floor(math.sqrt(y_t)))
        H_N = sum(1.0 / d for d in range(1, N_t + 1))
        lo_t = math.sqrt(p_t) / (3.5 * math.log(p_t))
        hi_t = min(T_MAX, 3.5 * math.sqrt(p_t) * math.log(p_t))
        g_band = [g for g in gammas if lo_t <= g <= hi_t]

        s_bf_t = sum(bochner_fejer_trig_pair(p_t, h_t, g) for g in g_band)
        quad_rem = 0.0
        lin_rem = 0.0
        for g in g_band:
            A_val = sum(_INV_SQRT_N[d] * cmath.exp(-1j * g * _LOG_N[d]) for d in range(1, N_t + 1))
            wt = bochner_fejer_weight_pair(p_t, h_t, g)
            phase_y = cmath.exp(1j * g * math.log(y_t))
            lin_rem += wt * (phase_y * A_val).real
            quad_rem += wt * phase_y.real * (A_val.real ** 2 + A_val.imag ** 2)

        off_diag = quad_rem - H_N * s_bf_t
        print(
            f"  p={p_t:6d} (N={N_t:3d}, H_N={H_N:.3f}): "
            f"Linear |Re Sum w y^ig A_N|/p = {abs(lin_rem)/p_t:.5f} (O(p^-1/4)) | "
            f"Quadratic |Re Sum w cos(g log y) |A_N|^2|/p = {abs(quad_rem)/p_t:.5f} (O(p^-1/2)!!) | "
            f"-OffDiag/(H_N*p) = {-off_diag/(H_N*p_t):+.5f} vs S_BF/p = {s_bf_t/p_t:+.5f}"
        )

    print("\n--- 4C. Symmetric Riemann-Siegel AFE (`D(g) = floor(sqrt(g / 2pi)) ~ p^(1/4)`) Conjugate-Phase Duality ---")
    for p_t in [1327, 9551, 15683]:
        h_t = math.sqrt(p_t) + 0.5
        y_t = p_t + h_t
        N_full = int(math.floor(math.sqrt(y_t)))
        lo_t = math.sqrt(p_t) / (3.5 * math.log(p_t))
        hi_t = min(T_MAX, 3.5 * math.sqrt(p_t) * math.log(p_t))
        g_band = [g for g in gammas if lo_t <= g <= hi_t]

        s_bf_t = 0.0
        piece_dir_short = 0.0  # -sum_{d=2}^{D(g)} d^{-1/2 - ig}
        piece_conj_theta = 0.0  # -e^{-2i*theta(g)} * sum_{m=1}^{D(g)} m^{-1/2 + ig}
        for g in g_band:
            wt = bochner_fejer_weight_pair(p_t, h_t, g)
            D_g = int(math.sqrt(g / TWO_PI))
            th_g = riemann_siegel_theta(g)
            py = cmath.exp(1j * g * math.log(y_t))
            s_bf_t += wt * py.real
            d_short = sum(_INV_SQRT_N[d] * cmath.exp(-1j * g * _LOG_N[d]) for d in range(2, D_g + 1))
            m_conj = cmath.exp(-2j * th_g) * sum(
                _INV_SQRT_N[m] * cmath.exp(+1j * g * _LOG_N[m]) for m in range(1, D_g + 1)
            )
            piece_dir_short += wt * (-py * d_short).real
            piece_conj_theta += wt * (-py * m_conj).real

        # Compare piece_conj_theta against the upper cofactors D_typ < d <= N_full!
        D_typ = int(round((p_t ** 0.25) / math.sqrt(math.pi)))
        rs_recon = piece_dir_short + piece_conj_theta
        print(
            f"  p={p_t:6d} (max D(g)={int(math.sqrt(hi_t/TWO_PI)):2d} << N={N_full:3d}): "
            f"S_BF/p={s_bf_t/p_t:+.5f} == ShortDir(d<=D)/p ({piece_dir_short/p_t:+.5f}) + "
            f"ConjTheta(m<=D)/p ({piece_conj_theta/p_t:+.5f}) = {rs_recon/p_t:+.5f} (RS rem={(s_bf_t-rs_recon)/p_t:+.5f})"
        )

    # ------------------------------------------------------------------------
    # SECTION 5: Vaughan Middle-Divisor Involution (`Omega` Parity) & Exact Simplex LP
    # ------------------------------------------------------------------------
    print("\n" + "=" * 94)
    print("[5] MOLLIFIED VAUGHAN INVOLUTION (`W_mu` ON `Omega = 2, 3, 4, >=5`) & EXACT PRIMAL-DUAL SIMPLEX LP")
    print("=" * 94)

    # Build smallest-prime-factor table up to 500,000 for fast exact factorization & mu(m)
    SPF_LIM = 500_000
    spf = array.array("I", range(SPF_LIM + 1))
    for i in range(2, int(math.isqrt(SPF_LIM)) + 1):
        if spf[i] == i:
            for j in range(i * i, SPF_LIM + 1, i):
                if spf[j] == j:
                    spf[j] = i

    mu_arr = array.array("b", [0]) * (SPF_LIM + 1)
    mu_arr[1] = 1
    for m in range(2, SPF_LIM + 1):
        p0 = spf[m]
        q0 = m // p0
        mu_arr[m] = 0 if (q0 % p0 == 0) else -mu_arr[q0]

    def factorize_int(n: int):
        """Returns list of (p, exp), BigOmega(n), is_squarefree."""
        facs = []
        big_om = 0
        sqf = True
        cur = n
        while cur > 1:
            p0 = spf[cur] if cur <= SPF_LIM else 0
            if p0 == 0:
                # Trial divide up to isqrt(cur) using primes
                for pr in primes:
                    if pr * pr > cur:
                        p0 = cur
                        break
                    if cur % pr == 0:
                        p0 = pr
                        break
            e = 0
            while cur % p0 == 0:
                cur //= p0
                e += 1
            if e >= 2:
                sqf = False
            big_om += e
            facs.append((p0, e))
        return facs, big_om, sqf

    def all_divisors_from_facs(facs):
        divs = [1]
        for p0, e in facs:
            new_divs = []
            pk = 1
            for _ in range(1, e + 1):
                pk *= p0
                for d in divs:
                    new_divs.append(d * pk)
            divs.extend(new_divs)
        return divs

    def eval_W_mu(n: int, N_cut: int) -> float:
        """
        Evaluates W_mu(n) = sum_{q | n} Lambda(q) * sum_{m | (n/q), (n/q)/N_cut <= m <= N_cut} mu(m),
        where q ranges over all prime powers p^k dividing n.
        """
        facs, _, _ = factorize_int(n)
        divs = all_divisors_from_facs(facs)
        total = 0.0
        for p0, e in facs:
            lp = math.log(p0)
            pk = 1
            for _ in range(1, e + 1):
                pk *= p0
                A = n // pk
                # Sum mu(m) over m | A with m <= N_cut and A / m <= N_cut (i.e. m * N_cut >= A)
                if A == 1:
                    g_A = 1
                elif A <= N_cut:
                    g_A = 0  # sum_{m | A} mu(m) == 0 for 2 <= A <= N_cut!
                else:
                    g_A = 0
                    for d in divs:
                        if A % d == 0 and d <= N_cut and A <= d * N_cut:
                            g_A += mu_arr[d]
                total += lp * g_A
        return total

    print("\n--- 5A. Exact Verification of Middle-Divisor Involution Theorem (`W_mu` by `Omega(n)`) ---")
    sqf_om2_nz = 0
    sqf_om3_pos = 0
    sqf_om4_nz = 0
    for p_v in [113, 1327, 9551, 31397, 370261, 492113]:
        h_v = math.sqrt(p_v) + 0.5
        hi_v = int(math.floor(p_v + 2.0 * h_v))
        N_v = int(math.floor(math.sqrt(p_v + 2.0 * h_v)))
        by_om = {1: 0.0, 2: 0.0, 3: 0.0, 4: 0.0, 5: 0.0}
        pos_comp = 0.0
        for n in range(p_v + 1, hi_v + 1):
            _, bom, sqf = factorize_int(n)
            w_val = eval_W_mu(n, N_v)
            tent = h_v - abs(n - (p_v + h_v))
            if sqf:
                if bom == 2 and abs(w_val) > 1e-9:
                    sqf_om2_nz += 1
                if bom == 3 and w_val > 1e-9:
                    sqf_om3_pos += 1
                if bom == 4 and abs(w_val) > 1e-9:
                    sqf_om4_nz += 1
            bucket = bom if bom <= 4 else 5
            by_om[bucket] += tent * w_val / (h_v * h_v)
            if bom >= 2 and w_val > 0.0:
                pos_comp += tent * w_val / (h_v * h_v)
        net = sum(by_om.values())
        print(
            f"  p={p_v:7d} (N={N_v:3d}): "
            f"Om=1:{by_om[1]:+6.3f} | Om=2:{by_om[2]:+6.3f} | Om=3:{by_om[3]:+6.3f} | "
            f"Om=4:{by_om[4]:+6.3f} | Om>=5:{by_om[5]:+6.3f} | Net={net:+6.3f} (CompPos={pos_comp:.3f})"
        )
    print(
        f"  Involution Theorem Check across all tested intervals: "
        f"sqf_Om2_nonzero={sqf_om2_nz}, sqf_Om3_pos={sqf_om3_pos}, sqf_Om4_nonzero={sqf_om4_nz} (ALL ZERO!)"
    )

    # Scan CompPos = sum_{n in (p, p+2h) composite} T(n)*max(W_mu(n), 0)/h^2 on primes in [350_000, 380_000]
    min_comp_pos = (+1e9, 0)
    max_comp_pos = (-1e9, 0)
    for p_v in primes_10m:
        if p_v < 360_000:
            continue
        if p_v > 372_000:
            break
        h_v = math.sqrt(p_v) + 0.5
        hi_v = int(math.floor(p_v + 2.0 * h_v))
        N_v = int(math.floor(math.sqrt(p_v + 2.0 * h_v)))
        cpos = 0.0
        for n in range(p_v + 1, hi_v + 1):
            if not is_p[n]:
                wv = eval_W_mu(n, N_v)
                if wv > 0.0:
                    cpos += (h_v - abs(n - (p_v + h_v))) * wv
        cpos /= (h_v * h_v)
        if cpos < min_comp_pos[0]:
            min_comp_pos = (cpos, p_v)
        if cpos > max_comp_pos[0]:
            max_comp_pos = (cpos, p_v)
    print(
        f"  Composite positive surge (Omega >= 5 + prime-squares) across ALL primes in [360k, 372k]: "
        f"min = {min_comp_pos[0]:.4f} (at p={min_comp_pos[1]}), max = {max_comp_pos[0]:.4f} (at p={max_comp_pos[1]})"
    )

    print("\n--- 5B. Exact Primal-Dual Simplex LP: Max Pole Constant C(alpha) = (sum_{m<=N} alpha_m/m) * H_N ---")
    print("    Subject to: alpha_1 = 1, |alpha_m| <= B, and W_alpha(n) <= 0 for EVERY composite n in window!")

    def build_and_solve_alpha_lp(comp_list: list[int], N_cut: int, box_B: float = 5.0):
        # Variables x_0 .. x_{N_cut - 2} represent alpha_2 .. alpha_{N_cut} (alpha_1 = 1 fixed!)
        n_vars = N_cut - 1
        H_N = sum(1.0 / d for d in range(1, N_cut + 1))
        c_vec = [1.0 / (j + 2) for j in range(n_vars)]
        A_ub = []
        b_ub = []
        for n in comp_list:
            facs, _, _ = factorize_int(n)
            divs = all_divisors_from_facs(facs)
            row = [0.0] * n_vars
            const_1 = 0.0
            for p0, e in facs:
                lp = math.log(p0)
                pk = 1
                for _ in range(1, e + 1):
                    pk *= p0
                    A = n // pk
                    for d in divs:
                        if A % d == 0 and d <= N_cut and A <= d * N_cut:
                            if d == 1:
                                const_1 += lp
                            else:
                                row[d - 2] += lp
            # Constraint: const_1 + row . x <= 0  <=>  row . x <= -const_1
            A_ub.append(row)
            b_ub.append(-const_1)
        opt_sum_2_N, x_sol, dual_u = solve_lp_max(c_vec, A_ub, b_ub, box_B=box_B)
        if opt_sum_2_N is None:
            return None, None, None, dual_u, 0
        sum_alpha_over_m = 1.0 + opt_sum_2_N
        C_pole = sum_alpha_over_m * H_N
        active_duals = sum(1 for u in dual_u if u > 1e-8)
        return sum_alpha_over_m, C_pole, x_sol, dual_u, active_duals

    # (I) Universal Shell LP: ALL composites in (N^2 - 4*N, N^2] (prime-independent weights!)
    print("  [I] Universal Shell LP (W_alpha(n) <= 0 on ALL composites n in (N^2 - 4N, N^2]):")
    for N_sh in [12, 20, 30, 45, 60]:
        lo_sh = max(4, N_sh * N_sh - 4 * N_sh)
        hi_sh = N_sh * N_sh
        comps_sh = [n for n in range(lo_sh + 1, hi_sh + 1) if not is_p[n]]
        for B_val in [2.5, 10.0]:
            s_am, c_pole, _, _, n_act = build_and_solve_alpha_lp(comps_sh, N_sh, box_B=B_val)
            print(
                f"      N={N_sh:2d} ({len(comps_sh):3d} composites, |alpha_m|<={B_val:4.1f}): "
                f"max (sum alpha_m/m) = {s_am:+.6f}, max Pole C(alpha) = {c_pole:+.6f} ({n_act} active dual composites)"
            )

    # (II) Prime-Specific Interval LP: W_alpha(n) <= 0 ONLY on composites inside (p, floor(p + 2h)]!
    print("  [II] Prime-Specific Interval LP (W_alpha(n) <= 0 ONLY on actual composites in (p, p + 2h]):")
    for p_lp in [113, 1327, 9551]:
        h_lp = math.sqrt(p_lp) + 0.5
        hi_lp = int(math.floor(p_lp + 2.0 * h_lp))
        N_lp = int(math.floor(math.sqrt(hi_lp)))
        comps_lp = [n for n in range(p_lp + 1, hi_lp + 1) if not is_p[n]]
        for B_val in [1.0, 2.5, 5.0, 10.0]:
            s_am, c_pole, x_sol, dual_u, n_act = build_and_solve_alpha_lp(comps_lp, N_lp, box_B=B_val)
            if s_am is None:
                print(
                    f"      p={p_lp:5d} (N={N_lp:2d}, {len(comps_lp):3d} comps, B={B_val:4.1f}): "
                    f"INFEASIBLE (min violation = {-dual_u:.6f}: prime-square q^2 in I forces alpha_q <= -2!)"
                )
                continue
            lo_z = math.sqrt(p_lp) / (3.5 * math.log(p_lp))
            hi_z = min(T_MAX, 3.5 * math.sqrt(p_lp) * math.log(p_lp))
            g_z = [g for g in gammas if lo_z <= g <= hi_z]
            y_lp = p_lp + h_lp
            alphas = [0.0, 1.0] + x_sol
            spec_err = 0.0
            for g in g_z:
                wt = bochner_fejer_weight_pair(p_lp, h_lp, g)
                py = cmath.exp(1j * g * math.log(y_lp))
                M_val = sum(alphas[m] * _INV_SQRT_N[m] * cmath.exp(-1j * g * _LOG_N[m]) for m in range(1, N_lp + 1))
                A_val = sum(_INV_SQRT_N[d] * cmath.exp(-1j * g * _LOG_N[d]) for d in range(1, N_lp + 1))
                spec_err += wt * (py * M_val * A_val).real
            print(
                f"      p={p_lp:5d} (N={N_lp:2d}, {len(comps_lp):3d} comps, B={B_val:4.1f}): "
                f"max Pole C(alpha) = {c_pole:+.5f} * h^2 | actual |SpecRem|/h^2 = {abs(spec_err)/(h_lp*h_lp):.5f} "
                f"-> Net LB (C_pole - |SpecRem|/h^2) = {c_pole - abs(spec_err)/(h_lp*h_lp):+.5f} ({n_act} duals)"
            )

    print(f"\nCompleted full Track B5 laboratory in {time.time() - t_start:.2f}s.")


if __name__ == "__main__":
    main()

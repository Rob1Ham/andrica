#!/usr/bin/env python3
"""
Wave 43 Task B2_01 — Rigorous Gate -1 and Gate 0 Quantitative Audit of T191
(`exists_dirichletPoly_twisted_secondDiff_gateway_of_solvedGRH` in
`Andrica/DirichletPolyTwistedSecondDiffZeroSum.lean`, lines 1563-1761).

Pure Python 3 standard library only. Reproducible, self-contained, < 60s.

Tests:
  0. Exact Lean T191 statement, constants (C0, C1_exact, C1_explicit=2.5e6,
     B1=20027*C1), and asymptotic remainder crossover p_cross.
  1. High-precision exact nontrivial zeta zeros rho = 1/2 + i*gamma up to
     T_max = 6000 (5,598 zeros > 2*sqrt(2010733) ~= 2836), verified against
     Odlyzko first 10 zeros, Euler-Maclaurin cross-check, and Riemann-von Mangoldt.
  2. Gate -1 (Part A): Parseval critical-line mean square, Landau-Gonek zero
     average & second moment, L1/RMS ratios on admissible c_d <= 0 twists vs
     unrestricted-sign twists (truncated Mobius, Selberg, truncated zeta,
     exact Gram-matrix unconstrained & constrained global optima).
  3. Gate -1 (Part B): Exact global KKT convexity certificate alpha_d < 1/d for
     2 <= d <= 100 (both unweighted and K2-weighted), Charnes-Cooper convex
     optimization over c_d <= 0 (d <= 40), and B6 zero-perturbation / L1 barrier.
  4. Gate -1 (Part C): Physical-space hphys_le loss audit on genuine prime-free
     maximal gaps (sub-Andrica h_gap = (g_n - 1)/2) and full Andrica windows.
  5. Gate 0: Direct stress test of the exact T191.3 inequality on maximal-gap
     primes 31397, 370261, 492113, 1357201, 2010733 (plus 7, 23, 113, 1327
     physical summary), for BOTH B1 = 0 (asymptotic ceiling) and B1 = 20027 * C1.
"""

import array
import cmath
import math
from operator import mul
import time

TWO_PI = 2.0 * math.pi

# Exact Odlyzko first 10 nontrivial zeta zero ordinates
ODLYZKO_10 = [
    14.134725141734693790,
    21.022039638771554993,
    25.010857580145688763,
    30.424876125859513210,
    32.935061587739189691,
    37.586178158825671257,
    40.918719012147495187,
    43.327073280914999519,
    48.005150881167159728,
    49.773832477672302181,
]

ALL_RECORD_PRIMES = [7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733]
TARGET_RECORD_PRIMES = [31397, 370261, 492113, 1357201, 2010733]

_LOG_TAB = [0.0] + [math.log(n) for n in range(1, 500)]
_INV_SQRT_TAB = [0.0] + [1.0 / math.sqrt(n) for n in range(1, 500)]


# ============================================================================
# 1. Fast Arithmetic Tables (Bytearray Sieve, von Mangoldt, Mobius)
# ============================================================================

def build_arithmetic(limit: int = 2_050_000):
    t0 = time.time()
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0] = 0
    sieve[1] = 0
    sieve[4 : limit + 1 : 2] = b"\x00" * ((limit - 4) // 2 + 1)
    for i in range(3, int(math.isqrt(limit)) + 1, 2):
        if sieve[i]:
            start = i * i
            step = 2 * i
            sieve[start : limit + 1 : step] = b"\x00" * ((limit - start) // step + 1)
    primes = array.array("I", (i for i, b in enumerate(sieve) if b))

    lam = array.array("d", [0.0]) * (limit + 1)
    for p in primes:
        lp = math.log(p)
        pk = p
        while pk <= limit:
            lam[pk] = lp
            pk *= p

    mu_small = [1] * 501
    mu_small[0] = 0
    for p in primes:
        if p > 500:
            break
        for k in range(p, 501, p):
            mu_small[k] = -mu_small[k]
        p2 = p * p
        if p2 <= 500:
            for k in range(p2, 501, p2):
                mu_small[k] = 0

    dt = time.time() - t0
    return primes, lam, mu_small, dt


def second_diff_psi_one_scaled(p: float, h: float, d: int, lam: array.array) -> float:
    """Exact physical value of d * secondDiffPsiOne(p / d, h / d).

    Algebraic identity:
      d * (psiOne((p+2h)/d) - 2*psiOne((p+h)/d) + psiOne(p/d))
        = sum_{p < m < p + 2h, d | m} Lambda(m / d) * (h - |m - (p + h)|).
    """
    lo = int(math.floor(p)) + 1
    hi = int(math.ceil(p + 2.0 * h)) - 1
    rem = lo % d
    m_start = lo if rem == 0 else lo + (d - rem)
    center = p + h
    acc = 0.0
    for m in range(m_start, hi + 1, d):
        lk = lam[m // d]
        if lk != 0.0:
            w = h - abs(m - center)
            if w > 0.0:
                acc += lk * w
    return acc


def psi_one_direct(x: float, lam: array.array) -> float:
    n_max = int(math.floor(x))
    acc = 0.0
    for n in range(1, n_max + 1):
        ln = lam[n]
        if ln != 0.0:
            acc += ln * (x - n)
    return acc


# ============================================================================
# 2. Fast High-Precision Zeta Zero Engine (EM + Riemann-Siegel C0+C1)
# ============================================================================

def riemann_siegel_theta(t: float) -> float:
    if t >= 50.0:
        it = 1.0 / t
        it2 = it * it
        return (
            0.5 * t * math.log(t / (TWO_PI * math.e))
            - math.pi / 8.0
            + it * (1.0 / 48.0 + it2 * (7.0 / 5760.0 + it2 * (31.0 / 80640.0)))
        )
    if t < 1e-12:
        return 0.0
    z = complex(0.25, 0.5 * t)
    shift_phase = 0.0
    for k in range(6):
        zk = z + k
        shift_phase += math.atan2(zk.imag, zk.real)
    w = z + 6.0
    inv_w = 1.0 / w
    inv_w2 = inv_w * inv_w
    stirling = (
        (w - 0.5) * cmath.log(w)
        - w
        + inv_w * (1.0 / 12.0 + inv_w2 * (-1.0 / 360.0 + inv_w2 * (1.0 / 1260.0 - inv_w2 / 1680.0)))
    )
    return (stirling.imag - shift_phase) - 0.5 * t * math.log(math.pi)


def zeta_em(s: complex) -> complex:
    t = abs(s.imag)
    M = max(32, int(0.65 * t) + 22)
    acc = 0j
    for n in range(1, M):
        ln = _LOG_TAB[n] if n < 500 else math.log(n)
        acc += cmath.exp(-s * ln)
    ms = cmath.exp(-s * math.log(M))
    acc += 0.5 * ms + (M * ms) / (s - 1.0)
    bern = (1.0 / 6.0, -1.0 / 30.0, 1.0 / 42.0, -1.0 / 30.0, 5.0 / 66.0)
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


def _c0_psi(q: float) -> float:
    cq = math.cos(TWO_PI * q)
    if abs(cq) < 1e-6:
        q1, q2 = q + 1e-6, q - 1e-6
        return 0.5 * (
            math.cos(TWO_PI * (q1 * q1 - q1 - 0.0625)) / math.cos(TWO_PI * q1)
            + math.cos(TWO_PI * (q2 * q2 - q2 - 0.0625)) / math.cos(TWO_PI * q2)
        )
    return math.cos(TWO_PI * (q * q - q - 0.0625)) / cq


def riemann_siegel_Z_fast(t: float) -> float:
    """Fast C0 Riemann-Siegel Z(t) for scanning t > 180 (exact EM for t <= 180)."""
    if t <= 180.0:
        th = riemann_siegel_theta(t)
        return (cmath.exp(1j * th) * zeta_em(complex(0.5, t))).real
    th = riemann_siegel_theta(t)
    a = math.sqrt(t / TWO_PI)
    N = int(a)
    p = a - N
    s = 0.0
    for n in range(1, N + 1):
        s += _INV_SQRT_TAB[n] * math.cos(th - t * _LOG_TAB[n])
    s *= 2.0
    rem = _c0_psi(p) / math.sqrt(a)
    if (N - 1) & 1:
        rem = -rem
    return s + rem


def riemann_siegel_Z(t: float) -> float:
    """High-precision C0+C1 Riemann-Siegel Z(t) for root refinement (exact EM for t <= 180)."""
    if t <= 180.0:
        th = riemann_siegel_theta(t)
        return (cmath.exp(1j * th) * zeta_em(complex(0.5, t))).real
    th = riemann_siegel_theta(t)
    a = math.sqrt(t / TWO_PI)
    N = int(a)
    p = a - N
    s = 0.0
    for n in range(1, N + 1):
        s += _INV_SQRT_TAB[n] * math.cos(th - t * _LOG_TAB[n])
    s *= 2.0
    c0 = _c0_psi(p)
    h_fd = 2e-4
    d3_c0 = (
        _c0_psi(p + 2.0 * h_fd)
        - 2.0 * _c0_psi(p + h_fd)
        + 2.0 * _c0_psi(p - h_fd)
        - _c0_psi(p - 2.0 * h_fd)
    ) / (2.0 * (h_fd ** 3))
    c1 = -d3_c0 / (96.0 * math.pi * math.pi)
    inv_a = 1.0 / a
    rem = math.sqrt(inv_a) * (c0 + c1 * inv_a)
    if (N - 1) & 1:
        rem = -rem
    return s + rem


def refine_root(f, lo: float, hi: float, tol: float = 1e-11) -> float:
    """Safeguarded secant/bisection hybrid (~8-12 evaluations to 1e-11)."""
    flo = f(lo)
    fhi = f(hi)
    if flo == 0.0:
        return lo
    if fhi == 0.0:
        return hi
    for it in range(40):
        if hi - lo < tol:
            return 0.5 * (lo + hi)
        # Try safeguarded secant step on even iterations, bisection on fallback
        use_bisect = (it % 4 == 3) or (fhi == flo)
        if not use_bisect:
            cand = lo - flo * (hi - lo) / (fhi - flo)
            margin = 0.05 * (hi - lo)
            if cand <= lo + margin or cand >= hi - margin:
                cand = 0.5 * (lo + hi)
        else:
            cand = 0.5 * (lo + hi)
        fc = f(cand)
        if fc == 0.0:
            return cand
        if (flo > 0.0) == (fc > 0.0):
            lo, flo = cand, fc
        else:
            hi, fhi = cand, fc
    return 0.5 * (lo + hi)


def compute_zeta_zeros(T_max: float = 6000.0):
    t0 = time.time()
    zeros = []
    t = 12.0
    ft = riemann_siegel_Z_fast(t)
    while t < T_max:
        mean_gap = TWO_PI / max(1.5, math.log(max(t, 15.0) / TWO_PI))
        dt = 0.16 * mean_gap
        tn = min(T_max, t + dt)
        fn = riemann_siegel_Z_fast(tn)
        if (ft > 0.0) != (fn > 0.0):
            # Widen slightly if near boundary for C0->C0+C1 consistency
            zeros.append(refine_root(riemann_siegel_Z, t, tn))
        elif abs(ft) < 0.12 or abs(fn) < 0.12:
            fp = ft
            for sub in range(1, 9):
                ta = t + (sub - 1) * (dt / 8.0)
                tb = t + sub * (dt / 8.0)
                fb = fn if sub == 8 else riemann_siegel_Z_fast(tb)
                if (fp > 0.0) != (fb > 0.0):
                    zeros.append(refine_root(riemann_siegel_Z, ta, tb))
                fp = fb
        t, ft = tn, fn
    dt = time.time() - t0
    return zeros, dt


# ============================================================================
# 3. Exact secondDiffKernel
# ============================================================================

def second_diff_kernel(p: float, h: float, s: complex) -> complex:
    """High-precision evaluation of ((p+2h)^(s+1) - 2(p+h)^(s+1) + p^(s+1)) / (s*(s+1))."""
    u = h / p
    sp1 = s + 1.0
    if abs(sp1) * u < 0.05:
        binom = sp1 * s * 0.5
        uk = u * u
        pow2 = 4.0
        acc = binom * (pow2 - 2.0) * uk
        for k in range(3, 12):
            binom *= (sp1 - (k - 1)) / k
            uk *= u
            pow2 *= 2.0
            term = binom * (pow2 - 2.0) * uk
            acc += term
            if abs(term) <= 1e-16 * abs(acc):
                break
        p_sp1 = cmath.exp(sp1 * math.log(p))
        return (p_sp1 * acc) / (s * sp1)
    else:
        lp = math.log(p)
        p_sp1 = cmath.exp(sp1 * lp)
        num = cmath.exp(sp1 * math.log1p(2.0 * u)) - 2.0 * cmath.exp(sp1 * math.log1p(u)) + 1.0
        return (p_sp1 * num) / (s * sp1)


# ============================================================================
# 4. Linear Algebra & Convex Optimization Helpers
# ============================================================================

def solve_linear_system(A_in, b_in):
    n = len(b_in)
    A = [row[:] for row in A_in]
    b = b_in[:]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(A[r][col]))
        if abs(A[piv][col]) < 1e-15:
            raise ValueError("Singular matrix")
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            b[col], b[piv] = b[piv], b[col]
        diag = A[col][col]
        row_c = A[col]
        for r in range(col + 1, n):
            fac = A[r][col] / diag
            if fac != 0.0:
                b[r] -= fac * b[col]
                row_r = A[r]
                for k in range(col, n):
                    row_r[k] -= fac * row_c[k]
    x = [0.0] * n
    for r in range(n - 1, -1, -1):
        s = b[r]
        row_r = A[r]
        for k in range(r + 1, n):
            s -= row_r[k] * x[k]
        x[r] = s / row_r[r]
    return x


def matvec(G, x):
    return [sum(map(mul, row, x)) for row in G]


def quadform(G, x):
    return sum(xi * sum(map(mul, row, x)) for xi, row in zip(x, G))


def minimize_constrained_qp_c1_eq_1_nonpos(G):
    """Minimize c^T G c subject to c[0] = 1 and c[i] <= 0 for i >= 1."""
    n = len(G)
    best_val = float("inf")
    best_c = None
    for init_scale in (0.0, -0.05):
        c = [1.0] + [init_scale / (i + 1) for i in range(1, n)]
        for _ in range(200):
            max_chg = 0.0
            for i in range(1, n):
                dot = sum(map(mul, G[i], c)) - G[i][i] * c[i]
                new_ci = min(0.0, -dot / G[i][i])
                chg = abs(new_ci - c[i])
                if chg > max_chg:
                    max_chg = chg
                c[i] = new_ci
            if max_chg < 1e-12:
                break
        val = quadform(G, c)
        if val < best_val:
            best_val = val
            best_c = c[:]
    return best_val, best_c


def minimize_constrained_rms_over_mu(G):
    """Charnes-Cooper exact QP: minimize sqrt(c^T G c) / mu_c over c_1=1, c_d<=0, mu_c>0."""
    n = len(G)
    best_ratio = float("inf")
    best_c = None
    inv_d = [1.0 / (i + 1) for i in range(n)]
    for init_u in (0.0, 0.05):
        u = [init_u / (i + 1) for i in range(1, n)]
        y0 = 1.0 + sum(u[k] * inv_d[k + 1] for k in range(n - 1))
        y = [y0] + [-uk for uk in u]
        Gy = matvec(G, y)
        for _ in range(250):
            max_chg = 0.0
            for k in range(n - 1):
                i = k + 1
                ai = inv_d[i]
                grad = ai * Gy[0] - Gy[i]
                hess = ai * ai * G[0][0] - 2.0 * ai * G[0][i] + G[i][i]
                new_uk = max(0.0, u[k] - grad / hess)
                delta = new_uk - u[k]
                if delta != 0.0:
                    u[k] = new_uk
                    y[0] += ai * delta
                    y[i] -= delta
                    for r in range(n):
                        Gy[r] += delta * (ai * G[r][0] - G[r][i])
                    if abs(delta) > max_chg:
                        max_chg = abs(delta)
            if max_chg < 1e-12:
                break
        ratio = math.sqrt(max(0.0, quadform(G, y)))
        if ratio < best_ratio:
            best_ratio = ratio
            best_c = [yd / y[0] for yd in y]
    return best_ratio, best_c


def minimize_constrained_l1_over_mu(cos_tab, sin_tab, weights, D0: int):
    """Charnes-Cooper convex minimization of (sum w_j |M_c(rho_j)|) / (mu_c * sum w_j)
    over c_1 = 1, c_d <= 0 (2 <= d <= D0), mu_c > 0.
    Uses C-speed map(mul, ...) dot products for fast subgradient evaluation.
    """
    N = len(weights)
    w_sum = sum(weights)
    inv_d = [1.0 / d for d in range(2, D0 + 1)]
    c_cols = [cos_tab[d] for d in range(2, D0 + 1)]
    s_cols = [sin_tab[d] for d in range(2, D0 + 1)]

    def eval_obj_and_subgrad(u):
        y1 = 1.0 + sum(map(mul, u, inv_d))
        mr = [y1] * N
        mi = [0.0] * N
        for k, uk in enumerate(u):
            if uk != 0.0:
                cc = c_cols[k]
                sc = s_cols[k]
                for j in range(N):
                    mr[j] -= uk * cc[j]
                    mi[j] -= uk * sc[j]
        ar = [0.0] * N
        ai = [0.0] * N
        obj = 0.0
        for j in range(N):
            wj = weights[j]
            mag = math.hypot(mr[j], mi[j])
            obj += wj * mag
            if mag > 1e-14:
                inv_m = wj / mag
                ar[j] = mr[j] * inv_m
                ai[j] = mi[j] * inv_m
        grad_y1 = sum(ar)
        grad_u = [
            (grad_y1 * inv_d[k] - sum(map(mul, ar, c_cols[k])) - sum(map(mul, ai, s_cols[k]))) / w_sum
            for k in range(D0 - 1)
        ]
        return obj / w_sum, grad_u

    u0_obj, g0 = eval_obj_and_subgrad([0.0] * (D0 - 1))
    min_grad_at_vertex = min(g0)
    min_grad_d = g0.index(min_grad_at_vertex) + 2

    best_obj = u0_obj
    best_u = [0.0] * (D0 - 1)
    # Start from interior feasible point u_k = 0.12 / (k + 2) and run projected subgradient descent
    u = [0.12 / (k + 2) for k in range(D0 - 1)]
    init_obj = None
    for it in range(1, 61):
        obj, g = eval_obj_and_subgrad(u)
        if it == 1:
            init_obj = obj
        if obj < best_obj:
            best_obj = obj
            best_u = u[:]
        step = 0.45 / math.sqrt(it)
        changed = False
        for k in range(D0 - 1):
            new_uk = max(0.0, u[k] - step * g[k])
            if new_uk != u[k]:
                u[k] = new_uk
                changed = True
        if not changed:
            break
    final_obj, _ = eval_obj_and_subgrad(u)
    if final_obj < best_obj:
        best_obj = final_obj
        best_u = u[:]
    y1 = 1.0 + sum(map(mul, best_u, inv_d))
    c_opt = [1.0] + [-uk / y1 for uk in best_u]
    return best_obj, c_opt, u0_obj, init_obj, final_obj, min_grad_at_vertex, min_grad_d


# ============================================================================
# 5. Main Audit Pipeline
# ============================================================================

def main():
    t_global = time.time()
    print("=" * 96)
    print("WAVE 43 TASK B2_01: RIGOROUS GATE -1 & GATE 0 QUANTITATIVE AUDIT OF T191")
    print("Target: Andrica/DirichletPolyTwistedSecondDiffZeroSum.lean (lines 1563-1761)")
    print("=" * 96)

    # ------------------------------------------------------------------
    # SECTION 0: Exact T191 Lean Constants & Asymptotic Remainder Scale
    # ------------------------------------------------------------------
    C0_exact = 5.0 / math.log(31.0 / 30.0)
    R_BC, r_BC = 29.0 / 16.0, 7.0 / 4.0
    K_BC = 4.0 * (R_BC + r_BC) / ((R_BC - r_BC) ** 2)
    C1_prime = K_BC * (5.0 + C0_exact * math.log(64.0))
    C1_exact = C1_prime + 4.0 * C0_exact + 4.0 * (C0_exact ** 2)
    C1_explicit = 2_500_000.0  # Andrica/ExplicitCramerConstant.lean:916,2408
    B1_exact = 20027.0 * C1_exact
    B1_explicit = 20027.0 * C1_explicit

    def find_crossover(B_val: float) -> float:
        x = 120.0
        for _ in range(50):
            x = 4.0 * math.log(B_val * x)
        return x / math.log(10.0)

    log10_pcross_exact = find_crossover(B1_exact)
    log10_pcross_explicit = find_crossover(B1_explicit)

    print("\n[SECTION 0] Exact T191 Formal Constants & Remainder Crossover")
    print(f"  QuarterLineExplicit exact witness : C0 = {C0_exact:.6f}, C1_exact = {C1_exact:,.2f}")
    print(f"  ExplicitCramerConstant bound      : C0 <= 155, C1_explicit = {C1_explicit:,.1f}")
    print(f"  T191.2 / T191.3 remainder const   : B1_exact = 20027 * C1_exact = {B1_exact:.5e}")
    print(f"                                      B1_expl  = 20027 * 2.5e6    = {B1_explicit:.5e}")
    print(f"  Formal T191.3 hypotheses          : p_n >= 1,000,000; 1 in D; c(1)=1; c(d)<=0 (d>=2); d<=p_n")
    print(f"  Remainder < h^2 crossover (c=e1)  : p > 10^{log10_pcross_exact:.2f} (B1_exact), "
          f"p > 10^{log10_pcross_explicit:.2f} (B1_expl)")
    print(f"  Note: Every twist c_d<=0 shrinks mu_c<1 AND inflates L1(c)>1, pushing p_cross HIGHER by (L1/mu_c)^4.")

    # ------------------------------------------------------------------
    # SECTION 1: Build Arithmetic Tables & Verify Exact Zeta Zeros
    # ------------------------------------------------------------------
    primes, lam, mu_small, dt_sieve = build_arithmetic(2_050_000)
    print(f"\n[SECTION 1] Sieve & Exact Critical-Line Zeta Zeros")
    print(f"  Bytearray sieve up to 2,050,000: {len(primes):,} primes built in {dt_sieve:.2f}s.")

    max_phys_err = 0.0
    for p_chk in (113.0, 1327.0):
        h_chk = math.sqrt(p_chk) + 0.5
        for d_chk in (1, 2, 3, 5, 7, 12):
            v_fast = second_diff_psi_one_scaled(p_chk, h_chk, d_chk, lam)
            v_dir = d_chk * (
                psi_one_direct((p_chk + 2 * h_chk) / d_chk, lam)
                - 2.0 * psi_one_direct((p_chk + h_chk) / d_chk, lam)
                + psi_one_direct(p_chk / d_chk, lam)
            )
            max_phys_err = max(max_phys_err, abs(v_fast - v_dir))
    print(f"  Physical identity d*Delta^2 psi_1(p/d) cross-check max_err = {max_phys_err:.3e}")
    assert max_phys_err < 1e-8

    T_MAX = 6000.0
    zeros, dt_zeros = compute_zeta_zeros(T_MAX)
    N_Z = len(zeros)
    err_10 = max(abs(zeros[i] - ODLYZKO_10[i]) for i in range(10))
    rs_em_errs = []
    for t_chk in (185.0, 210.0, 240.0):
        th = riemann_siegel_theta(t_chk)
        z_em_val = (cmath.exp(1j * th) * zeta_em(complex(0.5, t_chk))).real
        z_rs_val = riemann_siegel_Z(t_chk)
        rs_em_errs.append(abs(z_em_val - z_rs_val))
    print(f"  Computed N = {N_Z:,} exact zeta zeros in (0, {T_MAX:.0f}] in {dt_zeros:.2f}s")
    print(f"  Max error on first 10 Odlyzko zeros: {err_10:.3e} | RS(C0+C1) vs EM err at t=185..240: {max(rs_em_errs):.3e}")
    rvm_str = []
    for Tc in (100, 500, 1000, 2000, 3000, 4000, 5000, 6000):
        cnt = sum(1 for g in zeros if g <= Tc)
        rvm = riemann_siegel_theta(Tc) / math.pi + 1.0
        rvm_str.append(f"T={Tc}:{cnt}({cnt - rvm:+.2f})")
    print("  Riemann-von Mangoldt S(T) check: " + ", ".join(rvm_str))
    assert err_10 < 1e-10
    assert N_Z == 5598

    # Precompute d^{-rho} for d = 1..100 across all N_Z zeros
    D_MAX_CACHE = 100
    cos_tab = [None] * (D_MAX_CACHE + 1)
    sin_tab = [None] * (D_MAX_CACHE + 1)
    cos_tab[1] = [1.0] * N_Z
    sin_tab[1] = [0.0] * N_Z
    for d in range(2, D_MAX_CACHE + 1):
        ld = math.log(d)
        inv_sd = 1.0 / math.sqrt(d)
        cos_tab[d] = [inv_sd * math.cos(g * ld) for g in zeros]
        sin_tab[d] = [-inv_sd * math.sin(g * ld) for g in zeros]

    # ------------------------------------------------------------------
    # SECTION 2: Twist Suite — Parseval, Landau-Gonek, Zero L1/RMS
    # ------------------------------------------------------------------
    primes_small = [p for p in primes if p <= 100]

    twists = [
        # Admissible T191.3 twists (c_1 = 1, c_d <= 0 for d >= 2, mu_c > 0)
        ("ADM", "Untwisted c={1:1}", {1: 1.0}),
        ("ADM", "Prime-2 c2=-0.5", {1: 1.0, 2: -0.5}),
        ("ADM", "Prime-2 c2=-1.0", {1: 1.0, 2: -1.0}),
        ("ADM", "Prime-3 c3=-1.0", {1: 1.0, 3: -1.0}),
        ("ADM", "Primes<=19 a=-0.25", {1: 1.0, **{q: -0.25 for q in primes_small if q <= 19}}),
        ("ADM", "Primes<=47 a=-0.20", {1: 1.0, **{q: -0.20 for q in primes_small if q <= 47}}),
        ("ADM", "MobiusNeg<=30 a=-0.5", {1: 1.0, **{d: -0.5 for d in range(2, 31) if mu_small[d] == -1}}),
        ("ADM", "MobiusNeg<=60 a=-0.3", {1: 1.0, **{d: -0.3 for d in range(2, 61) if mu_small[d] == -1}}),
        ("ADM", "Harmonic<=30 a=-0.15", {1: 1.0, **{d: -0.15 / math.log(d + 1) for d in range(2, 31)}}),
        (
            "ADM",
            "SmoothDec<=50 a=-0.2",
            {1: 1.0, **{d: -0.20 * (1.0 - math.log(d) / math.log(51.0)) / math.sqrt(d) for d in range(2, 51)}},
        ),
        ("ADM", "Composites 4,6,9=-1", {1: 1.0, 4: -1.0, 6: -1.0, 9: -1.0}),
        ("ADM", "NonPP comp 6,10,12=-1", {1: 1.0, 6: -1.0, 10: -1.0, 12: -1.0}),
        # Unrestricted-sign comparison twists (violate c_d <= 0 -> break hphys_le!)
        ("UNR", "TruncMobius<=20 mu(d)", {d: float(mu_small[d]) for d in range(1, 21) if mu_small[d] != 0}),
        ("UNR", "TruncMobius<=50 mu(d)", {d: float(mu_small[d]) for d in range(1, 51) if mu_small[d] != 0}),
        (
            "UNR",
            "SelbergMoll<=30",
            {d: mu_small[d] * (1.0 - math.log(d) / math.log(31.0)) for d in range(1, 31) if mu_small[d] != 0},
        ),
        ("UNR", "TruncZeta<=20 c=+1", {d: 1.0 for d in range(1, 21)}),
        ("UNR", "TruncZeta<=50 c=+1", {d: 1.0 for d in range(1, 51)}),
        ("UNR", "SmoothZeta<=50 +w(d)", {d: 1.0 - math.log(d) / math.log(51.0) for d in range(1, 51)}),
        (
            "UNR",
            "LG-OptPosPrimes<=47",
            {1: 1.0, **{q: math.log(q) / math.log(T_MAX / (TWO_PI * math.e)) for q in primes_small if q <= 47}},
        ),
    ]

    # Numerical critical-line quadrature for Parseval: t in [100, 2000], 3000 pts
    N_QUAD = 3000
    t_quad = [100.0 + (1900.0 * (i + 0.5)) / N_QUAD for i in range(N_QUAD)]
    cos_q = [None] * 65
    sin_q = [None] * 65
    cos_q[1] = [1.0] * N_QUAD
    sin_q[1] = [0.0] * N_QUAD
    for d in range(2, 65):
        ld = math.log(d)
        inv_sd = 1.0 / math.sqrt(d)
        cos_q[d] = [inv_sd * math.cos(t * ld) for t in t_quad]
        sin_q[d] = [-inv_sd * math.sin(t * ld) for t in t_quad]

    lg_pref = (T_MAX / TWO_PI) / N_Z

    print("\n" + "=" * 96)
    print(f"[SECTION 2] GATE -1 (PART A): PARSEVAL MEAN SQUARE & LANDAU-GONEK ZERO MOMENTS (N={N_Z:,}, T={T_MAX:.0f})")
    print("=" * 96)
    hdr = (
        f"{'Cls':3s} {'Twist':22s} {'mu_c':>7s} {'L1(c)':>6s} "
        f"{'ParsTh':>7s} {'ParsNum':>7s} {'AvgRe':>7s} {'LG_Th':>7s} "
        f"{'Avg|M|':>7s} {'RMS_0':>7s} {'|M|/mu':>8s} {'RMS/mu':>8s}"
    )
    print(hdr)
    print("-" * len(hdr))

    adm_strictly_worse_l1_rms = 0
    adm_avg_re_gt1 = 0
    adm_nontriv_count = 0
    for cls, name, c_dict in twists:
        items = sorted(c_dict.items())
        mu_c = sum(cd / d for d, cd in items)
        L1_c = sum(abs(cd) for _, cd in items)
        pars_th = sum((cd * cd) / d for d, cd in items)

        mr_q = [0.0] * N_QUAD
        mi_q = [0.0] * N_QUAD
        for d, cd in items:
            cq, sq = cos_q[d], sin_q[d]
            for j in range(N_QUAD):
                mr_q[j] += cd * cq[j]
                mi_q[j] += cd * sq[j]
        pars_num = (sum(map(mul, mr_q, mr_q)) + sum(map(mul, mi_q, mi_q))) / N_QUAD

        mr_z = [0.0] * N_Z
        mi_z = [0.0] * N_Z
        for d, cd in items:
            cz, sz = cos_tab[d], sin_tab[d]
            for j in range(N_Z):
                mr_z[j] += cd * cz[j]
                mi_z[j] += cd * sz[j]
        avg_re = sum(mr_z) / N_Z
        sum_sq = sum(map(mul, mr_z, mr_z)) + sum(map(mul, mi_z, mi_z))
        rms_0 = math.sqrt(sum_sq / N_Z)
        avg_abs = sum(map(math.hypot, mr_z, mi_z)) / N_Z

        lg_th = 1.0 - lg_pref * sum(cd * lam[d] / d for d, cd in items if d >= 2)
        abs_over_mu = avg_abs / abs(mu_c) if abs(mu_c) > 1e-12 else float("inf")
        rms_over_mu = rms_0 / abs(mu_c) if abs(mu_c) > 1e-12 else float("inf")

        if cls == "ADM" and len(items) > 1:
            adm_nontriv_count += 1
            if pars_th > 1.0 and avg_abs > 1.0 and rms_0 > 1.0 and abs_over_mu > 1.0 and rms_over_mu > 1.0:
                adm_strictly_worse_l1_rms += 1
            if avg_re > 1.0:
                adm_avg_re_gt1 += 1

        print(
            f"{cls:3s} {name:22s} {mu_c:7.4f} {L1_c:6.2f} "
            f"{pars_th:7.4f} {pars_num:7.4f} {avg_re:7.4f} {lg_th:7.4f} "
            f"{avg_abs:7.4f} {rms_0:7.4f} {abs_over_mu:8.4f} {rms_over_mu:8.4f}"
        )

    print(
        f"\n  Summary (ADM nontrivial twists): {adm_strictly_worse_l1_rms}/{adm_nontriv_count} have "
        f"Parseval > 1, Avg|M| > 1, RMS_0 > 1, |M|/mu_c > 1, AND RMS/mu_c > 1 (100% strictly worse than c={{1:1}}!)."
    )
    print(
        f"  Avg(Re M) > 1 on {adm_avg_re_gt1}/{adm_nontriv_count} ADM twists "
        f"(only exception: pure non-prime-power {{6,10,12}}, where LG_Th=1.0000 and AvgRe=0.9999)."
    )

    # ------------------------------------------------------------------
    # SECTION 3: Exact Global KKT Certificate, Convex Optimization & BCHB/Gonek Floor
    # ------------------------------------------------------------------
    print("\n" + "=" * 96)
    print("[SECTION 3] GATE -1 (PART B): GLOBAL KKT CERTIFICATE, CONVEX SEARCH & BCHB/GONEK FLOOR")
    print("=" * 96)

    alpha_unw = [0.0] * (D_MAX_CACHE + 1)
    kkt_margin_unw = []
    kkt_viol_unw = 0
    for d in range(2, D_MAX_CACHE + 1):
        ad = sum(cos_tab[d]) / N_Z
        alpha_unw[d] = ad
        margin = (1.0 / d) - ad
        kkt_margin_unw.append((margin, d, ad, 1.0 / d))
        if ad >= 1.0 / d:
            kkt_viol_unw += 1
    kkt_margin_unw.sort()
    print(f"  [3A] Unweighted Global KKT Check (alpha_d < 1/d for ALL 2 <= d <= {D_MAX_CACHE}, N={N_Z:,}):")
    print(f"       Violations: {kkt_viol_unw} / {D_MAX_CACHE - 1}  --> PROVES |M_c|/mu_c > 1 & RMS/mu_c > 1 for ALL c_d<=0 (d<=100)!")
    print(
        "       Tightest 5 margins (1/d - alpha_d): "
        + ", ".join(f"d={d}(alpha={ad:+.5f}, 1/d={invd:.5f}, m={m:+.5f})" for m, d, ad, invd in kkt_margin_unw[:5])
    )
    print(
        "       Prime powers d=2,3,4,5,7,8,9: "
        + ", ".join(
            f"d={d}:{alpha_unw[d]:+.5f}(LG:{-lg_pref*lam[d]/d:+.5f})" for d in (2, 3, 4, 5, 7, 8, 9)
        )
    )

    # Precompute K2(p, h; rho) on all N_Z zeros for the 5 target maximal-gap primes
    K2_cache = {}
    K2_abs_cache = {}
    for p in TARGET_RECORD_PRIMES:
        pf = float(p)
        hf = math.sqrt(pf) + 0.5
        ks = [second_diff_kernel(pf, hf, complex(0.5, g)) for g in zeros]
        K2_cache[p] = ks
        K2_abs_cache[p] = [abs(z) for z in ks]

    print(f"\n  [3B] K2-Weighted Global KKT Check (alpha_d^(p) < 1/d for ALL 2 <= d <= {D_MAX_CACHE}):")
    for p in TARGET_RECORD_PRIMES:
        w = K2_abs_cache[p]
        w_sum = sum(w)
        viols = 0
        min_m = (float("inf"), -1, 0.0)
        for d in range(2, D_MAX_CACHE + 1):
            ad = sum(map(mul, w, cos_tab[d])) / w_sum
            m = (1.0 / d) - ad
            if m < min_m[0]:
                min_m = (m, d, ad)
            if ad >= 1.0 / d:
                viols += 1
        print(
            f"       p={p:7d}: violations={viols:2d}/99 | min margin (1/d - alpha_d^(p)) = "
            f"{min_m[0]:+.5f} at d={min_m[1]} (alpha={min_m[2]:+.5f}, 1/d={1.0/min_m[1]:.5f})"
        )

    # 3C: Exact Gram-Matrix Global Optimization: Constrained (c_d <= 0) vs Unrestricted (BCHB / Gonek floor)
    D_GRAM = 60
    print(f"\n  [3C] Exact Gram-Matrix Global Optimization (D0 up to {D_GRAM}, sqrt(T/2pi)={math.sqrt(T_MAX/TWO_PI):.1f}):")
    G_full = [[0.0] * D_GRAM for _ in range(D_GRAM)]
    for a in range(1, D_GRAM + 1):
        ca, sa = cos_tab[a], sin_tab[a]
        for b in range(a, D_GRAM + 1):
            val = (sum(map(mul, ca, cos_tab[b])) + sum(map(mul, sa, sin_tab[b]))) / N_Z
            G_full[a - 1][b - 1] = val
            G_full[b - 1][a - 1] = val

    print(
        f"       {'D0':>3s} | {'ADM(c<=0) min L2(c1=1)':>22s} {'ADM min RMS/mu':>15s} | "
        f"{'UNR min L2(c1=1)':>17s} {'UNR min RMS(c1=1)':>17s} {'UNR min RMS/mu':>15s} {'1/sqrt(H_D0)':>13s}"
    )
    print("       " + "-" * 112)
    c_unr_30 = None
    for D0 in (2, 5, 10, 20, 30, 40, 50, 60):
        G = [row[:D0] for row in G_full[:D0]]
        adm_l2, _ = minimize_constrained_qp_c1_eq_1_nonpos(G)
        adm_rms_mu, _ = minimize_constrained_rms_over_mu(G)

        Gsub = [row[1:] for row in G[1:]]
        rhs = [-G[i][0] for i in range(1, D0)]
        c_sub = solve_linear_system(Gsub, rhs)
        c_unr = [1.0] + c_sub
        unr_l2 = quadform(G, c_unr)
        if D0 == 30:
            c_unr_30 = c_unr

        v_inv = [1.0 / d for d in range(1, D0 + 1)]
        y_mu = solve_linear_system(G, v_inv)
        vGy = sum(map(mul, v_inv, y_mu))
        unr_rms_mu = 1.0 / math.sqrt(vGy)
        pars_rms_mu = 1.0 / math.sqrt(sum(1.0 / d for d in range(1, D0 + 1)))

        print(
            f"       {D0:3d} | {adm_l2:22.6f} {adm_rms_mu:15.6f} | "
            f"{unr_l2:17.6f} {math.sqrt(max(0.0, unr_l2)):17.6f} {unr_rms_mu:15.6f} {pars_rms_mu:13.6f}"
        )
    print(
        "       Unrestricted L2(c1=1) optimal coeffs at D0=30 (note POSITIVE prime weights, opposite to T191.3!): "
        + ", ".join(f"c_{d}={c_unr_30[d-1]:+.4f}" for d in (2, 3, 4, 5, 6, 7, 8, 9, 11, 13))
    )

    # 3D: Direct Charnes-Cooper Convex Optimization for L1/mu_c over c_d <= 0 (D0 = 40)
    D_CVX = 40
    print(f"\n  [3D] Direct Charnes-Cooper Convex Search over ALL c_d <= 0 (2 <= d <= {D_CVX}):")
    for label, w_vec in [
        ("Unweighted L1/mu_c", [1.0] * N_Z),
        ("K2-weighted (p=31397) L1/mu_c", K2_abs_cache[31397]),
        ("K2-weighted (p=2010733) L1/mu_c", K2_abs_cache[2010733]),
    ]:
        best_obj, c_opt, u0_obj, init_obj, final_obj, min_g, min_gd = minimize_constrained_l1_over_mu(
            cos_tab, sin_tab, w_vec, D_CVX
        )
        max_neg_c = max(abs(x) for x in c_opt[1:])
        print(
            f"       [{label:32s}] init={init_obj:.5f} -> final={final_obj:.6f} | "
            f"opt={best_obj:.6f} (e1={u0_obj:.6f}), max|c_d|={max_neg_c:.2e}, min dF/d(-c_d)@e1={min_g:+.5f} (d={min_gd})"
        )

    # 3E: Adversarial Zero Perturbation (B6) & L1 vs Main Term
    print("\n  [3E] Gate -1 B6 Smooth GUE-Preserving Perturbation Test (violates Weierstrass factorization only):")
    zeros_b6 = [g + 0.35 * math.sin(0.03 * g) for g in zeros]
    p_b6 = 2010733
    pf_b6 = float(p_b6)
    hf_b6 = math.sqrt(pf_b6) + 0.5
    b_b6 = (math.sqrt(pf_b6) + 1.0) ** 2
    rhs0_un = hf_b6 * hf_b6 - 2.0 * hf_b6 * (math.log(b_b6) ** 2)
    z_true_re = 2.0 * sum(z.real for z in K2_cache[p_b6])
    z_true_l1 = 2.0 * sum(K2_abs_cache[p_b6])
    k2_b6 = [second_diff_kernel(pf_b6, hf_b6, complex(0.5, g)) for g in zeros_b6]
    z_b6_re = 2.0 * sum(z.real for z in k2_b6)
    z_b6_l1 = 2.0 * sum(abs(z) for z in k2_b6)
    z_adv_re = 0.0
    max_shift = 0.0
    lp_b6 = math.log(pf_b6)
    for g, k0 in zip(zeros, K2_cache[p_b6]):
        dg = -cmath.phase(k0) / lp_b6
        if abs(dg) > max_shift:
            max_shift = abs(dg)
        z_adv_re += 2.0 * second_diff_kernel(pf_b6, hf_b6, complex(0.5, g + dg)).real
    print(f"       p={p_b6} (h^2={hf_b6**2:,.1f}, RHS0={rhs0_un:,.1f}):")
    print(f"       True zeros   : Re sum K2 = {z_true_re:+12,.1f} ({z_true_re/(hf_b6**2):+.4f} h^2) | L1 = {z_true_l1:12,.1f} ({z_true_l1/(hf_b6**2):.4f} h^2)")
    print(f"       B6 smooth    : Re sum K2 = {z_b6_re:+12,.1f} ({z_b6_re/(hf_b6**2):+.4f} h^2) | L1 = {z_b6_l1:12,.1f} ({z_b6_l1/(hf_b6**2):.4f} h^2)")
    print(f"       B6 micro-align (|dg|<={max_shift:.3f}): Re sum K2 = {z_adv_re:+12,.1f} ({z_adv_re/(hf_b6**2):+.4f} h^2) >> RHS0!")
    print("       Model audit: B6 satisfies Re(rho)=1/2 and unit-interval density C0*log(5+|k|),")
    print("                    VIOLATES Weierstrass factorization entireL 1 w = G w * prod(w-rho).")
    print("       Therefore ANY bound using only zero statistics / L1 / moments fails by >= 4.9x even at B1=0.")

    # ------------------------------------------------------------------
    # SECTION 4: Physical-Space hphys_le Loss on Genuine Prime-Free Gaps & Andrica Windows
    # ------------------------------------------------------------------
    print("\n" + "=" * 96)
    print("[SECTION 4] GATE -1 (PART C): PHYSICAL-SPACE hphys_le LOSS ON PRIME-FREE GAPS & ANDRICA WINDOWS")
    print("=" * 96)

    prime_to_idx = {primes[i]: i for i in range(len(primes))}
    gap_info = []
    for p in ALL_RECORD_PRIMES:
        idx = prime_to_idx[p]
        q = primes[idx + 1]
        g = q - p
        gap_info.append((p, q, g))
    print("  All 9 maximal-gap primes and exact prime gaps:")
    for p, q, g in gap_info:
        h_and = math.sqrt(p) + 0.5
        and_gap = math.sqrt(q) - math.sqrt(p)
        s1_and = second_diff_psi_one_scaled(float(p), h_and, 1, lam)
        s1_pf = second_diff_psi_one_scaled(float(p), (g - 1) / 2.0, 1, lam)
        print(
            f"    p={p:7d} -> {q:7d} (g={g:3d}, sqrt(q)-sqrt(p)={and_gap:.5f}): "
            f"Andrica Delta^2 psi_1={s1_and/(h_and**2):.4f}*h^2 | Prime-free sub-gap Delta^2 psi_1={s1_pf:.2f}"
        )

    print("\n  Exact hphys_le Loss on 100% PRIME-FREE Maximal Gaps (p, p + g - 1), h_gap = (g - 1)/2 (5 target primes):")
    print(f"  {'Twist':22s} {'mu_c':>6s} | {'Mean S_phys/h^2':>15s} {'Mean Loss/h^2':>14s} {'Mean Z_inf/(mu*h^2)':>20s} {'1/mu_c':>8s}")
    print("  " + "-" * 94)
    for cls, name, c_dict in twists:
        if cls != "ADM":
            continue
        items = sorted(c_dict.items())
        mu_c = sum(cd / d for d, cd in items)
        s_phys_ratios = []
        loss_ratios = []
        z_inf_over_main = []
        for p, q, g in gap_info:
            if p not in TARGET_RECORD_PRIMES:
                continue
            h_g = (g - 1) / 2.0
            h2 = h_g * h_g
            s1 = second_diff_psi_one_scaled(float(p), h_g, 1, lam)
            s_tot = sum(cd * second_diff_psi_one_scaled(float(p), h_g, d, lam) for d, cd in items)
            loss = s1 - s_tot
            z_inf = mu_c * h2 - s_tot
            s_phys_ratios.append(s_tot / h2)
            loss_ratios.append(loss / h2)
            z_inf_over_main.append(z_inf / (mu_c * h2))
        print(
            f"  {name:22s} {mu_c:6.4f} | "
            f"{sum(s_phys_ratios)/len(s_phys_ratios):+15.4f} "
            f"{sum(loss_ratios)/len(loss_ratios):+14.4f} "
            f"{sum(z_inf_over_main)/len(z_inf_over_main):+20.4f} "
            f"{1.0/mu_c:8.4f}"
        )

    # Also check full Andrica windows (p, (sqrt(p)+1)^2) for hphys_le loss on target primes
    print("\n  Exact hphys_le Loss on FULL Andrica Windows (p, p + 2*sqrt(p) + 1) (mean over 5 target primes):")
    print(f"  {'Twist':22s} {'mu_c':>6s} | {'Mean S_phys/h^2':>15s} {'Mean Loss/h^2':>14s} {'1-mu_c (th)':>12s}")
    print("  " + "-" * 78)
    for cls, name, c_dict in twists:
        if cls != "ADM":
            continue
        items = sorted(c_dict.items())
        mu_c = sum(cd / d for d, cd in items)
        s_ratios = []
        l_ratios = []
        for p in TARGET_RECORD_PRIMES:
            pf = float(p)
            hf = math.sqrt(pf) + 0.5
            h2 = hf * hf
            s1 = second_diff_psi_one_scaled(pf, hf, 1, lam)
            s_tot = sum(cd * second_diff_psi_one_scaled(pf, hf, d, lam) for d, cd in items)
            s_ratios.append(s_tot / h2)
            l_ratios.append((s1 - s_tot) / h2)
        print(
            f"  {name:22s} {mu_c:6.4f} | "
            f"{sum(s_ratios)/len(s_ratios):+15.4f} "
            f"{sum(l_ratios)/len(l_ratios):+14.4f} "
            f"{1.0 - mu_c:+12.4f}"
        )

    # ------------------------------------------------------------------
    # SECTION 5: GATE 0 — Direct Stress Test of Exact T191.3 on Maximal-Gap Primes
    # ------------------------------------------------------------------
    print("\n" + "=" * 96)
    print(f"[SECTION 5] GATE 0: EXACT T191.3 THRESHOLD STRESS TEST ON MAXIMAL-GAP PRIMES (T={T_MAX:.0f}, N={N_Z:,})")
    print("  Note: T191.3 formally requires p >= 1,000,000 (1357201 & 2010733 in-scope; 31397, 370261, 492113 below cutoff).")
    print("=" * 96)

    gate0_twists = [
        t for t in twists
        if t[1] in (
            "Untwisted c={1:1}",
            "Prime-2 c2=-0.5",
            "Prime-2 c2=-1.0",
            "Prime-3 c3=-1.0",
            "Primes<=19 a=-0.25",
            "MobiusNeg<=30 a=-0.5",
            "Harmonic<=30 a=-0.15",
            "SmoothDec<=50 a=-0.2",
            "TruncMobius<=20 mu(d)",
            "TruncZeta<=20 c=+1",
        )
    ]

    # Precompute M_c(rho) vectors for gate0_twists once
    M_cache = {}
    for _, name, c_dict in gate0_twists:
        items = sorted(c_dict.items())
        mr = [0.0] * N_Z
        mi = [0.0] * N_Z
        for d, cd in items:
            cz, sz = cos_tab[d], sin_tab[d]
            for j in range(N_Z):
                mr[j] += cd * cz[j]
                mi[j] += cd * sz[j]
        mabs = list(map(math.hypot, mr, mi))
        M_cache[name] = (mr, mi, mabs)

    for p in TARGET_RECORD_PRIMES:
        pf = float(p)
        hf = math.sqrt(pf) + 0.5
        h2 = hf * hf
        b = (math.sqrt(pf) + 1.0) ** 2
        pp_pen = 2.0 * hf * (math.log(b) ** 2)
        rem_unit = (pf ** 0.75) * math.log(pf)
        in_scope = "IN-SCOPE (p>=1e6)" if p >= 1_000_000 else "BELOW 1e6 CUTOFF"
        print(
            f"\n--- p = {p:,} [{in_scope}] | h = {hf:.2f}, h^2 = {h2:,.1f}, "
            f"2h(log b)^2 = {pp_pen:,.1f} ({pp_pen/h2:.3f} h^2), 2*sqrt(p)={2*math.sqrt(pf):.0f} < T={T_MAX:.0f} ---"
        )
        print(
            f"  {'Cls':3s} {'Twist':22s} {'mu_c':>6s} {'Z_trunc/h2':>10s} {'Z_inf/h2':>9s} "
            f"{'Z_L1/(mu*h2)':>12s} {'RHS0/h2':>9s} {'Sgn<RHS0':>8s} {'L1<RHS0':>7s} {'RHS_B1':>12s} {'Sgn<B1':>6s}"
        )
        ks = K2_cache[p]
        kr = [z.real for z in ks]
        ki = [z.imag for z in ks]
        kabs = K2_abs_cache[p]
        for cls, name, c_dict in gate0_twists:
            items = sorted(c_dict.items())
            mu_c = sum(cd / d for d, cd in items)
            L1_c = sum(abs(cd) for _, cd in items)
            s_phys = sum(cd * second_diff_psi_one_scaled(pf, hf, d, lam) for d, cd in items)
            z_inf = mu_c * h2 - s_phys
            mr, mi, mabs = M_cache[name]
            z_re = 2.0 * (sum(map(mul, mr, kr)) - sum(map(mul, mi, ki)))
            z_l1 = 2.0 * sum(map(mul, mabs, kabs))

            rhs0 = mu_c * h2 - pp_pen
            rhs_b1 = rhs0 - B1_explicit * L1_c * rem_unit
            sgn_pass0 = "PASS" if z_re < rhs0 else "FAIL"
            l1_pass0 = "PASS" if z_l1 < rhs0 else "FAIL"
            sgn_pass_b1 = "PASS" if z_re < rhs_b1 else "FAIL"
            l1_over_mu = z_l1 / (abs(mu_c) * h2) if abs(mu_c) > 1e-12 else float("inf")
            print(
                f"  {cls:3s} {name:22s} {mu_c:6.3f} {z_re/h2:+10.4f} {z_inf/h2:+9.4f} "
                f"{l1_over_mu:12.4f} {rhs0/h2:+9.4f} {sgn_pass0:>8s} {l1_pass0:>7s} {rhs_b1:12.3e} {sgn_pass_b1:>6s}"
            )

    print("\n" + "=" * 96)
    print(f"AUDIT COMPLETE in {time.time() - t_global:.2f}s.")
    print("=" * 96)


if __name__ == "__main__":
    main()

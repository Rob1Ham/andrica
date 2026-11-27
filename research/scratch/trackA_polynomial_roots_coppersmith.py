#!/usr/bin/env python3
"""
Track A Explorer A4 — Coppersmith Small-Roots Lattice, Truncated Möbius α(m) Sign-Repair
(Exact Sub-Möbius LP, Hybrid Wheel/MV-Penalized LP & Dual Obstruction), and
Polynomial Root-Multiplicity / Vandermonde Valuation Diagnostics.

Pure Python standard library only (math, fractions, array, time).
"""

import array
import math
import time
from fractions import Fraction


RECORD_GAP_PRIMES = [
    7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733, 4652353
]


# ============================================================================
# 1. Fast Prime Sieve, Möbius, MinFac up to 10^7 + 10000
# ============================================================================

def sieve_up_to(limit: int):
    spf = array.array("I", [0]) * (limit + 1)
    primes = array.array("I")
    for i in range(2, limit + 1):
        if spf[i] == 0:
            spf[i] = i
            primes.append(i)
        for p in primes:
            ip = i * p
            if ip > limit:
                break
            spf[ip] = p
            if p == spf[i]:
                break
    return primes, spf


def compute_mobius(limit: int, spf) -> array.array:
    mu = array.array("b", [0]) * (limit + 1)
    mu[1] = 1
    for n in range(2, limit + 1):
        p = spf[n]
        m = n // p
        if m % p == 0:
            mu[n] = 0
        else:
            mu[n] = -mu[m]
    return mu


def andrica_interval_params(p: int):
    s = math.isqrt(p)
    H = 1 + math.isqrt(4 * p)
    U = p + H
    return s, H, U


def analyze_interval(p: int, spf, mu):
    s, H, U = andrica_interval_params(p)
    S1 = s + 1
    smooth = []
    primes_in_I = []
    delta_pi_c = [0] * (S1 + 1)

    for m in range(p + 1, U + 1):
        if spf[m] == m:
            primes_in_I.append(m)
            continue
        x = m
        max_p = 1
        while x > 1:
            q = spf[x]
            if q > max_p:
                max_p = q
            while x % q == 0:
                x //= q
        if max_p <= S1:
            smooth.append(m)
        else:
            c = m // max_p
            assert 2 <= c <= S1
            delta_pi_c[c] += 1

    N = [0] * (S1 + 1)
    for d in range(1, S1 + 1):
        N[d] = (U // d) - (p // d)

    R_mu = sum(mu[d] * N[d] for d in range(1, S1 + 1))

    alpha = {}
    beta = {m: {} for m in smooth}
    for m in smooth:
        divs_le = []
        r = math.isqrt(m)
        for d in range(1, min(r, S1) + 1):
            if m % d == 0:
                divs_le.append(d)
                d2 = m // d
                if d2 != d and d2 <= S1:
                    divs_le.append(d2)
        alpha[m] = sum(mu[d] for d in divs_le)
        for c in divs_le:
            if c >= 2:
                val = 0
                max_k = S1 // c
                for d in divs_le:
                    if d % c == 0:
                        k = d // c
                        if k <= max_k:
                            val += mu[k]
                beta[m][c] = val

    assert R_mu == len(primes_in_I) + sum(alpha.values())

    y0 = [0] * (S1 + 1)
    for c in range(2, S1 + 1):
        y0[c] = sum(mu[k] * N[k * c] for k in range(1, S1 // c + 1))
        chk = delta_pi_c[c] + sum(beta[m].get(c, 0) for m in smooth)
        assert y0[c] == chk

    return {
        "p": p,
        "s": s,
        "S1": S1,
        "H": H,
        "U": U,
        "smooth": smooth,
        "primes_in_I": primes_in_I,
        "delta_pi": len(primes_in_I),
        "delta_pi_c": delta_pi_c,
        "N": N,
        "R_mu": R_mu,
        "alpha": alpha,
        "beta": beta,
        "y0": y0,
    }


# ============================================================================
# 2. Exact & Floating-Point Two-Phase Simplex Solver
# ============================================================================

def solve_lp_simplex_float(c_obj, A_ub, b_ub, tol=1e-10, max_iter=80000):
    """
    Maximizes c_obj^T x subject to A_ub x <= b_ub, x >= 0.
    Returns (status, opt_val, x_primal, y_dual) where y_dual >= 0 solves
    min b_ub^T y_dual s.t. A_ub^T y_dual >= c_obj.
    """
    m = len(b_ub)
    n = len(c_obj)
    if m == 0:
        if any(v > tol for v in c_obj):
            return "unbounded", float("inf"), None, []
        return "optimal", 0.0, [0.0] * n, []

    neg_rows = [i for i in range(m) if b_ub[i] < -tol]
    n_art = len(neg_rows)
    total_vars = n + m + n_art

    tab = [[0.0] * (total_vars + 1) for _ in range(m + 1)]
    basis = [0] * m
    art_idx = 0
    for i in range(m):
        if b_ub[i] >= -tol:
            for j in range(n):
                tab[i][j] = float(A_ub[i][j])
            tab[i][n + i] = 1.0
            tab[i][total_vars] = max(0.0, float(b_ub[i]))
            basis[i] = n + i
        else:
            for j in range(n):
                tab[i][j] = -float(A_ub[i][j])
            tab[i][n + i] = -1.0
            acol = n + m + art_idx
            tab[i][acol] = 1.0
            tab[i][total_vars] = -float(b_ub[i])
            basis[i] = acol
            art_idx += 1

    def pivot(p_row, p_col, active_cols):
        piv = tab[p_row][p_col]
        inv_piv = 1.0 / piv
        row_p = tab[p_row]
        nz_cols = []
        for j in range(active_cols):
            val = row_p[j] * inv_piv
            row_p[j] = val
            if abs(val) > 1e-15 and j != p_col:
                nz_cols.append(j)
        rhs_p = row_p[total_vars] * inv_piv
        row_p[total_vars] = rhs_p
        for i in range(m + 1):
            if i == p_row:
                continue
            row_i = tab[i]
            factor = row_i[p_col]
            if abs(factor) > 1e-15:
                for j in nz_cols:
                    row_i[j] -= factor * row_p[j]
                row_i[total_vars] -= factor * rhs_p
                row_i[p_col] = 0.0
        basis[p_row] = p_col

    def run_simplex(num_vars):
        iters = 0
        while iters < max_iter:
            iters += 1
            enter = -1
            if iters < 300:
                best_rc = -tol
                for j in range(num_vars):
                    if tab[m][j] < best_rc:
                        best_rc = tab[m][j]
                        enter = j
            else:
                for j in range(num_vars):
                    if tab[m][j] < -tol:
                        enter = j
                        break
            if enter == -1:
                return "optimal"

            leave = -1
            best_ratio = float("inf")
            for i in range(m):
                a_ie = tab[i][enter]
                if a_ie > tol:
                    ratio = tab[i][total_vars] / a_ie
                    if ratio < best_ratio - tol:
                        best_ratio = ratio
                        leave = i
                    elif abs(ratio - best_ratio) <= tol:
                        if leave == -1 or basis[i] < basis[leave]:
                            leave = i
            if leave == -1:
                return "unbounded"
            pivot(leave, enter, total_vars)
        return "max_iter"

    if n_art > 0:
        for acol in range(n + m, total_vars):
            tab[m][acol] = 1.0
        for i in neg_rows:
            for j in range(total_vars + 1):
                tab[m][j] -= tab[i][j]

        st1 = run_simplex(total_vars)
        if st1 != "optimal" or tab[m][total_vars] < -1e-6:
            return "infeasible", None, None, None

        for i in range(m):
            if basis[i] >= n + m:
                for j in range(n + m):
                    if abs(tab[i][j]) > tol:
                        pivot(i, j, total_vars)
                        break

    for j in range(total_vars + 1):
        tab[m][j] = 0.0
    for j in range(n):
        tab[m][j] = -float(c_obj[j])
    for i in range(m):
        bvar = basis[i]
        if bvar < n:
            coeff = tab[m][bvar]
            if abs(coeff) > 1e-15:
                for j in range(n + m):
                    tab[m][j] -= coeff * tab[i][j]
                tab[m][total_vars] -= coeff * tab[i][total_vars]
                tab[m][bvar] = 0.0

    st2 = run_simplex(n + m)
    if st2 != "optimal":
        return st2, float("inf"), None, None

    x_sol = [0.0] * n
    for i in range(m):
        if basis[i] < n:
            x_sol[basis[i]] = max(0.0, tab[i][total_vars])

    y_dual = [max(0.0, tab[m][n + i]) for i in range(m)]
    opt_val = tab[m][total_vars]
    return "optimal", opt_val, x_sol, y_dual


def solve_lp_simplex_exact(c_obj, A_ub, b_ub):
    """Exact Fraction Two-Phase Simplex with Bland's rule."""
    m = len(b_ub)
    n = len(c_obj)
    zero = Fraction(0)
    one = Fraction(1)

    neg_rows = [i for i in range(m) if b_ub[i] < zero]
    n_art = len(neg_rows)
    total_vars = n + m + n_art

    tab = [[zero] * (total_vars + 1) for _ in range(m + 1)]
    basis = [0] * m
    art_idx = 0
    for i in range(m):
        if b_ub[i] >= zero:
            for j in range(n):
                tab[i][j] = Fraction(A_ub[i][j])
            tab[i][n + i] = one
            tab[i][total_vars] = Fraction(b_ub[i])
            basis[i] = n + i
        else:
            for j in range(n):
                tab[i][j] = -Fraction(A_ub[i][j])
            tab[i][n + i] = -one
            acol = n + m + art_idx
            tab[i][acol] = one
            tab[i][total_vars] = -Fraction(b_ub[i])
            basis[i] = acol
            art_idx += 1

    def pivot(p_row, p_col, active_cols):
        piv = tab[p_row][p_col]
        row_p = tab[p_row]
        for j in range(active_cols):
            row_p[j] /= piv
        row_p[total_vars] /= piv
        for i in range(m + 1):
            if i == p_row:
                continue
            factor = tab[i][p_col]
            if factor != zero:
                row_i = tab[i]
                for j in range(active_cols):
                    row_i[j] -= factor * row_p[j]
                row_i[total_vars] -= factor * row_p[total_vars]
                row_i[p_col] = zero
        basis[p_row] = p_col

    def run_simplex(num_vars):
        while True:
            enter = -1
            for j in range(num_vars):
                if tab[m][j] < zero:
                    enter = j
                    break
            if enter == -1:
                return "optimal"
            leave = -1
            best_ratio = None
            for i in range(m):
                a_ie = tab[i][enter]
                if a_ie > zero:
                    ratio = tab[i][total_vars] / a_ie
                    if best_ratio is None or ratio < best_ratio or (
                        ratio == best_ratio and basis[i] < basis[leave]
                    ):
                        best_ratio = ratio
                        leave = i
            if leave == -1:
                return "unbounded"
            pivot(leave, enter, total_vars)

    if n_art > 0:
        for acol in range(n + m, total_vars):
            tab[m][acol] = one
        for i in neg_rows:
            for j in range(total_vars + 1):
                tab[m][j] -= tab[i][j]
        st1 = run_simplex(total_vars)
        if st1 != "optimal" or tab[m][total_vars] < zero:
            return "infeasible", None, None, None
        for i in range(m):
            if basis[i] >= n + m:
                for j in range(n + m):
                    if tab[i][j] != zero:
                        pivot(i, j, total_vars)
                        break

    for j in range(total_vars + 1):
        tab[m][j] = zero
    for j in range(n):
        tab[m][j] = -Fraction(c_obj[j])
    for i in range(m):
        bvar = basis[i]
        if bvar < n:
            coeff = tab[m][bvar]
            if coeff != zero:
                for j in range(n + m):
                    tab[m][j] -= coeff * tab[i][j]
                tab[m][total_vars] -= coeff * tab[i][total_vars]
                tab[m][bvar] = zero

    st2 = run_simplex(n + m)
    if st2 != "optimal":
        return st2, None, None, None

    x_sol = [zero] * n
    for i in range(m):
        if basis[i] < n:
            x_sol[basis[i]] = tab[i][total_vars]
    y_dual = [tab[m][n + i] for i in range(m)]

    return "optimal", tab[m][total_vars], x_sol, y_dual


def solve_sub_moebius_lp(data, mu, exact=False):
    S1 = data["S1"]
    smooth = data["smooth"]
    R_mu = data["R_mu"]
    y0 = data["y0"]
    alpha = data["alpha"]
    beta = data["beta"]
    N = data["N"]

    n_vars = S1 - 1
    c_obj = [-y0[a] for a in range(2, S1 + 1)]
    A_ub = []
    b_ub = []
    for m in smooth:
        row = [-beta[m].get(a, 0) for a in range(2, S1 + 1)]
        A_ub.append(row)
        b_ub.append(-alpha[m])

    if exact:
        st, shift_opt, w_sol, z_dual = solve_lp_simplex_exact(c_obj, A_ub, b_ub)
        assert st == "optimal"
        opt_val = Fraction(R_mu) + shift_opt
        f = [Fraction(0)] * (S1 + 1)
        f[1] = Fraction(1)
        for d in range(2, S1 + 1):
            val = Fraction(mu[d])
            for j in range(n_vars):
                a = j + 2
                if d % a == 0 and w_sol[j] != 0:
                    val -= Fraction(mu[d // a]) * w_sol[j]
            f[d] = val

        prim_direct = sum(f[d] * N[d] for d in range(1, S1 + 1))
        assert prim_direct == opt_val
        for c in range(2, S1 + 1):
            Cc = sum(f[d] for d in range(1, c + 1) if c % d == 0)
            assert Cc == -w_sol[c - 2] and Cc <= 0
        for idx, m in enumerate(smooth):
            Sm = sum(f[d] for d in range(1, S1 + 1) if m % d == 0)
            assert Sm <= 0
            assert z_dual[idx] >= 0

        dual_direct = Fraction(R_mu) + sum(
            -Fraction(alpha[smooth[i]]) * z_dual[i] for i in range(len(smooth))
        )
        assert dual_direct == opt_val
        yc_dual = [Fraction(0)] * (S1 + 1)
        for a in range(2, S1 + 1):
            yc_dual[a] = Fraction(y0[a]) - sum(
                Fraction(beta[smooth[i]].get(a, 0)) * z_dual[i] for i in range(len(smooth))
            )
            assert yc_dual[a] >= 0

        return {
            "opt": opt_val,
            "opt_float": float(opt_val),
            "f": f,
            "w": w_sol,
            "z": z_dual,
            "yc": yc_dual,
        }
    else:
        st, shift_opt, w_sol, z_dual = solve_lp_simplex_float(c_obj, A_ub, b_ub)
        assert st == "optimal"
        opt_val = R_mu + shift_opt
        f = [0.0] * (S1 + 1)
        f[1] = 1.0
        for d in range(2, S1 + 1):
            val = float(mu[d])
            for j in range(n_vars):
                a = j + 2
                if d % a == 0 and abs(w_sol[j]) > 1e-15:
                    val -= mu[d // a] * w_sol[j]
            f[d] = val
        prim_direct = sum(f[d] * N[d] for d in range(1, S1 + 1))
        dual_direct = R_mu + sum(-alpha[smooth[i]] * z_dual[i] for i in range(len(smooth)))
        assert abs(prim_direct - opt_val) < 1e-5
        assert abs(dual_direct - opt_val) < 1e-5
        for m in smooth:
            Sm = sum(f[d] for d in range(1, S1 + 1) if m % d == 0)
            assert Sm <= 1e-5
        yc_dual = [0.0] * (S1 + 1)
        for a in range(2, S1 + 1):
            yc_dual[a] = y0[a] - sum(beta[smooth[i]].get(a, 0) * z_dual[i] for i in range(len(smooth)))
            assert yc_dual[a] >= -1e-5
        return {
            "opt": opt_val,
            "opt_float": opt_val,
            "f": f,
            "w": w_sol,
            "z": z_dual,
            "yc": yc_dual,
        }


def solve_hybrid_penalized_lp(data, mode="wheel30"):
    """
    Tests Hybrid Sub-Möbius + Sieve Upper-Bound Penalized LP using the fast |Smooth|-row Primal:
      Δπ >= sum_{d=1}^{s+1} f(d) N_d - sum_{a=2}^{s+1} max(0, C(a)) * B_a
      s.t. S(m) <= 0 on Smooth(n).
    Write C(a) = u_a - w_a with w_a >= 0, u_a >= 0:
      max  R_mu + sum_{a=2}^{s+1} (-y0[a]) w_a + sum_{a=2}^{s+1} (y0[a] - B_a) u_a
      s.t. sum_{a=2}^{s+1} (-beta_a(m)) w_a + sum_{a=2}^{s+1} (+beta_a(m)) u_a <= -alpha(m).
    Modes:
      - "wheel30": B_a = #{t in (max(s+1, p//a), U//a] : gcd(t, gcd(30, P(s+1))) == 1} (T11 wheel-30)
      - "parity2": B_a = 2 * delta_pi_c[a] (idealized factor-2 linear sieve parity ceiling!)
    """
    S1 = data["S1"]
    p = data["p"]
    U = data["U"]
    smooth = data["smooth"]
    alpha = data["alpha"]
    beta = data["beta"]
    y0 = data["y0"]
    R_mu = data["R_mu"]

    B_c = [0] * (S1 + 1)
    if mode == "wheel30":
        wmod = 1
        for q_w in (2, 3, 5):
            if q_w <= S1:
                wmod *= q_w
        for c in range(2, S1 + 1):
            lo = max(S1, p // c)
            hi = U // c
            B_c[c] = sum(1 for t in range(lo + 1, hi + 1) if math.gcd(t, wmod) == 1)
            assert B_c[c] >= data["delta_pi_c"][c]
    elif mode == "parity2":
        for c in range(2, S1 + 1):
            B_c[c] = 2 * data["delta_pi_c"][c]
    else:
        raise ValueError(mode)

    pos_B_a = [a for a in range(2, S1 + 1) if B_c[a] > 0]
    c_obj = [-float(y0[a]) for a in range(2, S1 + 1)] + [
        float(y0[a] - B_c[a]) for a in pos_B_a
    ]
    A_ub = []
    b_ub = []
    for m in smooth:
        row_w = [-float(beta[m].get(a, 0)) for a in range(2, S1 + 1)]
        row_u = [float(beta[m].get(a, 0)) for a in pos_B_a]
        A_ub.append(row_w + row_u)
        b_ub.append(-float(alpha[m]))

    st, shift_opt, _, z_dual = solve_lp_simplex_float(c_obj, A_ub, b_ub)
    assert st == "optimal", f"Hybrid LP status={st}"
    opt_val = R_mu + shift_opt
    for a in range(2, S1 + 1):
        ya = y0[a] - sum(beta[smooth[i]].get(a, 0) * z_dual[i] for i in range(len(smooth)))
        assert ya >= -1e-4 and (B_c[a] == 0 or ya <= B_c[a] + 1e-4), (
            f"Hybrid dual violation a={a}: ya={ya}, B={B_c[a]}"
        )
    return opt_val, sum(B_c[2:])


def fast_exact_dual_certificate_gt_2M(data, wheel30_cap=False):
    """
    Constructs an EXACT rational-verified dual certificate z_m >= 0 in O(|Smooth| * d(m)) time
    (< 20ms even at p = 10^7!) proving OPT(n) <= DualObj(z) by Weak Duality!
    If wheel30_cap=True, ALSO enforces y_c(z) <= B_c^{(30)} for all 2 <= c <= s+1!
    """
    S1 = data["S1"]
    p = data["p"]
    U = data["U"]
    smooth = data["smooth"]
    alpha = data["alpha"]
    beta = data["beta"]
    R_mu = Fraction(data["R_mu"])

    B_cap = None
    if wheel30_cap:
        wmod = 30
        B_cap = [Fraction(0)] * (S1 + 1)
        for c in range(2, S1 + 1):
            lo = max(S1, p // c)
            hi = U // c
            B_cap[c] = Fraction(sum(1 for t in range(lo + 1, hi + 1) if math.gcd(t, wmod) == 1))

    z = {m: Fraction(1) for m in smooth}
    yc = [Fraction(0)] * (S1 + 1)
    for c in range(2, S1 + 1):
        yc[c] = Fraction(data["delta_pi_c"][c])

    for _ in range(4):
        for m in sorted(smooth, key=lambda x: alpha[x]):
            if alpha[m] <= 0 and z[m] > 0:
                max_step = z[m]
                for c, bval in beta[m].items():
                    if bval < 0:
                        avail = yc[c] / (-bval)
                        if avail < max_step:
                            max_step = avail
                    elif bval > 0 and B_cap is not None:
                        avail = (B_cap[c] - yc[c]) / bval
                        if avail < max_step:
                            max_step = avail
                if max_step > 0:
                    z[m] -= max_step
                    for c, bval in beta[m].items():
                        yc[c] += bval * max_step

        for m in sorted(smooth, key=lambda x: -alpha[x]):
            if alpha[m] > 0:
                max_step = Fraction(1000)
                for c, bval in beta[m].items():
                    if bval > 0:
                        avail = yc[c] / bval
                        if avail < max_step:
                            max_step = avail
                    elif bval < 0 and B_cap is not None:
                        avail = (B_cap[c] - yc[c]) / (-bval)
                        if avail < max_step:
                            max_step = avail
                if max_step > 0:
                    z[m] += max_step
                    for c, bval in beta[m].items():
                        yc[c] -= bval * max_step

    div_by_c = [[] for _ in range(S1 + 1)]
    for m in smooth:
        for c, bval in beta[m].items():
            div_by_c[c].append((m, Fraction(bval)))

    for c in range(2, S1 + 1):
        yc_exact = Fraction(data["y0"][c]) - sum(bval * z[m] for m, bval in div_by_c[c])
        assert yc_exact == yc[c] and yc_exact >= 0
        if B_cap is not None:
            assert yc_exact <= B_cap[c]
    for m in smooth:
        assert z[m] >= 0

    dual_obj = R_mu - sum(Fraction(alpha[m]) * z[m] for m in smooth)
    return dual_obj, float(dual_obj)


# ============================================================================
# 3. Universal Smooth Sub-Möbius LP & Parametric Weight Families
# ============================================================================

def solve_universal_smooth_lp(S1: int, spf, mu):
    low = (S1 - 1) * (S1 - 1)
    high = S1 * S1
    smooth_all = []
    for m in range(low + 1, high + 1):
        x = m
        max_p = 1
        while x > 1:
            q = spf[x]
            if q > max_p:
                max_p = q
            while x % q == 0:
                x //= q
        if max_p <= S1:
            smooth_all.append(m)

    M_mu = sum(mu[d] / d for d in range(1, S1 + 1))
    coeff_w = []
    for a in range(2, S1 + 1):
        sub_mertens = sum(mu[k] / k for k in range(1, S1 // a + 1))
        coeff_w.append(-sub_mertens / a)

    A_ub = []
    b_ub = []
    for m in smooth_all:
        divs_le = []
        r = math.isqrt(m)
        for d in range(1, min(r, S1) + 1):
            if m % d == 0:
                divs_le.append(d)
                d2 = m // d
                if d2 != d and d2 <= S1:
                    divs_le.append(d2)
        alp = sum(mu[d] for d in divs_le)
        row = [0.0] * (S1 - 1)
        for a in divs_le:
            if a >= 2:
                max_k = S1 // a
                bet = 0
                for d in divs_le:
                    if d % a == 0 and (d // a) <= max_k:
                        bet += mu[d // a]
                row[a - 2] = -float(bet)
        A_ub.append(row)
        b_ub.append(-float(alp))

    st, shift_opt, _, _ = solve_lp_simplex_float(coeff_w, A_ub, b_ub)
    return st, M_mu, M_mu + shift_opt, len(smooth_all)


def test_parametric_log_weights(data, mu):
    S1 = data["S1"]
    logS1 = math.log(S1)
    smooth = data["smooth"]
    N = data["N"]

    results = []
    for name, fn in [
        ("P(x)=1 (pure μ)", lambda x: 1.0),
        ("P(x)=1+0.5x (sub-μ)", lambda x: 1.0 + 0.5 * x),
        ("P(x)=1+1.0x (sub-μ)", lambda x: 1.0 + 1.0 * x),
        ("P(x)=1-x (Selberg)", lambda x: 1.0 - x),
        ("P(x)=(1-x)^2 (GPY)", lambda x: (1.0 - x) ** 2),
        ("P(x)=1-x^2 (quad)", lambda x: 1.0 - x * x),
    ]:
        f = [0.0] * (S1 + 1)
        for d in range(1, S1 + 1):
            if mu[d] != 0:
                x = math.log(d) / logS1 if d > 1 else 0.0
                f[d] = mu[d] * fn(x)
        max_Cc = max(
            sum(f[d] for d in range(1, c + 1) if c % d == 0)
            for c in range(2, S1 + 1)
        )
        max_Sm = max(
            (sum(f[d] for d in range(1, S1 + 1) if m % d == 0) for m in smooth),
            default=-1e9,
        )
        pos_Sm_cnt = sum(
            1 for m in smooth if sum(f[d] for d in range(1, S1 + 1) if m % d == 0) > 1e-9
        )
        main_sum = sum(f[d] * N[d] for d in range(1, S1 + 1))
        results.append((name, main_sum, max_Cc, max_Sm, pos_Sm_cnt))
    return results


# ============================================================================
# 4. Exact LLL & Determinant Diagnostics for Coppersmith / Howgrave-Graham
# ============================================================================

def lll_reduce(basis_in, delta_num=3, delta_den=4):
    """Exact-rational Gram-Schmidt LLL for small dimension n <= 6 (zero float mantissa loss)."""
    B = [list(map(int, row)) for row in basis_in]
    n = len(B)
    m = len(B[0])
    delta = Fraction(delta_num, delta_den)
    half = Fraction(1, 2)

    def gs_orthogonalize():
        B_star = [[Fraction(0)] * m for _ in range(n)]
        mu_gs = [[Fraction(0)] * n for _ in range(n)]
        norm_sq = [Fraction(0)] * n
        for i in range(n):
            v = [Fraction(x) for x in B[i]]
            for j in range(i):
                if norm_sq[j] > 0:
                    c = sum(B[i][t] * B_star[j][t] for t in range(m)) / norm_sq[j]
                else:
                    c = Fraction(0)
                mu_gs[i][j] = c
                for t in range(m):
                    v[t] -= c * B_star[j][t]
            B_star[i] = v
            norm_sq[i] = sum(x * x for x in v)
        return mu_gs, norm_sq

    mu_gs, norm_sq = gs_orthogonalize()
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            if abs(mu_gs[k][j]) > half:
                # nearest integer
                q = (2 * mu_gs[k][j].numerator + mu_gs[k][j].denominator) // (2 * mu_gs[k][j].denominator)
                for t in range(m):
                    B[k][t] -= q * B[j][t]
                mu_gs, norm_sq = gs_orthogonalize()
        if norm_sq[k] >= (delta - mu_gs[k][k - 1] ** 2) * norm_sq[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            mu_gs, norm_sq = gs_orthogonalize()
            k = max(k - 1, 1)
    return B


def test_coppersmith_lattices(p: int, spf):
    s, H, U = andrica_interval_params(p)
    S1 = s + 1
    smooth_items = []
    for m in range(p + 1, U + 1):
        if spf[m] == m:
            continue
        x = m
        max_p = 1
        while x > 1:
            q = spf[x]
            if q > max_p:
                max_p = q
            while x % q == 0:
                x //= q
        if max_p <= S1:
            best_d = 1
            r = math.isqrt(m)
            for d in range(1, min(r, S1) + 1):
                if m % d == 0:
                    if d > best_d:
                        best_d = d
                    d2 = m // d
                    if d2 <= S1 and d2 > best_d:
                        best_d = d2
            min_fac = spf[m]
            d_minfac = m // min_fac
            smooth_items.append((m, m - p, best_d, d_minfac, min_fac))

    beta_maxsmooth = [math.log(it[2]) / math.log(it[0]) for it in smooth_items]
    beta_minfac = [math.log(it[3]) / math.log(it[0]) for it in smooth_items]

    chosen = []
    for it in sorted(smooth_items, key=lambda z: -z[2]):
        if all(math.gcd(it[2], prev[2]) == 1 for prev in chosen) and it[2] > 1:
            chosen.append(it)
            if len(chosen) == 3:
                break

    lll_reports = []
    prompt_basis_check = None
    if len(chosen) == 3 and p in [113, 1327, 31397]:
        roots = [it[1] for it in chosen]
        divs = [it[2] for it in chosen]
        r_cnt = 3
        D = divs[0] * divs[1] * divs[2]

        # Check literal prompt polynomials f_{i,j}(x) = x^j (p + x)^i D^{k-i} mod D^k at x_a:
        # At i=1, k=1, j=0: f_{1,0}(x_1) = p + x_1 = m_1, which is ONLY 0 mod d_1, NOT mod D = d_1 d_2 d_3!
        m1 = p + roots[0]
        prompt_basis_check = (m1, D, m1 % D, m1 % divs[0])

        # Test exact CRT congruence lattice L_{k,w} = {F(x) in Z[x]_{<w} : d_a^k | F(x_a) forall a=1..r}
        # across k = 1, 2, 5, 8 for BOTH w = r (no vanishing ideal) and w = r + 1 (rank-1 vanishing ideal Z)!
        for k_pow in [1, 2, 5, 8]:
            mod_list = [d ** k_pow for d in divs]
            Dk = D ** k_pow
            crt_e = []
            for a in range(r_cnt):
                Ma = Dk // mod_list[a]
                inv_Ma = pow(Ma, -1, mod_list[a])
                crt_e.append((Ma * inv_Ma) % Dk)

            for w in [r_cnt, r_cnt + 1]:
                R_j = [
                    sum((roots[a] ** j) * crt_e[a] for a in range(r_cnt)) % Dk
                    for j in range(w)
                ]
                basis = []
                row0 = [0] * w
                row0[0] = Dk
                basis.append(row0)
                for j in range(1, w):
                    row = [0] * w
                    row[0] = (-R_j[j]) % Dk
                    row[j] = H ** j
                    basis.append(row)

                red = lll_reduce(basis)
                v0 = red[0]
                poly_c = [v0[j] // (H ** j) for j in range(w)]
                l1_scaled = sum(abs(x) for x in v0)
                evals = [
                    sum(poly_c[j] * (x_a ** j) for j in range(w))
                    for x_a in roots
                ]
                for a in range(r_cnt):
                    assert evals[a] % mod_list[a] == 0
                ratio_log10 = r_cnt * math.log10(max(1, l1_scaled)) - math.log10(Dk)
                lll_reports.append({
                    "k": k_pow,
                    "w": w,
                    "r": r_cnt,
                    "log10_ratio": ratio_log10,
                    "evals": evals,
                    "all_zero": all(ev == 0 for ev in evals),
                    "poly_c": poly_c,
                })

    return {
        "p": p,
        "H": H,
        "n_smooth": len(smooth_items),
        "min_beta_maxsmooth": min(beta_maxsmooth) if beta_maxsmooth else 0.0,
        "max_beta_maxsmooth": max(beta_maxsmooth) if beta_maxsmooth else 0.0,
        "min_beta_minfac": min(beta_minfac) if beta_minfac else 0.0,
        "chosen": chosen,
        "prompt_basis_check": prompt_basis_check,
        "lll_reports": lll_reports,
    }


def single_divisor_coppersmith_table(p: int):
    """
    Computes exact finite-(k, w) Howgrave-Graham lattice determinant vs modulus bound
    for Coppersmith's unknown-divisor-of-M lattice:
      g_i(x) = (p + x)^i * M^{k - i} (0 <= i < k), x^{i - k} * (p + x)^k (k <= i < w),
    vanishing mod d^k where d = M^beta (oracle best-case M = p, delta = 1):
      det(L) = M^{k(k+1)/2} * H^{w(w-1)/2},  need w * det(L)^{1/w} < d^k = M^{beta * k}.
    Asymptotically as k, w -> inf with k / w -> beta: H < M^{beta^2}.
    """
    _, H, _ = andrica_interval_params(p)
    M = float(p)
    rows = []
    for label, beta in [
        ("maxSmoothDiv (β=1/2, β^2=0.25)", 0.5),
        ("cube-root m/minFac (β=2/3, β^2=4/9)", 2.0 / 3.0),
        ("threshold β=1/√2 (β^2=0.50)", 1.0 / math.sqrt(2.0)),
    ]:
        best_H = 0.0
        best_kw = (1, 2)
        for k in range(1, 45):
            for w in range(k + 1, 95):
                # M^{k(k+1)/(2w)} * H^{(w-1)/2} * w < M^{beta * k}
                exp_M = beta * k - (k * (k + 1)) / (2.0 * w)
                if exp_M <= 0:
                    continue
                rhs = (M ** exp_M) / w
                if rhs <= 0:
                    continue
                h_lim = rhs ** (2.0 / (w - 1))
                if h_lim > best_H:
                    best_H = h_lim
                    best_kw = (k, w)
        rows.append((label, beta, best_kw, best_H, H, best_H / H))
    return rows


# ============================================================================
# 5. Vandermonde Smooth Excess
# ============================================================================

def test_vandermonde_smooth_excess(p: int, spf):
    s, H, U = andrica_interval_params(p)
    S1 = s + 1
    smooth = []
    for m in range(p + 1, U + 1):
        if spf[m] == m:
            continue
        x = m
        max_p = 1
        while x > 1:
            q = spf[x]
            if q > max_p:
                max_p = q
            while x % q == 0:
                x //= q
        if max_p <= S1:
            smooth.append(m)

    r = len(smooth)
    if r < 2:
        return None

    log_det = 0.0
    log_q_le_S1 = 0.0
    for i in range(r):
        for j in range(i + 1, r):
            diff = smooth[j] - smooth[i]
            log_det += math.log(diff)
            x = diff
            while x > 1:
                q = spf[x]
                lq = math.log(q)
                while x % q == 0:
                    if q <= S1:
                        log_q_le_S1 += lq
                    x //= q

    log_superfac = sum(math.lgamma(k + 1) for k in range(1, r))
    fekete_asymp = 0.5 * r * (r - 1) * math.log(max(1.0, H / 4.0))
    return {
        "p": p,
        "H": H,
        "r": r,
        "log_det": log_det,
        "log_superfac": log_superfac,
        "fekete_asymp": fekete_asymp,
        "log_q_le_S1": log_q_le_S1,
        "excess_per_r2": (log_det - log_superfac) / (r * r),
    }


# ============================================================================
# Main Execution
# ============================================================================

def main():
    t0 = time.time()
    LIMIT = 10_010_000
    print(f"[Init] Sieving primes, spf, and Möbius up to {LIMIT:,}...")
    primes, spf = sieve_up_to(LIMIT)
    max_S1 = math.isqrt(LIMIT) + 5
    mu = compute_mobius(max_S1, spf)
    print(f"[Init] Done in {time.time() - t0:.2f}s ({len(primes):,} primes).\n")

    # ------------------------------------------------------------------------
    # PART A: Exact Sub-Möbius LP on 7, 23, 113, 1327 + Verified Float on 31397, 370261
    # ------------------------------------------------------------------------
    print("=" * 88)
    print("PART A: EXACT SUB-MÖBIUS LP ('IsLowerMoebius' C(c)<=0 & Smooth S(m)<=0)")
    print("=" * 88)

    for p in [7, 23, 113, 1327]:
        data = analyze_interval(p, spf, mu)
        res = solve_sub_moebius_lp(data, mu, exact=True)
        hyb_opt, _ = solve_hybrid_penalized_lp(data, mode="wheel30")
        par2_opt, _ = solve_hybrid_penalized_lp(data, mode="parity2")
        min_y0 = min(data["y0"][2:])
        pos_alpha = sum(1 for v in data["alpha"].values() if v > 0)
        neg_alpha = sum(1 for v in data["alpha"].values() if v < 0)
        zero_alpha = sum(1 for v in data["alpha"].values() if v == 0)
        print(
            f"p = {p:6d} | s+1={data['S1']:3d}, H={data['H']:4d}, Δπ={data['delta_pi']:2d}, "
            f"|Smooth|={len(data['smooth']):3d} (α<0:{neg_alpha}, α=0:{zero_alpha}, α>0:{pos_alpha})",
            flush=True,
        )
        print(
            f"           | R_μ={data['R_mu']:+3d} | min y_c(0)={min_y0:+3d} | "
            f"EXACT LP OPT = {res['opt']} ({res['opt_float']:+.4f}) | "
            f"Wheel30 OPT = {hyb_opt:+.3f} | 2*Δπ_c OPT = {par2_opt:+.3f}",
            flush=True,
        )
        active_w = [(j + 2, str(res["w"][j])) for j in range(len(res["w"])) if res["w"][j] != 0]
        active_z = [(data["smooth"][i], str(res["z"][i])) for i in range(len(res["z"])) if res["z"][i] != 0]
        print(f"           | Active w_a = -C(a) > 0 : {active_w}", flush=True)
        print(f"           | Active dual z_m > 0    : {active_z}", flush=True)
        print("-" * 88, flush=True)

    for p in [31397]:
        t1 = time.time()
        data = analyze_interval(p, spf, mu)
        res = solve_sub_moebius_lp(data, mu, exact=False)
        dt_lp = time.time() - t1
        hyb_opt, _ = solve_hybrid_penalized_lp(data, mode="wheel30")
        par2_opt, _ = solve_hybrid_penalized_lp(data, mode="parity2")
        min_y0 = min(data["y0"][2:])
        pos_alpha = sum(1 for v in data["alpha"].values() if v > 0)
        neg_alpha = sum(1 for v in data["alpha"].values() if v < 0)
        zero_alpha = sum(1 for v in data["alpha"].values() if v == 0)
        print(
            f"p = {p:6d} | s+1={data['S1']:3d}, H={data['H']:4d}, Δπ={data['delta_pi']:2d}, "
            f"|Smooth|={len(data['smooth']):3d} (α<0:{neg_alpha}, α=0:{zero_alpha}, α>0:{pos_alpha})",
            flush=True,
        )
        print(
            f"           | R_μ={data['R_mu']:+3d} | min y_c(0)={min_y0:+3d} | "
            f"LP OPT = {res['opt_float']:+.4f} ({res['opt_float']/data['H']:+.4f}*H, {dt_lp:.2f}s) | "
            f"Wheel30 OPT = {hyb_opt:+.3f} | 2*Δπ_c OPT = {par2_opt:+.3f}",
            flush=True,
        )
        sqf_pos = []
        for m, val in data["alpha"].items():
            if val > 0:
                x = m
                facs = []
                sqf = True
                while x > 1:
                    q = spf[x]
                    facs.append(q)
                    x //= q
                    if x % q == 0:
                        sqf = False
                        break
                if sqf:
                    sqf_pos.append((m, facs, val))
        print(f"           | Squarefree Smooth m with α(m)>0 at p=31397: {sqf_pos}", flush=True)
        print("-" * 88, flush=True)

    # ------------------------------------------------------------------------
    # PART B: Exhaustive Scan 5 <= p <= 5,000 + High-Scale Spot Checks > 2,000,000
    # ------------------------------------------------------------------------
    print("\n" + "=" * 88)
    print("PART B: SUB-MÖBIUS LP EXHAUSTIVE SCAN (5 <= p <= 5,000) & >2,000,000 CHECK")
    print("=" * 88)
    pos_primes = []
    n_tested = 0
    n_opt_le_zero = 0
    for p in primes:
        if p < 5:
            continue
        if p > 5000:
            break
        data = analyze_interval(p, spf, mu)
        res = solve_sub_moebius_lp(data, mu, exact=False)
        n_tested += 1
        if res["opt_float"] <= 1e-9:
            n_opt_le_zero += 1
        else:
            pos_primes.append((p, round(res["opt_float"], 4)))

    print(
        f"Primes in [5, 5000]: OPT(n) <= 0 on {n_opt_le_zero}/{n_tested} ({100*n_opt_le_zero/n_tested:.2f}%).\n"
        f"ALL primes in [5, 5000] with OPT(n) > 0 (total {len(pos_primes)}, max p = {pos_primes[-1][0] if pos_primes else None}):\n"
        f"  {pos_primes}"
    )

    print("\nExact Rational Dual Upper-Bound Certificates (OPT(n) <= DualObj(z) < 0) from 3.7×10^5 to 10^7:")
    for p_hi in [370261, 492113, 1357201, 2010733, 4652353, 9999991]:
        t2 = time.time()
        data_hi = analyze_interval(p_hi, spf, mu)
        d_frac, d_flt = fast_exact_dual_certificate_gt_2M(data_hi, wheel30_cap=False)
        _, w30_flt = fast_exact_dual_certificate_gt_2M(data_hi, wheel30_cap=True)
        dt_cert = time.time() - t2
        print(
            f"  p = {p_hi:7d} (H={data_hi['H']:4d}, Δπ={data_hi['delta_pi']:3d}, R_μ={data_hi['R_mu']:+4d}): "
            f"Sub-μ OPT <= {d_flt:+9.4f} ({d_flt/data_hi['H']:+.4f}*H) [exact Q={d_frac}] | "
            f"Wheel30 OPT <= {w30_flt:+8.3f} ({dt_cert*1000:.1f}ms)",
            flush=True,
        )

    # Also test R_mu(n) across ALL 665,193 primes <= 10^7 using fast Möbius divisor sieve / O(sqrt(p))
    # Sample every 500th prime across [2_000_000, 10_000_000] (1,032 primes > 2M) for R_mu(n) & alpha>0!
    neg_rmu_gt_2M = 0
    tot_gt_2M = 0
    min_rmu_gt_2M = (10**9, -1)
    max_rmu_gt_2M = (-10**9, -1)
    idx = 0
    for p in primes:
        if p < 2_000_000 or p > 10_000_000:
            continue
        idx += 1
        if idx % 200 == 0:
            s, H, U = andrica_interval_params(p)
            rmu = sum(mu[d] * ((U // d) - (p // d)) for d in range(1, s + 2))
            tot_gt_2M += 1
            if rmu <= 0:
                neg_rmu_gt_2M += 1
            if rmu < min_rmu_gt_2M[0]:
                min_rmu_gt_2M = (rmu, p)
            if rmu > max_rmu_gt_2M[0]:
                max_rmu_gt_2M = (rmu, p)
    print(
        f"Sampled {tot_gt_2M} primes in [2×10^6, 10^7]: R_μ(n) <= 0 on {neg_rmu_gt_2M}/{tot_gt_2M} "
        f"({100*neg_rmu_gt_2M/tot_gt_2M:.1f}%), range [{min_rmu_gt_2M[0]} at p={min_rmu_gt_2M[1]}, "
        f"+{max_rmu_gt_2M[0]} at p={max_rmu_gt_2M[1]}]."
    )

    # ------------------------------------------------------------------------
    # PART C: Universal Smooth LP & Parametric Log-Ratio Combinations
    # ------------------------------------------------------------------------
    print("\n" + "=" * 88)
    print("PART C: UNIVERSAL SMOOTH LP & POLYNOMIAL / LOG-RATIO WEIGHTS P(log d / log(s+1))")
    print("=" * 88)
    for S1 in [11, 37, 100, 178]:
        st, M_mu, M_opt, n_sm = solve_universal_smooth_lp(S1, spf, mu)
        print(
            f"  Universal Scale s+1={S1:3d} (|Smooth|={n_sm:3d}): "
            f"M(μ)={M_mu:+.6f}, max_{'{IsLowerMoebius & Smooth<=0}'} M(f) = {M_opt:+.6f}"
        )

    for p in [31397, 2010733]:
        data = analyze_interval(p, spf, mu)
        rows = test_parametric_log_weights(data, mu)
        print(f"\n  Parametric β(m) = ∑ μ(d) P(log d / log(s+1)) at p = {p:,} (H={data['H']}, Δπ={data['delta_pi']}):")
        for name, msum, max_cc, max_sm, pos_cnt in rows:
            print(
                f"    {name:22s} | ∑ f(d)N_d={msum:+9.2f} | max C(c)={max_cc:+7.4f} | "
                f"max_Smooth S(m)={max_sm:+7.3f} (#S>0: {pos_cnt}/{len(data['smooth'])})"
            )

    # ------------------------------------------------------------------------
    # PART D: Coppersmith / Howgrave-Graham Lattice & Quotient-Ideal Transition
    # ------------------------------------------------------------------------
    print("\n" + "=" * 88)
    print("PART D: COPPERSMITH / HOWGRAVE-GRAHAM LATTICE & QUOTIENT-IDEAL TRANSITION")
    print("=" * 88)
    for p in [113, 1327, 31397, 2010733, 4652353]:
        rep = test_coppersmith_lattices(p, spf)
        print(
            f"  p={p:7d} (H={rep['H']:4d}): |Smooth|={rep['n_smooth']:4d}, "
            f"maxSmoothDiv β_max={rep['max_beta_maxsmooth']:.4f} (β^2={rep['max_beta_maxsmooth']**2:.4f}<0.5), "
            f"m/minFac β_min={rep['min_beta_minfac']:.4f} (β^2={rep['min_beta_minfac']**2:.4f}<0.5)"
        )
        if rep["prompt_basis_check"]:
            m1, D, modD, mod_d1 = rep["prompt_basis_check"]
            print(
                f"    Prompt f_{{1,0}}(x_1) = p+x_1 = {m1}: (p+x_1) mod d_1 = {mod_d1}, "
                f"but (p+x_1) mod D = {modD} != 0 (D={D})!"
            )
        for lr in rep["lll_reports"]:
            print(
                f"      CRT-LLL (k={lr['k']}, r={lr['r']}, w={lr['w']}): "
                f"log10(‖F(HX)‖_1^r / D^k) = {lr['log10_ratio']:+8.3f} | "
                f"F in Z_{{r,w}} (all F(x_a)==0)? {str(lr['all_zero']):5s} | poly={lr['poly_c']}"
            )

    print("\n  Single-Divisor Finite-(k, w) Howgrave-Graham H_max vs Actual H = 1 + ⌊2√p⌋:")
    for p in [31397, 2010733, 4652353]:
        print(f"    p = {p:,}:")
        for label, beta, kw, best_H, H, ratio in single_divisor_coppersmith_table(p):
            print(
                f"      {label:28s}: opt (k,w)={str(kw):8s} | H_max={best_H:10.2f} vs H={H:4d} "
                f"(H_max / H = {ratio:.4f})"
            )

    # ------------------------------------------------------------------------
    # PART E: Vandermonde Root-Multiplicity & Smooth q-adic Valuation Excess
    # ------------------------------------------------------------------------
    print("\n" + "=" * 88)
    print("PART E: VANDERMONDE ROOT-MULTIPLICITY & SMOOTH q-ADIC VALUATION EXCESS")
    print("=" * 88)
    for p in [113, 1327, 31397, 370261]:
        vr = test_vandermonde_smooth_excess(p, spf)
        print(
            f"  p={p:6d} | r=|Smooth|={vr['r']:3d}, H={vr['H']:4d} | "
            f"log|det V|={vr['log_det']:10.2f} | log(0!..r-1!)={vr['log_superfac']:10.2f} | "
            f"Fekete={vr['fekete_asymp']:10.2f} | (log|detV|-logSF)/r^2 = {vr['excess_per_r2']:.4f}"
        )


if __name__ == "__main__":
    main()

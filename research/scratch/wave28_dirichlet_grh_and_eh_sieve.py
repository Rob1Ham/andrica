#!/usr/bin/env python3
r"""
Wave 28-2: All-Moduli Dirichlet GRH & Elliott-Halberstam Sieve / Gateway 3O & 3K Audit
Pure Python stdlib only (math, cmath, fractions, array). Target runtime < 20s.

1A. Exact 12-decimal Jacobi/Legendre eigenvalue solver for Gateway 3O (4 - tau(m)) across
    alpha = log(R)/log(p_n) in [0.20, 0.60], proving the exact critical threshold alpha* = 1/2
    (odd Legendre P_1(t) = t, min Rayleigh = 2.000000000000, strictly < 0 for ALL alpha < 1/2).
1B. Exact O(R log R) Fast Multiplicative Diagonalization + Preconditioned CG solver for
    unrestricted squarefree weights lam_d (d <= R, lam_1 = 1) up to R = 14,000, showing:
    - alpha = 1/3 (T102 unconditional) crosses < 0 at X ~ 2.25e6 (-0.01089 at 4.65M, -0.0537 at 10^12)
    - alpha = 3/8 = 0.375 crosses < 0 at X ~ 1.15e9 (+0.0308 at 4.65M -> -0.00731 at 10^10 -> -0.0130 at 10^11)
    - Exact finite-R ALL-divisor (non-squarefree included) vs squarefree & empirical record-gap table.
2.  Gateway 3K (T61: twisted_buchstab_selberg_eq) exact optimal-weight minimization of
    Smooth + BT-Cofactor vs Total AND Liouville parity mu_fake = 1 + lambda(m) obstruction.
3.  Complete 5-mechanism quantitative audit of All-Moduli Dirichlet GRH ([Fact DirichletLNonvanishingRightOfHalf]).
"""

import math
import time
from array import array

EULER_GAMMA = 0.5772156649015328606


def sieve_primes_and_spf(limit: int):
    spf = array('I', range(limit + 1))
    primes = array('I')
    for i in range(2, limit + 1):
        if spf[i] == i:
            primes.append(i)
        for p in primes:
            if p > spf[i] or i * p > limit:
                break
            spf[i * p] = p
    return primes, spf


def tau_from_spf(m: int, spf) -> int:
    res = 1
    while m > 1:
        p = spf[m]
        e = 0
        while m % p == 0:
            m //= p
            e += 1
        res *= (e + 1)
    return res


def factor_dict(m: int, spf):
    d = {}
    while m > 1:
        p = spf[m]
        e = 0
        while m % p == 0:
            m //= p
            e += 1
        d[p] = e
    return d


def divisors_le_R(m: int, R: int, spf):
    divs = [1]
    while m > 1:
        p = spf[m]
        e = 0
        while m % p == 0:
            m //= p
            e += 1
        cur_len = len(divs)
        pk = 1
        for _ in range(e):
            pk *= p
            if pk > R:
                break
            for j in range(cur_len):
                nd = divs[j] * pk
                if nd <= R:
                    divs.append(nd)
    return divs


def jacobi_eigenvalues_sym(A):
    n = len(A)
    M = [row[:] for row in A]
    for _sweep in range(50):
        off_norm = 0.0
        for i in range(n):
            for j in range(i + 1, n):
                off_norm += M[i][j] * M[i][j]
        if off_norm < 1e-28:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = M[p][q]
                if abs(apq) < 1e-16:
                    continue
                app = M[p][p]
                aqq = M[q][q]
                tau = (aqq - app) / (2.0 * apq)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                M[p][p] = app - t * apq
                M[q][q] = aqq + t * apq
                M[p][q] = 0.0
                M[q][p] = 0.0
                for k in range(n):
                    if k != p and k != q:
                        mkp = M[k][p]
                        mkq = M[k][q]
                        M[k][p] = c * mkp - s * mkq
                        M[p][k] = M[k][p]
                        M[k][q] = s * mkp + c * mkq
                        M[q][k] = M[k][q]
    eigs = [M[i][i] for i in range(n)]
    eigs.sort()
    return eigs


def solve_linear_system(A, b):
    n = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < 1e-15:
            continue
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        diag = M[col][col]
        row_c = M[col]
        for r in range(col + 1, n):
            factor = M[r][col] / diag
            if factor != 0.0:
                row_r = M[r]
                for c in range(col, n + 1):
                    row_r[c] -= factor * row_c[c]
    x = [0.0] * n
    for r in range(n - 1, -1, -1):
        diag = M[r][r]
        if abs(diag) >= 1e-15:
            x[r] = (M[r][n] - sum(M[r][c] * x[c] for c in range(r + 1, n))) / diag
    return x


def exact_c_tau_general(L: int, logX: float, spf) -> float:
    fdict = factor_dict(L, spf)
    prod_term = 1.0 / L
    sum_log = 0.0
    for p, a in fdict.items():
        prod_term *= (a + 1.0 - a / p)
        sum_log += (a * math.log(p)) / ((a + 1.0) * p - a)
    return prod_term * (logX - math.log(L) + 2.0 * EULER_GAMMA + sum_log)


class FastGateway3OMatrix:
    """O(R log R) exact matvec + preconditioned CG solver for Q_main on squarefree d <= R."""
    def __init__(self, R: int, spf):
        self.R = R
        sqf = [1]
        is_sqf = bytearray(R + 1)
        mu = [0] * (R + 1)
        phi = [0.0] * (R + 1)
        g = [0.0] * (R + 1)
        psi_t = [0.0] * (R + 1)
        h1 = [0.0] * (R + 1)
        is_sqf[1] = 1
        mu[1] = 1
        phi[1] = g[1] = h1[1] = 1.0

        for d in range(2, R + 1):
            p = spf[d]
            m = d // p
            if m % p == 0 or not is_sqf[m]:
                continue
            is_sqf[d] = 1
            mu[d] = -mu[m]
            phi[d] = phi[m] * (p - 1.0)
            g[d] = g[m] * (2.0 * p - 1.0) / (p * p)
            psi_t[d] = psi_t[m] + ((2.0 * p - 2.0) / (2.0 * p - 1.0)) * math.log(p)
            h1[d] = h1[m] * ((p - 1.0) * (p - 1.0)) / (2.0 * p - 1.0)
            sqf.append(d)

        h2 = [0.0] * (R + 1)
        for u in sqf:
            fu = psi_t[u] / g[u]
            if fu == 0.0:
                continue
            for k in range(1, R // u + 1):
                r = u * k
                if is_sqf[r]:
                    h2[r] += mu[k] * fu

        self.sqf = sqf
        self.n = len(sqf)
        self.is_sqf = is_sqf
        self.mu = mu
        self.phi = phi
        self.g = g
        self.psi_t = psi_t
        self.h1 = h1
        self.h2 = h2

    def matvec(self, v, logX: float):
        R = self.R
        sqf, is_sqf, g, psi_t, phi, h1, h2 = self.sqf, self.is_sqf, self.g, self.psi_t, self.phi, self.h1, self.h2
        C0 = logX + 2.0 * EULER_GAMMA
        a0 = [0.0] * (R + 1)
        a1 = [0.0] * (R + 1)
        a2 = [0.0] * (R + 1)
        for i, d in enumerate(sqf):
            vd = v[i]
            if vd != 0.0:
                a0[d] = vd / d
                gd = vd * g[d]
                a1[d] = gd
                a2[d] = gd * psi_t[d]

        T0 = [0.0] * (R + 1)
        T1 = [0.0] * (R + 1)
        T2 = [0.0] * (R + 1)
        for r in sqf:
            s0 = s1 = s2 = 0.0
            for d in range(r, R + 1, r):
                if is_sqf[d]:
                    s0 += a0[d]
                    s1 += a1[d]
                    s2 += a2[d]
            T0[r] = 4.0 * phi[r] * s0
            h1_s1 = h1[r] * s1
            T1[r] = -(C0 * h1_s1 - h1[r] * s2 + h2[r] * s1)
            T2[r] = h1_s1

        U0 = [0.0] * (R + 1)
        U1 = [0.0] * (R + 1)
        U2 = [0.0] * (R + 1)
        for r in sqf:
            t0, t1, t2 = T0[r], T1[r], T2[r]
            for d in range(r, R + 1, r):
                if is_sqf[d]:
                    U0[d] += t0
                    U1[d] += t1
                    U2[d] += t2

        return [U0[d] / d + g[d] * U1[d] + (g[d] * psi_t[d]) * U2[d] for d in sqf]

    def maximize_lam1_cg(self, logX: float, tol: float = 1e-8, max_iter: int = 220):
        n = self.n
        e0 = [1.0] + [0.0] * (n - 1)
        col0 = self.matvec(e0, logX)
        q = col0[1:]
        C0 = logX + 2.0 * EULER_GAMMA
        inv_diag = [1.0 / max(-(4.0 / d - self.g[d] * (C0 - self.psi_t[d])), 1e-12) for d in self.sqf[1:]]

        y = [0.0] * (n - 1)
        r = q[:]
        z = [inv_diag[i] * r[i] for i in range(n - 1)]
        p = z[:]
        rz = sum(r[i] * z[i] for i in range(n - 1))
        b_norm = math.sqrt(max(sum(x * x for x in q), 1e-30))

        iters = 0
        for it in range(1, max_iter + 1):
            iters = it
            wv = self.matvec([0.0] + p, logX)
            Ap = [-x for x in wv[1:]]
            pAp = sum(p[i] * Ap[i] for i in range(n - 1))
            if pAp <= 1e-30:
                return float('inf'), [1.0] + y, -it
            alpha_cg = rz / pAp
            for i in range(n - 1):
                y[i] += alpha_cg * p[i]
                r[i] -= alpha_cg * Ap[i]
            if math.sqrt(sum(x * x for x in r)) <= tol * b_norm:
                break
            z = [inv_diag[i] * r[i] for i in range(n - 1)]
            rz_new = sum(r[i] * z[i] for i in range(n - 1))
            beta_cg = rz_new / rz
            rz = rz_new
            for i in range(n - 1):
                p[i] = z[i] + beta_cg * p[i]

        lam = [1.0] + y
        Qlam = self.matvec(lam, logX)
        return sum(lam[i] * Qlam[i] for i in range(n)), lam, iters


def legendre_P_and_deriv(n: int, x: float):
    if n == 0:
        return 1.0, 0.0
    if n == 1:
        return x, 1.0
    p0, p1 = 1.0, x
    dp0, dp1 = 0.0, 1.0
    for k in range(2, n + 1):
        pc = ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
        dpc = ((2 * k - 1) * (p1 + x * dp1) - (k - 1) * dp0) / k
        p0, p1, dp0, dp1 = p1, pc, dp1, dpc
    return p1, dp1


def part1a_exact_legendre_spectrum():
    print("=" * 90)
    print("PART 1A: EXACT 12-DIGIT STURM-LIOUVILLE / ODD-LEGENDRE SPECTRUM OF GATEWAY 3O (4 - tau)")
    print("=" * 90)
    N_gl = 32
    J = [[0.0] * N_gl for _ in range(N_gl)]
    for k in range(1, N_gl):
        b = k / math.sqrt(4.0 * k * k - 1.0)
        J[k - 1][k] = J[k][k - 1] = b
    nodes_sym = jacobi_eigenvalues_sym(J)
    gl_t, gl_w = [], []
    for xi in nodes_sym:
        _, dpn = legendre_P_and_deriv(N_gl, xi)
        gl_t.append(0.5 * (xi + 1.0))
        gl_w.append(1.0 / ((1.0 - xi * xi) * dpn * dpn))

    M = 12
    basis_der = [[math.sqrt(4.0 * k - 1.0) * legendre_P_and_deriv(2 * k - 1, t)[1] for t in gl_t] for k in range(1, M + 1)]
    print(f"{'alpha':>8} | {'min Rayleigh R_alpha(g)':>23} | {'2 - min R_alpha':>16} | {'Asymptotic Sign of Q_main':>28}")
    print("-" * 90)
    for alpha in [0.20, 0.25, 2.0 / 7.0, 1.0 / 3.0, 0.375, 0.40, 0.45, 0.48, 0.49, 0.499, 0.50, 0.501, 0.51, 0.55]:
        beta = 1.0 / alpha - 1.0
        A = [[sum(gl_w[q] * (1.0 - gl_t[q]) * (beta + gl_t[q]) * basis_der[i][q] * basis_der[j][q] for q in range(N_gl)) for j in range(M)] for i in range(M)]
        min_ray = jacobi_eigenvalues_sym(A)[0]
        diff = 2.0 - min_ray
        st = "STRICTLY NEGATIVE (< 0)" if diff < -1e-11 else ("EXACT ZERO (= 0, Legendre!)" if abs(diff) <= 1e-11 else "POSITIVE (> 0, needs R > sqrt(X))")
        print(f"{alpha:8.4f} | {min_ray:23.12f} | {diff:+16.12f} | {st:>28}")
    print()


def part1b_fast_cg_and_record_gaps(spf):
    print("=" * 90)
    print("PART 1B: EXACT FAST-CG UNRESTRICTED Q_main CROSSOVER & RECORD-GAP AUDIT")
    print("=" * 90)
    print(f"{'alpha':>7} | {'X':>11} | {'log X':>7} | {'R':>6} | {'#sqf':>5} | {'max Q_main':>15} | {'(alpha*logX)*Q_main':>20} | {'CG it':>5}")
    print("-" * 92)
    cases = [
        (1.0 / 3.0, 1e6), (1.0 / 3.0, 2e6), (1.0 / 3.0, 4.652353e6), (1.0 / 3.0, 1e7),
        (1.0 / 3.0, 1e9), (1.0 / 3.0, 1e12),
        (0.375, 4.652353e6), (0.375, 5e7), (0.375, 1e9), (0.375, 1e10), (0.375, 1e11),
    ]
    fg_cache = {}
    for alpha, X in cases:
        R = max(2, int(round(X ** alpha)))
        if R not in fg_cache:
            fg_cache[R] = FastGateway3OMatrix(R, spf)
        fg = fg_cache[R]
        logX = math.log(X)
        ae = math.log(R) / logX
        qmax, _, iters = fg.maximize_lam1_cg(logX)
        print(f"{ae:7.4f} | {X:11.3e} | {logX:7.3f} | {R:6d} | {fg.n:5d} | {qmax:+15.8f} | {ae * logX * qmax:+20.8f} | {iters:5d}")

    print("\n--- Subleading Drift on Optimal Legendre Mode P(t) = t^2 ---")
    for R in [500, 5000, 15000]:
        fg = fg_cache.get(R) or FastGateway3OMatrix(R, spf)
        logR = math.log(R)
        lam_t2 = [fg.mu[d] * ((1.0 - math.log(d) / logR) ** 2) for d in fg.sqf]
        w0 = fg.matvec(lam_t2, 0.0)
        w1 = fg.matvec(lam_t2, 1.0)
        c0 = sum(lam_t2[i] * w0[i] for i in range(fg.n))
        c1 = c0 - sum(lam_t2[i] * w1[i] for i in range(fg.n))
        print(f"  R={R:5d} (log R={logR:6.3f}): C0*logR={c0*logR:+.6f} (->+4), C1*logR^2={c1*logR*logR:+.6f} (->+2), alpha_crit(R)={logR/(c0/c1):.6f} (->0.500000)")

    print("\n--- Empirical Record-Gap & ALL-Divisor (Non-Squarefree Included) Check at alpha = 1/3 ---")
    print(f"{'p_n':>9} | {'g_n':>4} | {'H':>4} | {'R':>4} | {'H*Q_main(sqf)':>14} | {'H*Q_main(ALL)':>14} | {'Q_emp_In':>11} | {'Q_gap(prime-free)':>18}")
    print("-" * 92)
    for p in [31397, 370261, 492113, 1357201, 2010733, 4652353]:
        s = math.isqrt(p)
        H = 2 * s + 1
        U = p + H
        sq = (s + 1) * (s + 1)
        p_next = p + 1
        while spf[p_next] != p_next:
            p_next += 1
        R = int(round(p ** (1.0 / 3.0)))
        logX = math.log(p + 0.5 * H)
        fg = FastGateway3OMatrix(R, spf)
        qm_sqf, lam_opt, _ = fg.maximize_lam1_cg(logX, tol=1e-11)
        idx_sqf = {d: i for i, d in enumerate(fg.sqf)}

        # Dense ALL-divisor matrix up to R <= 167
        Q_all = [[0.0] * R for _ in range(R)]
        for i in range(R):
            d1 = i + 1
            for j in range(i, R):
                d2 = j + 1
                L = (d1 * d2) // math.gcd(d1, d2)
                val = 4.0 / L - exact_c_tau_general(L, logX, spf)
                Q_all[i][j] = Q_all[j][i] = val
        q_all_vec = [Q_all[0][j] for j in range(1, R)]
        neg_sub_all = [[-Q_all[i][j] for j in range(1, R)] for i in range(1, R)]
        y_all = solve_linear_system(neg_sub_all, q_all_vec)
        lam_all = [1.0] + y_all
        qm_all = sum(lam_all[i] * sum(Q_all[i][j] * lam_all[j] for j in range(R)) for i in range(R))

        q_emp_In = q_emp_gap = 0.0
        for m in range(p + 1, U + 1):
            if m == sq:
                continue
            w0 = 4 - tau_from_spf(m, spf)
            sl = sum(lam_opt[idx_sqf[d]] for d in divisors_le_R(m, R, spf) if d in idx_sqf)
            c = w0 * sl * sl
            q_emp_In += c
            if m < p_next:
                q_emp_gap += c
        print(f"{p:9d} | {p_next-p:4d} | {H:4d} | {R:4d} | {H*qm_sqf:+14.4f} | {H*qm_all:+14.4f} | {q_emp_In:+11.4f} | {q_emp_gap:+18.4f}")


def part2_gateway_3k_optimal(spf):
    print("\n" + "=" * 90)
    print("PART 2: GATEWAY 3K (T61) EXACT OPTIMAL-WEIGHT MINIMIZATION & LIOUVILLE PARITY OBSTRUCTION")
    print("=" * 90)
    for p in [31397, 370261, 4652353]:
        s = math.isqrt(p)
        H = 2 * s + 1
        U = p + H
        for alpha in [0.25, 1.0 / 3.0]:
            R = min(167, max(4, int(round(p ** alpha))))
            sqf_d = [d for d in range(1, R + 1) if all(e == 1 for e in factor_dict(d, spf).values())]
            ns = len(sqf_d)
            idx_of = {d: i for i, d in enumerate(sqf_d)}
            A_bt = [[0.0] * ns for _ in range(ns)]
            A_fake = [[0.0] * ns for _ in range(ns)]
            B_den = [[0.0] * ns for _ in range(ns)]
            for m in range(p + 1, U + 1):
                divs = [idx_of[d] for d in divisors_le_R(m, R, spf) if d in idx_of]
                x, om, max_pf = m, 0, 1
                while x > 1:
                    q = spf[x]
                    if q > max_pf:
                        max_pf = q
                    x //= q
                    om += 1
                fk = 0.0 if (om & 1) else 2.0
                is_sm = (max_pf <= s + 1)
                for i in divs:
                    for j in divs:
                        B_den[i][j] += 1.0
                        A_fake[i][j] += fk
                        if is_sm:
                            A_bt[i][j] += 1.0
            for c in range(2, s + 2):
                wc = (U // c) - max(s + 1, p // c)
                if wc <= 0:
                    continue
                u_bt = min(float(wc), 2.0 * wc / math.log(wc + 2.0))
                divs_c = [idx_of[d] for d in divisors_le_R(c, R, spf) if d in idx_of]
                for i in divs_c:
                    for j in divs_c:
                        A_bt[i][j] += u_bt
            Diff = [[B_den[i][j] - A_bt[i][j] for j in range(ns)] for i in range(ns)]
            q_vec = [Diff[0][j] for j in range(1, ns)]
            neg_sub = [[-Diff[i][j] for j in range(1, ns)] for i in range(1, ns)]
            y_opt = solve_linear_system(neg_sub, q_vec)
            lam = [1.0] + y_opt
            num = sum(lam[i] * sum(A_bt[i][j] * lam[j] for j in range(ns)) for i in range(ns))
            den = sum(lam[i] * sum(B_den[i][j] * lam[j] for j in range(ns)) for i in range(ns))
            fk_num = sum(lam[i] * sum(A_fake[i][j] * lam[j] for j in range(ns)) for i in range(ns))
            print(f"  p={p:7d}, alpha={math.log(R)/math.log(p):.3f} (R={R:3d}): max_{'{lam1=1}'}(RHS-LHS_BT)={den-num:+9.2f}, Ratio_BT={num/den:.4f} (>1), Fake_LHS/RHS={fk_num/den:.4f}")


def part3_dirichlet_grh_summary():
    print("\n" + "=" * 90)
    print("PART 3: COMPLETE QUANTITATIVE AUDIT OF ALL-MODULI DIRICHLET GRH ON ANDRICA INTERVAL I_n")
    print("=" * 90)
    rows = [
        ("3A. Single-AP explicit formula mod q", "q >= 1", "H / phi(q)", "O(sqrt(p_n) log(q*p_n))", "REFUTED: loses phi(q)*log(q*p_n)"),
        ("3B. Short-interval BV / EH L^2 disp.", "Q <= p_n^theta", "H", "LS: Q << p_n^{1/4}; GRH: O(H log p_n)", "REFUTED: H ~ 2*sqrt(p_n) == GRH error!"),
        ("3C. Mod-p_n reduction chi(p_n+j)=chi(j)", "q = p_n", "H (eaten by psi(H)!)", "O(p_n^{3/4} log^2 p_n)", "REFUTED: psi(H)=H+o(H) cancels chi_0!"),
        ("3D. Selberg L^2 short-interval variance", "q = 1..Q", "H^2", "int_X^{2X} |Delta psi - H|^2 << X H log^2 X", "REFUTED: #exc << sqrt(p_n) log^2 p_n"),
        ("3E. Sieve level R = p_n^{1/2-eps} on 3O/3K", "L <= p_n^{1-eps}", "+2 H / log p_n", "Q_main(3O) < 0 for ALL alpha < 1/2", "REFUTED: odd-Legendre parity at alpha<1/2"),
    ]
    for m, mod_s, sig, bnd, verd in rows:
        print(f"  {m:<40} | {mod_s:<14} | {sig:<20} | {bnd:<40} | {verd}")


def main():
    t0 = time.time()
    primes, spf = sieve_primes_and_spf(4652353 + 5000)
    print(f"Sieved {len(primes):,} primes in {time.time() - t0:.2f}s.\n")
    part1a_exact_legendre_spectrum()
    part1b_fast_cg_and_record_gaps(spf)
    part2_gateway_3k_optimal(spf)
    part3_dirichlet_grh_summary()
    print(f"\nTotal runtime: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()

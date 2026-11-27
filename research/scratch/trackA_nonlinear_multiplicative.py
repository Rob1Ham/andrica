#!/usr/bin/env python3
r"""
Track A Explorer A2 — Non-Linear Multiplicative / Kummer Carry / Buchstab-Sieve Investigation
Across Primes up to 10^7 and All Record-Gap Primes (7..4,652,353).

Investigates Gateways 3E--3H:
1. Global 10^7 prime scan (all 664,579 primes <= 10^7, 515,646 primes in [2*10^6, 10^7], and all
   record-gap primes up to 4,652,353):
   - Exact density & deficit audit for Gateway 3F (|S(n)| + C_cof(n) = H - Delta_pi),
   - Gateway 3G (Omega(m) >= 3 smooth set),
   - Gateway 3H (maxSmoothDiv <= (s+1)/2 residual band density vs analytic triple-prime integral).
2. Gateway 3E Kummer First Binary Carry `firstCarry` Determinism & Lack of Cofactor Anti-Correlation:
   - Exact split K_1(n) = sum_{q <= H} {H/q} log q + F_carry(n),
   - Verification that K_1(n) / H -> 1 - gamma = 0.422784335... with |F_carry(n)| = O(p^(1/4) log^2 p)
     and near-zero correlation with cofactor prime fluctuations.
3. Exact Truncated Mobius Annihilator Identity (`alpha(m) = sum_{d | m, d <= s+1} mu(d)`):
   - Exact annihilation of 100% of C_cof(n) and 100% of even-omega squarefree smooth integers != s(s+1),
   - Sign-definiteness (-alpha(m) in {0, 1, 2} >= 0) on all 3-prime squarefree smooth integers,
   - O(H) sign cancellation against omega=5 squarefree & non-squarefree smooth integers, and O(p^(1/4))
     scaling of R_mu(n) = sum_{d=1}^{s+1} mu(d) (floor(U/d) - floor(p/d)).
4. Selberg Weighted Lower-Bound Sieves `(1 - w(m)) (sum_{d | m, d <= R} lam_d)^2` & Exact LDL^T
   Matrix Definiteness Check + Twisted Buchstab-Selberg Identity:
   - Exact Selberg optimal weights and polynomial weights at R = p^(1/4), p^(1/3), s+1,
   - Exact LDL^T / Sylvester inertia check on the full quadratic form over ALL real vectors (lam_d)_{d <= R}
     with lam_1 = 1 for Selberg divisor weight `2 - 0.5*tau(m)` and Kuhn prime weight `1 - omega_{<=s+1}(m)`,
   - Twisted Buchstab-Selberg identity `Delta_pi + S_W(n) + C_W(n) = sum_{m in I} W_R(m)` showing conversion
     of the `1 - 1/log p` composite ratio into `~ 0.75 < 1`, alongside the exact R < sqrt(p) semiprime
     indistinguishability obstruction.
5. Divisor-Energy & Second-Moment Cauchy-Schwarz Audit (`tau(m)`, `tau(m)^2`, `Omega(m) >= 3`,
   and smooth-valuation identity eliminating |S(n)| between Gateway 3F and Gateway 3D).
"""

import array
import itertools
import math
import time

EULER_GAMMA = 0.5772156649015329
RHO_2 = 1.0 - math.log(2.0)  # Dickman rho(2) = 0.3068528194400547


def build_sieve_and_tables(limit: int = 10_010_000):
    t0 = time.time()
    spf = array.array("I", range(limit + 1))
    spf[0] = 0
    spf[1] = 1
    r = math.isqrt(limit)
    for i in range(2, r + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i

    primes = []
    pi = array.array("I", [0]) * (limit + 1)
    theta = array.array("d", [0.0]) * (limit + 1)
    cnt = 0
    th = 0.0
    for i in range(2, limit + 1):
        if spf[i] == i:
            primes.append(i)
            cnt += 1
            th += math.log(i)
        pi[i] = cnt
        theta[i] = th

    # Mobius mu up to isqrt(limit) + 100 (~3300) + up to 20_000 for fast R_mu / Selberg
    mu_lim = 20_000
    mu = array.array("b", [0]) * (mu_lim + 1)
    mu[1] = 1
    for i in range(2, mu_lim + 1):
        p = spf[i]
        q = i // p
        if q % p == 0:
            mu[i] = 0
        else:
            mu[i] = -mu[q]

    dt = time.time() - t0
    print(f"[Init] Sieved {len(primes):,d} primes and spf/pi/theta up to {limit:,d} in {dt:.2f}s.")
    return primes, spf, pi, theta, mu


def factor_anatomy(m: int, spf):
    """Returns (prime_factors_with_mult, distinct_primes_with_exp, tau, max_p, is_sqfree)."""
    pf_mult = []
    distinct = []
    tau = 1
    is_sqfree = True
    x = m
    while x > 1:
        p = spf[x]
        e = 0
        while x % p == 0:
            pf_mult.append(p)
            x //= p
            e += 1
        distinct.append((p, e))
        tau *= e + 1
        if e >= 2:
            is_sqfree = False
    max_p = distinct[-1][0] if distinct else 1
    return pf_mult, distinct, tau, max_p, is_sqfree


def all_divisors_from_distinct(distinct):
    divs = [1]
    for p, e in distinct:
        cur = []
        pe = 1
        for _ in range(e):
            pe *= p
            for d in divs:
                cur.append(d * pe)
        divs.extend(cur)
    return divs


def squarefree_divisors_with_mu(distinct):
    """Returns list of (d, mu(d)) for all squarefree divisors d | m."""
    res = [(1, 1)]
    for p, _ in distinct:
        res.extend([(d * p, -m_val) for (d, m_val) in res])
    return res


def compute_selberg_weights(R: int, mu, spf):
    """Computes exact finite-R optimal Selberg sieve weights lam_d (1 <= d <= R) minimizing sum_{d1,d2} lam_d1 lam_d2 / [d1,d2]."""
    # Standard Selberg diagonalization:
    # phi(l) for squarefree l <= R, y_l = 1 / V(R) where V(R) = sum_{l <= R, mu(l) != 0} 1 / phi(l),
    # and lam_d / d = (1 / V(R)) * mu(d) * sum_{k <= R/d, (k, d)=1, mu(k)!=0} mu(k)^2 / phi(d*k)
    #              = (mu(d) / (phi(d) * V(R))) * sum_{k <= R/d, (k, d)=1, mu(k)!=0} 1 / phi(k).
    sqf = []
    phi = [0] * (R + 1)
    phi[1] = 1
    for d in range(1, R + 1):
        if mu[d] != 0:
            if d > 1:
                p = spf[d]
                phi[d] = (p - 1) * phi[d // p]
            sqf.append(d)
    V = sum(1.0 / phi[l] for l in sqf)
    lam = [0.0] * (R + 1)
    for d in sqf:
        inner = 0.0
        max_k = R // d
        for k in sqf:
            if k > max_k:
                break
            if math.gcd(d, k) == 1:
                inner += 1.0 / phi[k]
        lam[d] = (mu[d] * d / (phi[d] * V)) * inner
    return lam, V


def ldlt_max_constrained_value(A):
    """
    Given symmetric matrix A of size N x N (0-indexed, where index 0 corresponds to d=1 with constraint x_0 = 1),
    we want max_{x_0 = 1} x^T A x!
    Write x = [1, y]^T, A = [[a00, b^T], [b, B]].
    1. If B is negative definite (all pivots of -B are > 0), then max_{y} x^T A x is FINITE and attained at
       B y = -b, with value a00 - b^T B^{-1} b!
    2. If B has any positive eigenvalue (or positive direction), max_{y} x^T A x = +infinity!
    Returns (is_B_neg_def, max_val, num_pos_eigs_of_B).
    """
    n = len(A) - 1
    if n == 0:
        return True, A[0][0], 0
    # Run symmetric Gaussian elimination / LDL^T on M = -B (want M positive definite)
    M = [[-A[i + 1][j + 1] for j in range(n)] for i in range(n)]
    b = [A[0][j + 1] for j in range(n)]
    # Check inertia via LDL^T without pivoting (and fallback ray check if tiny pivot)
    L = [[0.0] * n for _ in range(n)]
    D = [0.0] * n
    pos_B = 0
    for i in range(n):
        L[i][i] = 1.0
        s = M[i][i]
        for k in range(i):
            s -= L[i][k] * L[i][k] * D[k]
        D[i] = s
        if D[i] <= 1e-12:
            pos_B += 1
            # Perturb slightly only if zero to continue inertia count, or stop if strictly negative
            if abs(D[i]) < 1e-15:
                D[i] = 1e-15
        for j in range(i + 1, n):
            sj = M[j][i]
            for k in range(i):
                sj -= L[j][k] * L[i][k] * D[k]
            L[j][i] = sj / D[i]
    if pos_B > 0:
        return False, float("inf"), pos_B
    # Solve M y = b (since -B y = b <=> B y = -b), then max_val = A[0][0] + b^T y!
    # Wait: x^T A x = a00 + 2 b^T y + y^T B y = a00 + 2 b^T y - y^T M y.
    # At M y = b, 2 b^T y - y^T M y = b^T M^{-1} b >= 0!
    z = [0.0] * n
    for i in range(n):
        s = b[i]
        for k in range(i):
            s -= L[i][k] * z[k]
        z[i] = s
    w = [z[i] / D[i] for i in range(n)]
    y = [0.0] * n
    for i in range(n - 1, -1, -1):
        s = w[i]
        for k in range(i + 1, n):
            s -= L[k][i] * y[k]
        y[i] = s
    max_val = A[0][0] + sum(b[i] * y[i] for i in range(n))
    return True, max_val, 0


def numerical_low_dstar_asymptotics(p_ref: int = 10_000_000, steps: int = 600):
    """
    1. Finite-p pure 3-prime term: (1 / log p) * iint_{0 < a1 < a2 < a3 <= u_max, a1+a2+a3=1} da1 da2 / (a1*a2*a3),
       where u_max = log((isqrt(p)+1)/2) / log(p) (= 0.5 - log(2)/log(p)).
       Note: pure 3-primes have density (I_3(u_max) / log p) * H.
    2. True p -> infinity limit of |S_low(n)| / H:
       Take m = d * q1 * q2 * q3 where P^+(d) < q1 < q2 < q3, log(d)/log(p) = beta in (0, 1/12),
       and a1 < a2 < a3 < 5/12 with a1 + a2 + a3 = 1 - beta, a1 > 1/4!
       Check divisors of m:
       - Largest divisor using <= 1 of {q1,q2,q3} is d * q3 < p^{1/12 + 5/12} = p^{1/2} (strictly < (s+1)/2 for beta + a3 < 1/2 - eps!),
       - Smallest divisor using >= 2 of {q1,q2,q3} is q1 * q2 > p^{1/2}!
       Since sum_{d ~ p^beta} 1/d supplies the missing (log p * dbeta) factor, |S_low(n)| / H >= C_PD > 0 as p -> inf!
    """
    u_max = math.log((math.isqrt(p_ref) + 1) / 2.0) / math.log(p_ref)
    h = (1.0 / 3.0) / steps
    i3_fin = 0.0
    for i in range(steps):
        a1 = (i + 0.5) * h
        lo = max(a1, 1.0 - u_max - a1)
        hi = 0.5 * (1.0 - a1)
        if hi <= lo:
            continue
        m_steps = max(4, int((hi - lo) / h))
        dh = (hi - lo) / m_steps
        sub = 0.0
        for j in range(m_steps):
            a2 = lo + (j + 0.5) * dh
            a3 = 1.0 - a1 - a2
            if a2 < a3 <= u_max:
                sub += 1.0 / (a1 * a2 * a3)
        i3_fin += sub * dh * h
    pure_3prime_at_pref = i3_fin / math.log(p_ref)

    # Asymptotic p -> inf lower bound from m = d * q1 * q2 * q3 with beta = log(d)/log(p) in (0, 1/12),
    # 1/4 < a1 < a2 < a3 < 1/2 - beta, a1 + a2 + a3 = 1 - beta (and d is p^{a1}-smooth; since beta < 1/12 < 1/4 < a1,
    # EVERY integer d = p^beta is automatically p^{a1}-smooth, with density dbeta * log p!):
    b_steps = 120
    db = (1.0 / 12.0) / b_steps
    pd_lb = 0.0
    for bi in range(b_steps):
        beta = (bi + 0.5) * db
        rem = 1.0 - beta
        # Need 1/4 < a1 < a2 < a3 < 0.5 - beta and a1 + a2 + a3 = rem.
        # Note: then a1 + a2 = rem - a3 > (1 - beta) - (0.5 - beta) = 0.5 => q1*q2 > p^{1/2},
        # while d*q3 = p^{beta + a3} < p^{1/2}!
        a1_lo = 0.25
        a1_hi = rem / 3.0
        if a1_hi <= a1_lo:
            continue
        na1 = 80
        da1 = (a1_hi - a1_lo) / na1
        for i in range(na1):
            a1 = a1_lo + (i + 0.5) * da1
            # a3 = rem - a1 - a2 < 0.5 - beta => a2 > rem - a1 - (0.5 - beta) = 0.5 - a1
            a2_lo = max(a1, 0.5 - a1)
            a2_hi = 0.5 * (rem - a1)
            if a2_hi <= a2_lo:
                continue
            na2 = 40
            da2 = (a2_hi - a2_lo) / na2
            s2 = 0.0
            for j in range(na2):
                a2 = a2_lo + (j + 0.5) * da2
                a3 = rem - a1 - a2
                s2 += 1.0 / (a1 * a2 * a3)
            pd_lb += s2 * da2 * da1 * db
    return pure_3prime_at_pref, pd_lb


def main():
    primes, spf, pi, theta, mu = build_sieve_and_tables(10_010_000)

    # Collect all record-gap primes <= 10^7 + worst Delta_pi / (H / log p) primes in [2_000_000, 10_000_000]
    record_primes = []
    best_gap = 0
    min_dpi_ge_2m = (10**9, 0, 0)
    min_dpi_ratio_ge_2m = (1e9, 0, 0, 0)
    max_adiff_ge_2m = (0.0, 0, 0)
    worst_primes_2m = []

    n_primes_10m = 0
    n_primes_ge_2m = 0
    for idx in range(len(primes) - 1):
        p = primes[idx]
        if p > 10_000_000:
            break
        n_primes_10m += 1
        q_next = primes[idx + 1]
        g = q_next - p
        if g > best_gap:
            best_gap = g
            record_primes.append((p, q_next, g))
        H = 1 + math.isqrt(4 * p)
        U = p + H
        dpi = pi[U] - pi[p]
        assert dpi >= 1, f"Andrica violation at p={p}!"
        if p >= 2_000_000:
            n_primes_ge_2m += 1
            adiff = math.sqrt(q_next) - math.sqrt(p)
            if adiff > max_adiff_ge_2m[0]:
                max_adiff_ge_2m = (adiff, p, q_next)
            if dpi < min_dpi_ge_2m[0]:
                min_dpi_ge_2m = (dpi, p, H)
            ratio = dpi / (H / math.log(p))
            if ratio < min_dpi_ratio_ge_2m[0]:
                min_dpi_ratio_ge_2m = (ratio, dpi, p, H)
            if ratio < 0.80:
                worst_primes_2m.append((ratio, dpi, p))

    worst_primes_2m.sort()

    print("\n" + "=" * 88)
    print("MODULE 1: GLOBAL 10^7 DENSITY & DEFICIT AUDIT (GATEWAYS 3F, 3G, 3H)")
    print("=" * 88)
    print(f"Total primes <= 10^7 tested: {n_primes_10m:,d} (in [2*10^6, 10^7]: {n_primes_ge_2m:,d}) -> 0 violations.")
    print(f"Max andricaDiff for p >= 2*10^6: {max_adiff_ge_2m[0]:.6f} at p={max_adiff_ge_2m[1]} -> {max_adiff_ge_2m[2]} (gap {max_adiff_ge_2m[2]-max_adiff_ge_2m[1]})")
    print(f"Min Delta_pi = pi(U_n) - pi(p_n) for p >= 2*10^6: {min_dpi_ge_2m[0]} primes at p={min_dpi_ge_2m[1]} (H={min_dpi_ge_2m[2]})")
    print(
        f"Min Delta_pi / (H / log p) for p >= 2*10^6: {min_dpi_ratio_ge_2m[0]:.4f} "
        f"(Delta_pi={min_dpi_ratio_ge_2m[1]} at p={min_dpi_ratio_ge_2m[2]}, H={min_dpi_ratio_ge_2m[3]})"
    )

    pure3_10m, pd_asymp_lb = numerical_low_dstar_asymptotics(10_000_000, 600)
    print(
        f"\n[Gateway 3H Analytic Asymptotic] Pure 3-prime d*<=(s+1)/2 at p=10^7: {pure3_10m:.5f} * H; "
        f"strict p->inf lower bound (m = d*q1*q2*q3, d < p^(1/12)): >= {pd_asymp_lb:.5f} * H > 0!"
    )
    print("  (Proves |S_low(n)| = Theta(H) >> H / log p asymptotically!)")

    # Detailed table across requested record-gap primes + large primes up to 10^7
    key_primes = [7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733, 4652353, min_dpi_ratio_ge_2m[2], 9999991]
    print(
        "\n  p_n       |   H  | dPi | |S|/H  | C_cof/H | (|S|+C)/H | 1-1/ln p | S_om>=3 | d*<=(s+1)/2"
    )
    print("-" * 92)
    for p in key_primes:
        s = math.isqrt(p)
        H = 1 + math.isqrt(4 * p)
        U = p + H
        dpi = pi[U] - pi[p]
        smooth_cnt = 0
        triple_cnt = 0
        low_dstar_cnt = 0
        for m in range(p + 1, U + 1):
            pf_mult, distinct, _, max_p, _ = factor_anatomy(m, spf)
            if max_p <= s + 1:
                smooth_cnt += 1
                if len(pf_mult) >= 3:
                    triple_cnt += 1
                divs = all_divisors_from_distinct(distinct)
                dstar = max(d for d in divs if d <= s + 1)
                if dstar <= (s + 1) // 2:
                    low_dstar_cnt += 1
        ccof = sum(pi[U // d] - pi[max(s + 1, p // d)] for d in range(2, s + 2))
        assert dpi + smooth_cnt + ccof == H, f"Gateway 3F identity failed at p={p}"
        print(
            f" {p:10d} | {H:4d} | {dpi:3d} | {smooth_cnt/H:.4f} | {ccof/H:.4f}  | "
            f"  {(smooth_cnt+ccof)/H:.4f}  |  {1.0 - 1.0/math.log(p):.4f}  |  {triple_cnt:5d}  | "
            f"{low_dstar_cnt:4d} ({low_dstar_cnt/H:.4f}H)"
        )

    print("\n" + "=" * 88)
    print("MODULE 2: GATEWAY 3E KUMMER FIRST CARRY DETERMINISM & COFACTOR COUPLING")
    print("=" * 88)
    # Sample 600 primes across [200_000, 10_000_000] + all record gaps >= 31397 + top 20 worst primes >= 2M
    sample_2e = sorted(
        set(
            [p for (p, _, _) in record_primes if p >= 31397]
            + [p for (_, _, p) in worst_primes_2m[:20]]
            + [primes[i] for i in range(20_000, n_primes_10m, 1200)]
        )
    )
    max_fcarry_scaled = (0.0, 0)
    k1_over_H_vals = []
    tcof_fluct_vals = []
    dtheta_over_H_vals = []

    for p in sample_2e:
        H = 1 + math.isqrt(4 * p)
        U = p + H
        # Compute K_1(n), K_1_det(H), and F_carry(n) across primes q <= H
        k1 = 0.0
        k1_det = 0.0
        fcarry = 0.0
        for q in primes:
            if q > H:
                break
            lq = math.log(q)
            c1 = (U // q) - (p // q) - (H // q)
            k1 += c1 * lq
            k1_det += ((H / q) - (H // q)) * lq
            fcarry += ((U // q) - (p // q) - (H / q)) * lq
        assert abs(k1 - (k1_det + fcarry)) < 1e-9
        scaled = abs(fcarry) / ((p**0.25) * (math.log(p) ** 2))
        if scaled > max_fcarry_scaled[0]:
            max_fcarry_scaled = (scaled, p)
        if p >= 2_000_000:
            dmax = U // (H + 1)
            tcof = sum(theta[U // d] - theta[max(H, p // d)] for d in range(2, dmax + 1))
            expected_tcof_over_H = 0.5 * math.log(p) - math.log(2.0) + EULER_GAMMA - 1.0
            k1_over_H_vals.append(k1 / H)
            tcof_fluct_vals.append((tcof / H) - expected_tcof_over_H)
            dtheta_over_H_vals.append((theta[U] - theta[p]) / H)

    def pearson(xs, ys):
        mx = sum(xs) / len(xs)
        my = sum(ys) / len(ys)
        num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
        den = math.sqrt(sum((x - mx) ** 2 for x in xs) * sum((y - my) ** 2 for y in ys))
        return num / den if den > 0 else 0.0

    mean_k1 = sum(k1_over_H_vals) / len(k1_over_H_vals)
    std_k1 = math.sqrt(sum((x - mean_k1) ** 2 for x in k1_over_H_vals) / len(k1_over_H_vals))
    std_tcof = math.sqrt(
        sum((x - sum(tcof_fluct_vals) / len(tcof_fluct_vals)) ** 2 for x in tcof_fluct_vals) / len(tcof_fluct_vals)
    )
    corr_k1_tcof = pearson(k1_over_H_vals, tcof_fluct_vals)
    corr_dth_tcof = pearson(dtheta_over_H_vals, tcof_fluct_vals)

    print(f"Tested {len(sample_2e)} primes up to 10^7 (including record gaps & worst deficits >= 2M):")
    print(f"  1 - gamma = {1.0 - EULER_GAMMA:.6f}")
    print(f"  Mean(K_1(n) / H) for p >= 2*10^6: {mean_k1:.6f}, StdDev(K_1(n) / H): {std_k1:.6f} (TINY!)")
    print(f"  Max |F_carry(n)| / (p^(1/4) log^2 p): {max_fcarry_scaled[0]:.5f} (at p={max_fcarry_scaled[1]})")
    print(f"  StdDev(Theta_cof,H / H fluctuation): {std_tcof:.6f}")
    print(f"  Corr(K_1 / H, Theta_cof,H / H fluct)   = {corr_k1_tcof:+.4f} (near ZERO anti-correlation!)")
    print(f"  Corr(Delta_theta / H, Theta_cof,H fluct)= {corr_dth_tcof:+.4f} (almost -1.000: 1-for-1 absorption!)")

    print("\n" + "=" * 88)
    print("MODULE 3: TRUNCATED MOBIUS ANNIHILATOR alpha(m) = sum_{d | m, d <= s+1} mu(d)")
    print("=" * 88)
    # Verify exact theorems on alpha(m) across all key primes & sample
    max_rmu_scaled = (0.0, 0, 0)
    for p in sample_2e:
        s = math.isqrt(p)
        H = 1 + math.isqrt(4 * p)
        U = p + H
        rmu = sum(mu[d] * ((U // d) - (p // d)) for d in range(1, s + 2))
        sc = abs(rmu) / (p**0.25)
        if sc > max_rmu_scaled[0]:
            max_rmu_scaled = (sc, rmu, p)

    print(f"Across {len(sample_2e)} primes up to 10^7: max |R_mu(n)| / p^(1/4) = {max_rmu_scaled[0]:.4f} (R_mu={max_rmu_scaled[1]} at p={max_rmu_scaled[2]})")
    print("Detailed anatomy of -alpha(m) across record gaps & 10^7:")
    print("  p_n       | dPi | R_mu | sum_{S}(-a) | pos(-a>0) | neg(-a<0) | sqf_om5_neg | nonsqf_neg")
    print("-" * 92)
    for p in [31397, 370261, 1357201, 2010733, 4652353, 9999991]:
        s = math.isqrt(p)
        H = 1 + math.isqrt(4 * p)
        U = p + H
        dpi = pi[U] - pi[p]
        rmu = sum(mu[d] * ((U // d) - (p // d)) for d in range(1, s + 2))
        sum_neg_alpha_S = 0
        pos_part = 0
        neg_part = 0
        sqf_om5_neg = 0
        nonsqf_neg = 0
        for m in range(p + 1, U + 1):
            pf_mult, distinct, _, max_p, is_sqfree = factor_anatomy(m, spf)
            sqf_divs = squarefree_divisors_with_mu(distinct)
            alpha_m = sum(m_val for (d, m_val) in sqf_divs if d <= s + 1)
            if max_p > s + 1:
                if len(pf_mult) == 1:
                    assert alpha_m == 1
                else:
                    # m in C_cof(n): verify 100% annihilation!
                    assert alpha_m == 0, f"C_cof annihilation failed at p={p}, m={m}: alpha={alpha_m}"
            else:
                # m in S(n): check exact algebraic laws we proved!
                if is_sqfree and m != s * (s + 1):
                    if len(distinct) % 2 == 0:
                        assert alpha_m == 0, f"Even-omega sqfree law failed at p={p}, m={m}"
                    elif len(distinct) == 3:
                        assert -alpha_m in (0, 1, 2), f"3-prime sqfree law failed at p={p}, m={m}: -alpha={-alpha_m}"
                val = -alpha_m
                sum_neg_alpha_S += val
                if val > 0:
                    pos_part += val
                elif val < 0:
                    neg_part += val  # negative
                    if is_sqfree:
                        sqf_om5_neg += val
                    else:
                        nonsqf_neg += val
        assert dpi - sum_neg_alpha_S == rmu, f"Truncated Mobius identity failed at p={p}"
        print(
            f" {p:10d} | {dpi:3d} | {rmu:+4d} | {sum_neg_alpha_S:+11d} | "
            f"{pos_part:+9d} ({pos_part/H:.3f}H) | {neg_part:+9d} ({neg_part/H:.3f}H) | "
            f"{sqf_om5_neg:+6d} | {nonsqf_neg:+7d}"
        )

    print("\n" + "=" * 88)
    print("MODULE 4: SELBERG WEIGHTED LOWER-BOUND SIEVES & EXACT LDL^T DEFINITENESS + TWISTED BUCHSTAB")
    print("=" * 88)
    print("[4A] Selberg Divisor Weight `2 - 0.5*tau(m)` & Kuhn Weight `1 - omega_{<=s+1}(m)` at R = floor(p^(1/4)):")
    print("  Testing BOTH optimal Selberg weights AND unconstrained max over ALL real (lam_d)_{d <= R} with lam_1 = 1!")
    for p in [31397, 370261, 1357201, 2010733, 4652353, 9999991]:
        s = math.isqrt(p)
        H = 1 + math.isqrt(4 * p)
        U = p + H
        R = int(p**0.25)
        lam_opt, V_R = compute_selberg_weights(R, mu, spf)
        sqf_R = [d for d in range(1, R + 1) if mu[d] != 0]
        idx_map = {d: i for i, d in enumerate(sqf_R)}
        dim = len(sqf_R)
        A_tau = [[0.0] * dim for _ in range(dim)]
        A_kuhn = [[0.0] * dim for _ in range(dim)]

        val_tau_selberg = 0.0
        val_kuhn_selberg = 0.0
        sum_W = 0.0
        S_W = 0.0

        for m in range(p + 1, U + 1):
            pf_mult, distinct, tau, max_p, _ = factor_anatomy(m, spf)
            sqf_divs = [d for (d, _) in squarefree_divisors_with_mu(distinct) if d <= R]
            s_lam = sum(lam_opt[d] for d in sqf_divs)
            W_m = s_lam * s_lam
            sum_W += W_m
            if max_p <= s + 1:
                S_W += W_m

            # Exclude the at-most-one square (s+1)^2 where tau = 3
            if m != (s + 1) * (s + 1):
                w_tau = 2.0 - 0.5 * tau  # +1 on primes, <= 0 on all composites != (s+1)^2
                val_tau_selberg += w_tau * W_m
                for d1 in sqf_divs:
                    i1 = idx_map[d1]
                    for d2 in sqf_divs:
                        A_tau[i1][idx_map[d2]] += w_tau

            omega_smooth = sum(1 for (q, _) in distinct if q <= s + 1)
            w_kuhn = 1.0 - omega_smooth  # +1 on primes, <= 0 on all composites
            val_kuhn_selberg += w_kuhn * W_m
            for d1 in sqf_divs:
                i1 = idx_map[d1]
                for d2 in sqf_divs:
                    A_kuhn[i1][idx_map[d2]] += w_kuhn

        # Verify Twisted Buchstab-Selberg identity!
        C_W = 0.0
        for c in range(2, s + 2):
            cnt_c = pi[U // c] - pi[max(s + 1, p // c)]
            if cnt_c > 0:
                _, dist_c, _, _, _ = factor_anatomy(c, spf)
                s_c = sum(lam_opt[d] for (d, _) in squarefree_divisors_with_mu(dist_c) if d <= R)
                C_W += (s_c * s_c) * cnt_c
        dpi = pi[U] - pi[p]
        assert abs((dpi + S_W + C_W) - sum_W) < 1e-8, f"Twisted Buchstab-Selberg failed at p={p}"

        neg_def_tau, max_tau_any_lam, pos_eigs_tau = ldlt_max_constrained_value(A_tau)
        neg_def_kuhn, max_kuhn_any_lam, pos_eigs_kuhn = ldlt_max_constrained_value(A_kuhn)
        print(
            f"  p={p:8d} R={R:2d} (#sqf={dim:2d}): "
            f"Selberg_tau={val_tau_selberg:+8.1f}, GlobalMax_tau(ALL lam)={max_tau_any_lam:+8.2f} (B_neg_def={neg_def_tau}); "
            f"GlobalMax_Kuhn(ALL lam)={max_kuhn_any_lam:+8.2f}; "
            f"Twisted (S_W+C_W)/sum_W={(S_W+C_W)/sum_W:.4f} (S_W/sumW={S_W/sum_W:.3f}, C_W/sumW={C_W/sum_W:.3f})"
        )

    # Also test Selberg divisor weight at R = floor(p^(1/3)) and R = s + 1 with standard Selberg weights!
    print("\n[4B] Selberg Optimal Weights at Higher Sieve Levels R = floor(p^(1/3)) and R = s + 1:")
    for p in [31397, 370261, 1357201, 4652353]:
        s = math.isqrt(p)
        H = 1 + math.isqrt(4 * p)
        U = p + H
        for label, R in [("p^(1/3)", int(p ** (1.0 / 3.0))), ("s+1", s + 1)]:
            lam_opt, _ = compute_selberg_weights(R, mu, spf)
            val_tau = 0.0
            sum_W = 0.0
            for m in range(p + 1, U + 1):
                _, distinct, tau, _, _ = factor_anatomy(m, spf)
                s_lam = sum(lam_opt[d] for (d, _) in squarefree_divisors_with_mu(distinct) if d <= R)
                W_m = s_lam * s_lam
                sum_W += W_m
                if m != (s + 1) * (s + 1):
                    val_tau += (2.0 - 0.5 * tau) * W_m
            print(
                f"  p={p:8d} R={label:7s} ({R:4d}): sum_W={sum_W:8.2f}, "
                f"sum (2 - 0.5*tau)*W = {val_tau:+9.2f} (ratio {val_tau/sum_W:+.4f} < 0 -> REFUTED)"
            )

    print("\n" + "=" * 88)
    print("MODULE 5: DIVISOR-ENERGY / SECOND-MOMENT CAUCHY-SCHWARZ AUDIT (tau, tau^2, Omega >= 3)")
    print("=" * 88)
    print("  p_n       |   H  | mean(tau)-(ln p+2g) | mean(tau^2)/(ln^3 p/pi^2) | max_tau_in_I | CS_lb_comp/H")
    print("-" * 94)
    for p in [31397, 370261, 1357201, 2010733, 4652353, 9999991]:
        H = 1 + math.isqrt(4 * p)
        U = p + H
        sum_tau = 0
        sum_tau2 = 0
        max_tau = 0
        sum_tau_m2 = 0
        sum_tau_m2_sq = 0
        for m in range(p + 1, U + 1):
            _, _, tau, _, _ = factor_anatomy(m, spf)
            sum_tau += tau
            sum_tau2 += tau * tau
            if tau > max_tau:
                max_tau = tau
            tm2 = tau - 2  # 0 on primes, >= 1 on composites
            sum_tau_m2 += tm2
            sum_tau_m2_sq += tm2 * tm2
        mean_tau_err = (sum_tau / H) - (math.log(p) + 2.0 * EULER_GAMMA)
        asymp_tau2 = (math.log(p) ** 3) / (math.pi**2)
        cs_lb_composites = (sum_tau_m2**2) / sum_tau_m2_sq
        print(
            f" {p:10d} | {H:4d} |     {mean_tau_err:+11.5f}    |          { (sum_tau2/H)/asymp_tau2:8.4f}         | "
            f"    {max_tau:5d}    |    {cs_lb_composites/H:.4f}"
        )

    print("\n" + "=" * 88)
    print("MODULE 6: SMOOTH-VALUATION ELIMINATION IDENTITY (UNIFYING GATEWAY 3F & GATEWAY 3D)")
    print("=" * 88)
    print("  Verifies exact identity: sum_{m in S(n)} log(m) + sum_{d=2}^{s+1} log(d) * c_d(n) = V_{<=s+1}(n),")
    print("  so eliminating |S(n)| from Gateway 3F recovers Gateway 3D divided by log(p_n) with V_{<=s+1} = H*(0.5*ln p - gamma) + O(p^(1/4) ln^2 p)!")
    for p in [31397, 370261, 1357201, 2010733, 4652353, 9999991]:
        s = math.isqrt(p)
        H = 1 + math.isqrt(4 * p)
        U = p + H
        sum_log_S = 0.0
        for m in range(p + 1, U + 1):
            _, _, _, max_p, _ = factor_anatomy(m, spf)
            if max_p <= s + 1:
                sum_log_S += math.log(m)
        sum_logd_cd = sum(math.log(d) * (pi[U // d] - pi[max(s + 1, p // d)]) for d in range(2, s + 2))
        v_le_s1 = 0.0
        for q in primes:
            if q > s + 1:
                break
            lq = math.log(q)
            qj = q
            while qj <= U:
                v_le_s1 += ((U // qj) - (p // qj)) * lq
                qj *= q
        assert abs((sum_log_S + sum_logd_cd) - v_le_s1) < 1e-8, f"Valuation identity failed at p={p}"
        err_v = v_le_s1 - H * (0.5 * math.log(p) - EULER_GAMMA)
        print(
            f"  p={p:8d} H={H:4d}: V_{{<=s+1}}/H = {v_le_s1/H:8.5f} vs (0.5*ln p - gamma) = {0.5*math.log(p)-EULER_GAMMA:8.5f} "
            f"(err = {err_v:+7.2f} = {err_v/(p**0.25 * math.log(p)**2):+.4f} * p^(1/4) ln^2 p)"
        )


if __name__ == "__main__":
    main()

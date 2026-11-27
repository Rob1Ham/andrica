#!/usr/bin/env python3
"""
Explorer W31-2 — Complete Computational & Exact Duality Audit (< 10s runtime):
1. Roughness-Split (4 - tau) / T132.1 Sieve + p_n^{2/3} Linear Divisor Compensator A(m)
   + Unrestricted Maynard-Tao Multidimensional Quadratic Form Schur-Complement Audit
   + Exact Fraction Generating-Function / Strong-Duality Certificate (MaxErr == 0/1).
2. Minimal-Counterexample Inductive Factor-Distribution Audit (forall k < n, AndricaAt k)
   vs. mu_fake = 1 + lambda(m) on Gateway 3P^7 (S_tap^{unscaled}) across all 89 genuine
   prime-free gaps g_n >= 110 (< 10^7) + p = 20,831,323 (g = 210, L = 209).

Pure Python stdlib only (math, array, fractions).
"""

import math
import time
from array import array
from fractions import Fraction


def sieve_upto(limit: int):
    """Return minFac array (uint32) and primes list up to limit."""
    min_fac = array('I', [0]) * (limit + 1)
    primes = []
    for i in range(2, limit + 1):
        if min_fac[i] == 0:
            min_fac[i] = i
            primes.append(i)
        mf = min_fac[i]
        for p in primes:
            if p > mf or i * p > limit:
                break
            min_fac[i * p] = p
    return min_fac, primes


def factorize_small(m: int, min_fac):
    facs = []
    while m > 1:
        p = min_fac[m]
        facs.append(p)
        m //= p
    return facs


def factorize_general(m: int, small_primes):
    facs = []
    x = m
    for p in small_primes:
        if p * p > x:
            break
        while x % p == 0:
            facs.append(p)
            x //= p
    if x > 1:
        facs.append(x)
    return facs


def tau_from_facs(facs) -> int:
    if not facs:
        return 1
    res = 1
    cur = facs[0]
    cnt = 1
    for f in facs[1:]:
        if f == cur:
            cnt += 1
        else:
            res *= (cnt + 1)
            cur = f
            cnt = 1
    res *= (cnt + 1)
    return res


def is_prime_general(m: int, min_fac, small_primes) -> bool:
    if m < 2:
        return False
    if m < len(min_fac):
        return min_fac[m] == m
    for p in small_primes:
        if p * p > m:
            return True
        if m % p == 0:
            return False
    return True


def sqfree_divs_upto(facs, limit_d: int):
    distinct_p = []
    last = 0
    for f in facs:
        if f != last:
            if f <= limit_d:
                distinct_p.append(f)
            last = f
    divs = [1]
    for p in distinct_p:
        new_divs = []
        for d in divs:
            nd = d * p
            if nd <= limit_d:
                new_divs.append(nd)
        divs.extend(new_divs)
    return divs


def solve_symmetric_linear_system(A, b):
    n = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = col
        max_v = abs(M[col][col])
        for r in range(col + 1, n):
            v = abs(M[r][col])
            if v > max_v:
                max_v = v
                piv = r
        if max_v < 1e-13:
            continue
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        diag = M[col][col]
        row_c = M[col]
        for r in range(col + 1, n):
            factor = M[r][col] / diag
            if factor == 0.0:
                continue
            row_r = M[r]
            for c in range(col, n + 1):
                row_r[c] -= factor * row_c[c]
    x = [0.0] * n
    for r in range(n - 1, -1, -1):
        diag = M[r][r]
        if abs(diag) < 1e-13:
            x[r] = 0.0
        else:
            s = M[r][n]
            row_r = M[r]
            for c in range(r + 1, n):
                s -= row_r[c] * x[c]
            x[r] = s / diag
    return x


def ldlt_positive_inertia(A):
    n = len(A)
    M = [row[:] for row in A]
    pos_pivots = 0
    neg_pivots = 0
    zero_pivots = 0
    used = [False] * n
    for _ in range(n):
        piv = -1
        max_d = 0.0
        for i in range(n):
            if not used[i] and abs(M[i][i]) > max_d:
                max_d = abs(M[i][i])
                piv = i
        if max_d < 1e-11:
            zero_pivots += 1
            for i in range(n):
                if not used[i]:
                    used[i] = True
                    break
            continue
        used[piv] = True
        d_val = M[piv][piv]
        if d_val > 1e-11:
            pos_pivots += 1
        elif d_val < -1e-11:
            neg_pivots += 1
        else:
            zero_pivots += 1
        row_p = M[piv]
        for i in range(n):
            if not used[i] and row_p[i] != 0.0:
                f = row_p[i] / d_val
                row_i = M[i]
                for j in range(i, n):
                    if not used[j]:
                        val = row_i[j] - f * row_p[j]
                        row_i[j] = val
                        M[j][i] = val
    return pos_pivots, neg_pivots, zero_pivots


# ==============================================================================
# PART 1A: Exact Cube-Root Roughness (4 - tau) Identity Verification (T138 Cand)
# ==============================================================================
def verify_t138_roughness_identity(min_fac, primes, gaps):
    print("=== PART 1A: VERIFYING T138 CUBE-ROOT ROUGHNESS (4 - tau) IDENTITY ===")
    small_primes = [p for p in primes if p <= 6000]
    n_tot = len(primes)

    # First 200 primes (n >= 1), 250 evenly spaced across [2, 10^7], last 150 < 10^7, 89 gaps, record gaps
    indices = set(range(1, 201))
    step = max(1, n_tot // 250)
    for idx in range(201, n_tot, step):
        if primes[idx] <= 10_000_000:
            indices.add(idx)
    for idx in range(max(1, n_tot - 450), n_tot):
        if primes[idx] <= 10_000_000:
            indices.add(idx)
    record_ps = [3, 5, 7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733, 4652353, 9999991, 20831323]
    gap_ps = [p for (p, _) in gaps]

    test_ps = sorted({primes[i] for i in indices} | set(record_ps) | set(gap_ps))
    violations_id = 0
    violations_pt = 0
    for p in test_ps:
        H = 1 + int(math.isqrt(4 * p))
        U = p + H
        s = math.isqrt(p)
        sq = (s + 1) * (s + 1)
        d = max(2, int(round(U ** (1.0 / 3.0))))
        while d * d * d <= U:
            d += 1
        while d > 2 and (d - 1) ** 3 > U:
            d -= 1

        pi_cnt = 0
        lhs_rough = 0
        rhs_all = 0
        rhs_smooth_comp = 0
        for m in range(p + 1, U + 1):
            facs = factorize_small(m, min_fac) if m < len(min_fac) else factorize_general(m, small_primes)
            om = len(facs)
            mf = facs[0]
            tm = tau_from_facs(facs)
            rhs_all += (4 - tm)
            if om == 1:
                pi_cnt += 1
            if mf >= d:
                lhs_rough += (4 - tm)
                if om > 1 and m != sq and (4 - tm) != 0:
                    violations_pt += 1
            else:
                rhs_smooth_comp += (tm - 4)

        sq_term = 1 if (is_prime_general(s + 1, min_fac, small_primes) and d <= s + 1 and p < sq <= U) else 0
        target = 2 * pi_cnt + sq_term
        if lhs_rough != target or (rhs_all + rhs_smooth_comp) != target:
            violations_id += 1

    print(f"Tested {len(test_ps)} primes across [3, 20,831,323] (all 89 gaps>=110 + all record gaps):")
    print(f"  Pointwise rough composite (4 - tau == 0) violations: {violations_pt} / {len(test_ps)}")
    print(f"  Exact cube-root roughness identity violations:       {violations_id} / {len(test_ps)}")


# ==============================================================================
# PART 1B: Unrestricted Maynard-Tao Multidimensional Quadratic Form Audit at R=U^{1/3}
# ==============================================================================
def audit_unrestricted_maynard_tao_at_cube_root(min_fac, primes):
    print("\n=== PART 1B: UNRESTRICTED MAYNARD-TAO / ORACLE QUADRATIC FORM M_{d1,d2} AT R = floor(U^{1/3}) ===")
    small_primes = [p for p in primes if p <= 6000]
    test_ps = [31397, 370261, 492113, 1357201, 2010733, 4652353, 9999991, 20831323]
    EULER_GAMMA = 0.5772156649015329

    print(f"{'p_n':>10} {'R':>4} {'#sqf<=R':>7} {'M_11':>8} {'Max_1D_GPY':>11} "
          f"{'Max_All_MT_On_I_n':>18} {'Max_Asymp_Model':>16} {'Asymp_Inertia':>14}")

    for p in test_ps:
        H = 1 + int(math.isqrt(4 * p))
        U = p + H
        R = int(U ** (1.0 / 3.0))
        while (R + 1) ** 3 <= U:
            R += 1

        sqf_list = []
        mu_map = {}
        for d in range(1, R + 1):
            x = d
            mu = 1
            ok = True
            while x > 1:
                pf = min_fac[x]
                x //= pf
                if x % pf == 0:
                    ok = False
                    break
                mu = -mu
            if ok:
                mu_map[d] = mu
                sqf_list.append(d)

        dim = len(sqf_list)
        idx_of = {d: i for i, d in enumerate(sqf_list)}
        M_emp = [[0.0] * dim for _ in range(dim)]

        for m in range(p + 1, U + 1):
            facs = factorize_small(m, min_fac) if m < len(min_fac) else factorize_general(m, small_primes)
            w_val = float(4 - tau_from_facs(facs))
            if w_val == 0.0:
                continue
            ds = sqfree_divs_upto(facs, R)
            idxs = [idx_of[d] for d in ds]
            for i in idxs:
                row = M_emp[i]
                for j in idxs:
                    row[j] += w_val

        logR = math.log(R)
        lam_1d = [mu_map[d] * (0.4 * (1.0 - (math.log(d) / logR if d > 1 else 0.0))
                               + 0.6 * (1.0 - (math.log(d) / logR if d > 1 else 0.0)) ** 2)
                  for d in sqf_list]
        val_1d = sum(lam_1d[i] * sum(M_emp[i][j] * lam_1d[j] for j in range(dim)) for i in range(dim))

        M_asymp = [[0.0] * dim for _ in range(dim)]
        for i in range(dim):
            d1 = sqf_list[i]
            for j in range(i, dim):
                d2 = sqf_list[j]
                g = math.gcd(d1, d2)
                q = (d1 // g) * d2
                x = q
                fq1 = 1.0
                log_ratio = 0.0
                while x > 1:
                    pf = min_fac[x]
                    x //= pf
                    fq1 *= (2.0 - 1.0 / pf)
                    log_ratio += math.log(pf) / (2.0 * pf - 1.0)
                tau_avg = fq1 * (math.log(U / q) + 2.0 * EULER_GAMMA + log_ratio)
                entry = (H / q) * (4.0 - tau_avg)
                M_asymp[i][j] = entry
                M_asymp[j][i] = entry

        sub_asymp = [row[1:] for row in M_asymp[1:]]
        m_vec = [M_asymp[0][j] for j in range(1, dim)]
        x_star_asymp = solve_symmetric_linear_system(sub_asymp, [-v for v in m_vec])
        max_asymp = M_asymp[0][0] + sum(m_vec[k] * x_star_asymp[k] for k in range(dim - 1))
        pos_piv_asymp, neg_piv_asymp, _ = ldlt_positive_inertia(M_asymp)

        pos_piv_emp, _, _ = ldlt_positive_inertia(M_emp)
        if pos_piv_emp == 0:
            sub_emp = [row[1:] for row in M_emp[1:]]
            m_emp_vec = [M_emp[0][j] for j in range(1, dim)]
            x_star_emp = solve_symmetric_linear_system(sub_emp, [-v for v in m_emp_vec])
            max_emp_str = f"{M_emp[0][0] + sum(m_emp_vec[k] * x_star_emp[k] for k in range(dim - 1)):18.2f}"
        else:
            max_emp_str = f"indef({pos_piv_emp}+/{dim})"

        print(f"{p:10d} {R:4d} {dim:7d} {M_emp[0][0]:8.0f} {val_1d:11.2f} "
              f"{max_emp_str:>18} {max_asymp:16.2f} {pos_piv_asymp:6d}+/{neg_piv_asymp:<4d}−")


# ==============================================================================
# PART 1C: Exact Fraction Strong-Duality Certificate (A(m) + sum c_r tau_r W_R)
# ==============================================================================
def audit_exact_fraction_duality_certificate():
    print("\n=== PART 1C: EXACT FRACTION DUALITY CERTIFICATE FOR A(m) [d<=X^{2/3}] + (4-tau) W_R [R<=X^{1/3}] ===")
    # Under the exact Poisson-Dirichlet / Mertens log-bucket model on {1/N .. N/N} (sum = N),
    # a multiset M of distinct prime factors landing in buckets {j_1, ..., j_k} (with bucket
    # multiplicities m_j, sum j m_j = N) has Omega(M) = |M|, squarefree divisor count tau(M) = 2^{|M|},
    # and cycle-index weight w(M) = prod_j (1/j)^{m_j} / m_j!.
    # Dual multiplier y(M) := (1 + (-1)^{|M|}) w(M) vanishes on primes (|M|=1) and is >= 0 on composites!
    for N in (12, 15, 18):
        parts = []

        def gen(rem, min_v, cur):
            if rem == 0:
                parts.append(tuple(cur))
                return
            for v in range(min_v, rem + 1):
                cur.append(v)
                gen(rem - v, v, cur)
                cur.pop()

        gen(N, 1, [])

        def multiset_weight(pt):
            res = Fraction(1, 1)
            i = 0
            L = len(pt)
            while i < L:
                v = pt[i]
                j = i + 1
                while j < L and pt[j] == v:
                    j += 1
                cnt = j - i
                for c in range(1, cnt + 1):
                    res /= (v * c)
                i = j
            return res

        # Precompute bucket count dicts for parts:
        part_info = []
        for M in parts:
            cm = {}
            for v in M:
                cm[v] = cm.get(v, 0) + 1
            wm = multiset_weight(M)
            ym = (1 + (-1 if (len(M) & 1) else 1)) * wm
            tau_sqf = 1 << len(M)  # 2^{Omega(M)} for distinct primes in log-buckets
            part_info.append((M, cm, wm, ym, 4 - tau_sqf))

        D_lim = (2 * N) // 3  # sum <= 2N/3 => N - sum >= N/3 >= 4 >= 2!
        sub_multisets = []

        def gen_sub(max_sum, min_v, cur):
            if sum(cur) <= max_sum:
                sub_multisets.append(tuple(cur))
            else:
                return
            for v in range(min_v, max_sum - sum(cur) + 1):
                cur.append(v)
                gen_sub(max_sum, v, cur)
                cur.pop()

        gen_sub(D_lim, 1, [])

        def count_div_from_cm(cs, cm):
            ways = 1
            for v, sv in cs.items():
                mv = cm.get(v, 0)
                if mv < sv:
                    return 0
                ways *= math.comb(mv, sv)
            return ways

        sub_cs = []
        for S in sub_multisets:
            cs = {}
            for v in S:
                cs[v] = cs.get(v, 0) + 1
            sub_cs.append((S, cs))

        max_lin_err = Fraction(0, 1)
        for S, cs in sub_cs:
            primal_c = Fraction(0, 1)
            dual_c = Fraction(0, 1)
            for (_, cm, wm, ym, _) in part_info:
                cd = count_div_from_cm(cs, cm)
                if cd:
                    primal_c += wm * cd
                    dual_c += ym * cd
            err = abs(dual_c - primal_c)
            if err > max_lin_err:
                max_lin_err = err

        # Quadratic (4 - tau(M)) * 1_{lcm(d1, d2) | M}:
        # For distinct primes d1, d2, [d1, d2] = d1 * d2 / gcd(d1, d2) corresponds to union of subsets
        # (sum(lcm) <= sum(S1) + sum(S2) <= 2*(N//3) <= N - 4, and [x^m](1-x)^2 == 0 for all m >= 3!).
        # Even for FULL product / intersection decomposition count_div(L, M) with sum(L) <= 2*(N//3) <= N - 3:
        R_lcm_lim = 2 * (N // 3)  # N - R_lcm_lim >= N/3 >= 4 >= 3!
        max_quad_lcm_err = Fraction(0, 1)
        lcm_subs = [(S, cs) for (S, cs) in sub_cs if sum(S) <= R_lcm_lim]
        for S_lcm, cs_lcm in lcm_subs:
            primal_q = Fraction(0, 1)
            dual_q = Fraction(0, 1)
            for (_, cm, wm, ym, four_sub_tau) in part_info:
                cd = count_div_from_cm(cs_lcm, cm)
                if cd:
                    primal_q += wm * four_sub_tau * cd
                    dual_q += ym * four_sub_tau * cd
            err_q = abs(dual_q - primal_q)
            if err_q > max_quad_lcm_err:
                max_quad_lcm_err = err_q

        print(f"  Grid N={N:2d} ({len(parts):3d} partitions, {len(sub_cs):3d} linear/LCM patterns <=2N/3): "
              f"MaxLinDualErr = {max_lin_err}/1, MaxQuadLcmDualErr = {max_quad_lcm_err}/1")


# ==============================================================================
# PART 2: Minimal-Counterexample Inductive Audit on All 89 Gaps g_n >= 110 + 20.8M
# ==============================================================================
def audit_part2_gateway_3p7_and_induction(min_fac, primes, gaps):
    print("\n=== PART 2A: EXACT GATEWAY 3P^7 (S_tap^{unscaled}/L + Delta_T1/L) & OMEGA BREAKDOWN ===")
    small_primes = [p for p in primes if p <= 6000]

    def eval_3p7_interval(p, L, use_mu_fake=False):
        U = p + L
        K1 = int(p ** (9.0 / 16.0))
        while (K1 + 1) <= p and float(K1 + 1) <= (float(p) ** (9.0 / 16.0)):
            K1 += 1
        D1 = p // K1
        D2 = 2 * D1

        harm = 0.0
        for d in range(11, D2 + 1):
            if d % 2 and d % 3 and d % 5 and d % 7:
                w = 1.0 if d <= D1 else (2.0 * D1 - d) / D1
                harm += w / d

        om_psi = {1: 0.0, 2: 0.0, 3: 0.0, 4: 0.0}
        # Also track complementary small/balanced prime-power log mass (d < 11 or d > 2*D1, i.e. q <= p/D1):
        # Specifically on gcd(m, 210) == 1, every m > p has d = m / q^a = 1 (if m=q^a) or d >= 11!
        # Since log(m) = sum_{q^a | m} log q = (tapered d in [11, 2D1]) + (complement 1 - w(d) for d >= 11) + (d = 1):
        comp_t1_raw = 0.0
        cop_cnt = 0.0

        for m in range(p + 1, U + 1):
            if not (m % 2 and m % 3 and m % 5 and m % 7):
                continue
            facs = factorize_small(m, min_fac) if m < len(min_fac) else factorize_general(m, small_primes)
            om = len(facs)
            wt_m = (1.0 + (-1.0 if (om & 1) else 1.0)) if use_mu_fake else 1.0
            if wt_m == 0.0:
                continue
            cop_cnt += wt_m
            okey = om if om <= 3 else 4

            i = 0
            while i < om:
                q = facs[i]
                j = i + 1
                while j < om and facs[j] == q:
                    j += 1
                mult = j - i
                qa = 1
                lq = math.log(q)
                for _ in range(mult):
                    qa *= q
                    d = m // qa
                    if 11 <= d <= D2:
                        wd = 1.0 if d <= D1 else (2.0 * D1 - d) / D1
                        om_psi[okey] += wt_m * wd * lq
                        comp_t1_raw += wt_m * (1.0 - wd) * lq
                    elif d > D2:
                        comp_t1_raw += wt_m * lq
                i = j

        # Expected density of comp_t1_raw per unit length L on coprime-to-210 integers:
        # Total log m expectation on coprime-to-210 is (48/210) * log(p) * L;
        # Wait: by T129, (48/210)*log(p) - harm - T1_expect == 1.0000 + o(1)?? No!
        # Remember T129 uses Wheel-210 Mobius inversion (sum_{g|210} mu(g) ...), NOT raw gcd(m,210)==1 log sum!
        # Let's ALSO compute the EXACT T129 left-hand side S_tap^{unscaled}(p, L) WITHOUT gcd(q, 210) restriction
        # (i.e. sum_{11<=d<=2D1, (d,210)=1} w(d) (psi((p+L)/d) - psi(p/d) - L/d) where psi INCLUDES 2,3,5,7!!)!
        # WAIT A SECOND!! Check whether q in {2, 3, 5, 7} can lie in J_d = (p/d, (p+L)/d] for d <= 2*D1!!
        # Since d <= 2*D1 ~ 2*p^{7/16}, p/d >= (1/2)*p^{9/16} >> 7 for all p >= 1,000!!
        # So EVERY prime power q^a in J_d (except possibly 2^k, 3^k, 5^k, 7^k!) is coprime to 210!
        raw_psi = sum(om_psi.values())
        s_tap = raw_psi - L * harm
        t1_expect = (48.0 / 210.0) * math.log(p) - harm - 1.0
        delta_t1 = (comp_t1_raw / L) - t1_expect
        return (
            s_tap / L,
            delta_t1,
            raw_psi / L,
            harm,
            {k: om_psi[k] / L for k in (1, 2, 3, 4)},
            cop_cnt / L,
        )

    sum_L = 0
    agg_gap_stap = 0.0
    agg_gap_dt1 = 0.0
    agg_gap_raw = 0.0
    agg_gap_harm = 0.0
    agg_gap_om = {1: 0.0, 2: 0.0, 3: 0.0, 4: 0.0}

    sum_H = 0
    agg_full_stap = 0.0
    agg_full_dt1 = 0.0
    agg_full_raw = 0.0
    agg_full_harm = 0.0
    agg_full_om = {1: 0.0, 2: 0.0, 3: 0.0, 4: 0.0}

    agg_fake_stap = 0.0
    agg_fake_dt1 = 0.0
    agg_fake_raw = 0.0
    agg_fake_om = {1: 0.0, 2: 0.0, 3: 0.0, 4: 0.0}

    for (p, g) in gaps:
        L = g - 1
        st, dt1, rw, hm, omp, _ = eval_3p7_interval(p, L, use_mu_fake=False)
        sum_L += L
        agg_gap_stap += st * L
        agg_gap_dt1 += dt1 * L
        agg_gap_raw += rw * L
        agg_gap_harm += hm * L
        for k in (1, 2, 3, 4):
            agg_gap_om[k] += omp[k] * L

        H = 1 + int(math.isqrt(4 * p))
        st_f, dt1_f, rw_f, hm_f, omp_f, _ = eval_3p7_interval(p, H, use_mu_fake=False)
        st_k, dt1_k, rw_k, _, omp_k, _ = eval_3p7_interval(p, H, use_mu_fake=True)
        sum_H += H
        agg_full_stap += st_f * H
        agg_full_dt1 += dt1_f * H
        agg_full_raw += rw_f * H
        agg_full_harm += hm_f * H
        agg_fake_stap += st_k * H
        agg_fake_dt1 += dt1_k * H
        agg_fake_raw += rw_k * H
        for k in (1, 2, 3, 4):
            agg_full_om[k] += omp_f[k] * H
            agg_fake_om[k] += omp_k[k] * H

    print(f"Aggregate across the 89 base primes (g_n >= 110, p_n < 10^7):")
    print(f"{'Regime':<28} {'S_tap/L':>8} {'dT1_bal/L':>10} {'Sum':>8} {'RawPsi/L':>9} "
          f"{'Om=2/L':>8} {'Om=3/L':>8} {'Om>=4/L':>8}")
    print(f"{'Full I_n (True w=1)':<28} {agg_full_stap/sum_H:8.4f} {agg_full_dt1/sum_H:10.4f} "
          f"{(agg_full_stap+agg_full_dt1)/sum_H:8.4f} {agg_full_raw/sum_H:9.4f} "
          f"{agg_full_om[2]/sum_H:8.4f} {agg_full_om[3]/sum_H:8.4f} {agg_full_om[4]/sum_H:8.4f}")
    print(f"{'Full I_n (mu_fake = 1+lam)':<28} {agg_fake_stap/sum_H:8.4f} {agg_fake_dt1/sum_H:10.4f} "
          f"{(agg_fake_stap+agg_fake_dt1)/sum_H:8.4f} {agg_fake_raw/sum_H:9.4f} "
          f"{agg_fake_om[2]/sum_H:8.4f} {agg_fake_om[3]/sum_H:8.4f} {agg_fake_om[4]/sum_H:8.4f}")
    print(f"{'89 Prime-Free Gaps (w=1)':<28} {agg_gap_stap/sum_L:8.4f} {agg_gap_dt1/sum_L:10.4f} "
          f"{(agg_gap_stap+agg_gap_dt1)/sum_L:8.4f} {agg_gap_raw/sum_L:9.4f} "
          f"{agg_gap_om[2]/sum_L:8.4f} {agg_gap_om[3]/sum_L:8.4f} {agg_gap_om[4]/sum_L:8.4f}")

    print(f"\nHighlight Prime-Free Gaps (incl. 20,831,323, L=209):")
    print(f"{'p_n':>10} {'L':>4} {'D_1':>5} {'S_tap/L(Gap)':>13} {'dT1/L(Gap)':>11} {'Om=2/L':>8} {'Om=3/L':>8} "
          f"{'S_tap/H(Full)':>14} {'S_tap/H(fake)':>14}")
    for (p, g) in [(1357201, 132), (2010733, 148), (4652353, 154), (7230331, 148), (8421251, 152), (20831323, 210)]:
        L = g - 1
        H = 1 + int(math.isqrt(4 * p))
        K1 = int(p ** (9.0 / 16.0))
        D1 = p // K1
        st_g, dt1_g, _, _, omp_g, _ = eval_3p7_interval(p, L, use_mu_fake=False)
        st_f, _, _, _, _, _ = eval_3p7_interval(p, H, use_mu_fake=False)
        st_k, _, _, _, _, _ = eval_3p7_interval(p, H, use_mu_fake=True)
        print(f"{p:10d} {L:4d} {D1:5d} {st_g:13.4f} {dt1_g:11.4f} {omp_g[2]:8.4f} {omp_g[3]:8.4f} "
              f"{st_f:14.4f} {st_k:14.4f}")

    print("\n=== PART 2B: INDUCTIVE WINDOW WIDTH RATIO |J_d| / AndricaSpan(p_n/d) ON FULL I_n (p = 20,831,323) ===")
    p = 20831323
    H = 1 + int(math.isqrt(4 * p))
    U = p + H
    K1 = int(p ** (9.0 / 16.0))
    D1 = p // K1
    for d in [2, 11, 13, 121, D1 // 2, D1, 2 * D1]:
        lo = p // d
        hi = U // d
        width = hi - lo
        ind_span = 1 + int(math.isqrt(4 * lo))
        p_in_jd = sum(1 for k in range(lo + 1, hi + 1) if is_prime_general(k, min_fac, small_primes))
        print(f"  d={d:5d}: J_d=({lo:8d}, {hi:8d}], width={width:4d}, InductiveSpan(p/d)={ind_span:5d}, "
              f"ratio={width/ind_span:.4f} (~1/sqrt(d)={1/math.sqrt(d):.4f}), TruePrimesInJd={p_in_jd}")


def main():
    t0 = time.time()
    min_fac, primes = sieve_upto(10_010_000)
    gaps = []
    for idx in range(len(primes) - 1):
        p = primes[idx]
        if p > 10_000_000:
            break
        g = primes[idx + 1] - p
        if g >= 110:
            gaps.append((p, g))
    print(f"Sieved up to 10,010,000 in {time.time() - t0:.2f}s ({len(gaps)} gaps >= 110).")
    verify_t138_roughness_identity(min_fac, primes, gaps)
    audit_unrestricted_maynard_tao_at_cube_root(min_fac, primes)
    audit_exact_fraction_duality_certificate()
    audit_part2_gateway_3p7_and_induction(min_fac, primes, gaps)
    print(f"\nTotal runtime: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()

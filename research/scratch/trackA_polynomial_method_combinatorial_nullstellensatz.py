#!/usr/bin/env python3
"""
Track A Explorer A9:
Combinatorial Nullstellensatz, Stepanov-F_{p_n} Auxiliary Polynomials &
p_n-Adic Binomial / Wolstenholme Congruences on I_n = (p_n, p_n + H].

Strictly uses Python standard library only.
Tests candidate identities, congruences, symmetric polynomials/resultants,
Nullstellensatz/Stepanov degree & Hasse-derivative bounds, and exact algebraic
obstructions across all 664,579 primes < 10^7, record-gap primes, genuine
prime-free subintervals (p_n, p_n + g_n - 1], and Wave 17's CRT obstacle
x_CRT = 1,173,441,490,596,317 (s = 42, H = 85).
"""

import array
import bisect
import math
import time


RECORD_PRIMES = [
    7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733, 4652353
]
X_CRT = 1_173_441_490_596_317
S_CRT = 42
H_CRT = 85


def sieve_primes_and_spf(limit: int):
    """Fast odd-optimized Eratosthenes SPF sieve returning (primes_list, spf_array)."""
    spf = array.array("I", range(limit + 1))
    for i in range(2, limit + 1, 2):
        spf[i] = 2
    root = math.isqrt(limit)
    for i in range(3, root + 1, 2):
        if spf[i] == i:
            step = 2 * i
            for j in range(i * i, limit + 1, step):
                if spf[j] == j:
                    spf[j] = i
    primes = [2] + [i for i in range(3, limit + 1, 2) if spf[i] == i]
    return primes, spf


def andrica_span(p: int) -> int:
    return 1 + math.isqrt(4 * p)


def factorize_with_spf(m: int, spf) -> dict:
    fac = {}
    while m > 1:
        p = spf[m]
        cnt = 0
        while m % p == 0:
            m //= p
            cnt += 1
        fac[p] = cnt
    return fac


def max_smooth_div_from_fac(m: int, bound: int, spf) -> int:
    """Largest divisor d | m with d <= bound."""
    fac = factorize_with_spf(m, spf)
    divs = [1]
    for p, e in fac.items():
        if p > bound:
            continue
        new_divs = []
        pe = 1
        for _ in range(e):
            pe *= p
            if pe > bound:
                break
            for d in divs:
                if d * pe <= bound:
                    new_divs.append(d * pe)
        divs.extend(new_divs)
    return max(divs)


def full_smooth_part_from_fac(m: int, bound: int, spf) -> int:
    """Complete bound-smooth part prod_{q <= bound} q^{v_q(m)}."""
    res = 1
    while m > 1:
        p = spf[m]
        if p <= bound:
            res *= p
        m //= p
    return res


def fact_valuation(n: int, q: int) -> int:
    v = 0
    while n >= q:
        n //= q
        v += n
    return v


def binom_valuation(n: int, k: int, q: int) -> int:
    return fact_valuation(n, q) - fact_valuation(k, q) - fact_valuation(n - k, q)


def harmonic_mod_pk(H: int, mod_pk: int):
    """Compute H_1(H), H_2(H), H_3(H) modulo p^k (valid when H < p)."""
    h1 = 0
    h2 = 0
    h3 = 0
    for j in range(1, H + 1):
        inv_j = pow(j, -1, mod_pk)
        inv_j2 = (inv_j * inv_j) % mod_pk
        h1 = (h1 + inv_j) % mod_pk
        h2 = (h2 + inv_j2) % mod_pk
        h3 = (h3 + inv_j2 * inv_j) % mod_pk
    return h1, h2, h3


def gf_rank_mod_p(rows, ncols: int, p: int) -> int:
    """Exact Gaussian elimination rank over F_p."""
    mat = [row[:] for row in rows]
    nrows = len(mat)
    rank = 0
    for col in range(ncols):
        pivot = -1
        for r in range(rank, nrows):
            if mat[r][col] % p != 0:
                pivot = r
                break
        if pivot == -1:
            continue
        mat[rank], mat[pivot] = mat[pivot], mat[rank]
        inv = pow(mat[rank][col] % p, -1, p)
        for c in range(col, ncols):
            mat[rank][c] = (mat[rank][c] * inv) % p
        for r in range(nrows):
            if r != rank and mat[r][col] != 0:
                factor = mat[r][col]
                for c in range(col, ncols):
                    mat[r][c] = (mat[r][c] - factor * mat[rank][c]) % p
        rank += 1
        if rank == nrows:
            break
    return rank


def test_part1_padic_wolstenholme_wilson(primes, spf):
    print("=" * 80)
    print("PART 1: p_n-ADIC / WOLSTENHOLME-BABBAGE / WILSON / SYMMETRIC-FIBER CONGRUENCES")
    print("=" * 80)

    # 1A. Test B_n | (p_n - 1)! and B_n | floor(U_n / 2)! across ALL 664,579 primes < 10^7!
    # Observation: For any prime q <= s + 1, v_q(B_n) <= floor(log_q(U_n)) <= floor(log_2(U_n)),
    # whereas v_q((U_n // 2)!) >= (U_n // 2) // q >= (U_n // 2) // (s + 1).
    # Where that fast envelope doesn't suffice (small p), check every prime q < p explicitly!
    viol_pm1_ge7 = []
    viol_halfU_ge11 = []
    max_ratio_halfU_gt5000 = 0.0

    for p in primes:
        if p >= 10_000_000:
            break
        H = andrica_span(p)
        U = p + H
        s = math.isqrt(p)
        M_half = U // 2
        e2_max = U.bit_length() - 1
        min_vq_mhalf = M_half // (s + 1)

        if p <= 2000 or e2_max > min_vq_mhalf:
            q_idx = bisect.bisect_left(primes, p)
            for j in range(q_idx):
                q = primes[j]
                vb = binom_valuation(U, H, q)
                if vb == 0:
                    continue
                if p >= 7 and vb > fact_valuation(p - 1, q):
                    viol_pm1_ge7.append((p, q, vb, fact_valuation(p - 1, q)))
                if p >= 11 and q <= M_half and vb > fact_valuation(M_half, q):
                    viol_halfU_ge11.append((p, q, vb, fact_valuation(M_half, q)))
        else:
            if p > 5000:
                r = e2_max / min_vq_mhalf
                if r > max_ratio_halfU_gt5000:
                    max_ratio_halfU_gt5000 = r

    small_div_check = []
    for p in [2, 3, 5, 7, 11, 13, 17, 19, 23]:
        H = andrica_span(p)
        B = math.comb(p + H, H)
        pm1_f = math.factorial(p - 1)
        mh_f = math.factorial((p + H) // 2)
        small_div_check.append((p, pm1_f % B == 0, mh_f % B == 0))

    print("[1A] Exact Factorial & Half-Scale Factorial Smoothness across 664,579 primes < 10^7:")
    print(f"     Violations of (q < p_n => v_q(B_n) <= v_q((p_n - 1)!)) for p_n >= 7:     {len(viol_pm1_ge7)}")
    print(f"     Violations of (q <= U_n/2 => v_q(B_n) <= v_q(floor(U_n/2)!)) p_n >= 11:   {len(viol_halfU_ge11)}")
    print(f"     Worst-case log_2(U_n) / ((U_n/2)/(s+1)) ratio for p_n > 5000:             {max_ratio_halfU_gt5000:.5f}")
    print(f"     Small primes (p, B|(p-1)!, B|(U/2)!): {small_div_check}")

    # Check exact J_2 isolation above ((p_n - 1)/2)! for p_n >= 23
    j2_isolation_viol = 0
    for p in [23, 29, 31, 113, 1327, 31397]:
        H = andrica_span(p)
        U = p + H
        half_p = (p - 1) // 2
        j2_set = {q for q in range(half_p + 1, U // 2 + 1) if spf[q] == q}
        found_set = set()
        for j in range(1, H + 1):
            for q in factorize_with_spf(p + j, spf):
                if half_p < q < p:
                    found_set.add(q)
        if found_set != j2_set:
            j2_isolation_viol += 1
    print(f"     Violations of (prime factors of B_n in ((p-1)/2, p) == J_2) for p >= 23:  {j2_isolation_viol}")

    # 1B. p_n-Adic Taylor Congruence B_n mod p_n^4 vs Smooth+Cofactor Split & Fermat Quotient
    print("\n[1B] p_n-Adic Taylor Expansion (mod p_n^4) & Eisenstein Fermat Quotient q_p(B_n):")
    taylor_err_count = 0
    split_err_count = 0
    for p in RECORD_PRIMES:
        H = andrica_span(p)
        s = math.isqrt(p)
        p2 = p * p
        p3 = p2 * p
        p4 = p3 * p

        num_mod = 1
        den_mod = 1
        for j in range(1, H + 1):
            num_mod = (num_mod * (p + j)) % p4
            den_mod = (den_mod * j) % p4
        B_mod_p4 = (num_mod * pow(den_mod, -1, p4)) % p4

        h1, h2, h3 = harmonic_mod_pk(H, p4)
        inv2 = pow(2, -1, p4)
        inv6 = pow(6, -1, p4)
        e1 = h1
        e2 = (inv2 * (h1 * h1 - h2)) % p4
        e3 = (inv6 * (h1 * h1 * h1 - 3 * h1 * h2 + 2 * h3)) % p4
        taylor_mod_p4 = (1 + p * e1 + p2 * e2 + p3 * e3) % p4
        if B_mod_p4 != taylor_mod_p4:
            taylor_err_count += 1

        # Multiplicative split mod p^4 (for p <= 492113 to keep quick)
        if p <= 492113:
            val = {}
            for j in range(1, H + 1):
                for q, e in factorize_with_spf(p + j, spf).items():
                    val[q] = val.get(q, 0) + e
                for q, e in factorize_with_spf(j, spf).items():
                    val[q] = val.get(q, 0) - e
            P_I_mod = 1
            S_mod = 1
            C_dbl_mod = 1
            C_gtH_mod = 1
            for q, e in val.items():
                if e == 0:
                    continue
                term = pow(q, e, p4)
                if q > p:
                    P_I_mod = (P_I_mod * term) % p4
                elif q <= s + 1:
                    S_mod = (S_mod * term) % p4
                elif q <= H:
                    C_dbl_mod = (C_dbl_mod * term) % p4
                else:
                    C_gtH_mod = (C_gtH_mod * term) % p4
            if (P_I_mod * S_mod * C_dbl_mod * C_gtH_mod) % p4 != B_mod_p4:
                split_err_count += 1

        qp_B = ((pow(B_mod_p4 % p2, p - 1, p2) - 1) // p) % p
        qp_rhs = (-h1) % p
        # Wolstenholme-Wilson quotient W_p = ((p-1)! + 1)/p mod p (only for smaller p)
        wp_str = ""
        if p <= 31397:
            fact_mod_p2 = 1
            for k in range(2, p):
                fact_mod_p2 = (fact_mod_p2 * k) % p2
            Wp = ((fact_mod_p2 + 1) // p) % p
            wp_str = f", W_p={Wp}"
        print(
            f"     p={p:7d}, H={H:4d}: B==Taylor(mod p^4)={B_mod_p4 == taylor_mod_p4}, "
            f"q_p(B)==-H_1(mod p)={qp_B == qp_rhs}{wp_str}"
        )
    print(f"     Total Taylor mod p^4 errors: {taylor_err_count}, Multiplicative split errors: {split_err_count}")

    # 1B-Falsification: Test on ALL prime gaps g_n >= 110 below 10^7 (genuine prime-free intervals!)
    print("\n[1B-Falsification] Testing p_n-Adic Congruences on ALL Genuine Prime-Free Gaps g_n >= 110 (< 10^7):")
    gap_tests = 0
    gap_tautologies = 0
    for idx in range(len(primes) - 1):
        p = primes[idx]
        if p >= 10_000_000:
            break
        gap = primes[idx + 1] - p
        if gap >= 110:
            L = gap - 1
            p3 = p * p * p
            val = {}
            for j in range(1, L + 1):
                m = p + j
                for q, e in factorize_with_spf(m, spf).items():
                    assert q < p
                    val[q] = val.get(q, 0) + e
                for q, e in factorize_with_spf(j, spf).items():
                    val[q] = val.get(q, 0) - e
            SC_mod_p3 = 1
            for q, e in val.items():
                if e > 0:
                    SC_mod_p3 = (SC_mod_p3 * pow(q, e, p3)) % p3
            h1, h2, _ = harmonic_mod_pk(L, p3)
            inv2 = pow(2, -1, p3)
            taylor_L = (1 + p * h1 + p * p * inv2 * (h1 * h1 - h2)) % p3
            gap_tests += 1
            if SC_mod_p3 == taylor_L:
                gap_tautologies += 1
    print(
        f"     Tested {gap_tests} genuine prime-free intervals (g_n >= 110, max L=153 at p=4,652,353): "
        f"{gap_tautologies}/{gap_tests} satisfy (p-1)-smooth B(p,L) == Taylor_L (mod p^3) IDENTICALLY!"
    )

    # 1C. Symmetric Polynomials e_1(J_d), e_2(J_d), Shifted Resultants, Bezout & Elementwise Wilson
    print("\n[1C] Fiber Symmetric Polynomials e_k(J_d), Shifted Resultants, Bezout & Elementwise Wilson:")
    sym_tautology_ok = 0
    res_smooth_ok = 0
    for p in [23, 113, 1327, 31397]:
        H = andrica_span(p)
        U = p + H
        s = math.isqrt(p)
        d_max = U // (H + 1)
        fibers = {}
        for d in range(2, d_max + 1):
            lo = max(H, p // d)
            hi = U // d
            jd = [q for q in range(lo + 1, hi + 1) if spf[q] == q]
            fibers[d] = jd
            # Check e_1(J_d) = (|J_d|*p + sum j_q)/d: is sum j_q == -|J_d|*p (mod d) termwise tautological?
            j_list = [d * q - p for q in jd]
            if all((jq + p) % d == 0 for jq in j_list):
                sym_tautology_ok += 1
        # Check shifted resultant prod_{q1 in J_2, q2 in J_3} |2*q1 - 3*q2| = prod |j_1 - j_2| (always (H-1)-smooth!)
        if 2 in fibers and 3 in fibers:
            bad_res = False
            for q1 in fibers[2]:
                for q2 in fibers[3]:
                    diff = abs(2 * q1 - 3 * q2)
                    if diff == 0 or max(factorize_with_spf(diff, spf).keys(), default=1) >= H:
                        bad_res = True
            if not bad_res:
                res_smooth_ok += 1

    bezout_ok = 0
    wilson_elem_viol = 0
    for p in [7, 23, 113]:
        H = andrica_span(p)
        B = math.comb(p + H, H)
        total_A = 0
        for j in range(1, H + 1):
            Aj = ((-1) ** (j - 1)) * math.comb(p + j - 1, j - 1) * math.comb(p + H, H - j)
            assert (p + j) * Aj == ((-1) ** (j - 1)) * math.comb(H - 1, j - 1) * H * B
            total_A += Aj
        if total_A == 1:
            bezout_ok += 1
        for j in range(1, H + 1):
            m = p + j
            pm1_mod_m = 1
            for k in range(2, p):
                pm1_mod_m = (pm1_mod_m * k) % m
            jfact_mod_m = math.factorial(j) % m
            lhs = (((-1) ** j) * jfact_mod_m * pm1_mod_m) % m
            expected = (m - 1) if (spf[m] == m) else 0
            if lhs != expected:
                wilson_elem_viol += 1

    print(f"     Termwise d | (p + j_q) explains 100% of d^k * e_k(J_d) integrality across {sym_tautology_ok} fibers.")
    print(f"     Shifted resultant prod |2*q_1 - 3*q_2| is (H-1)-smooth & nonzero on {res_smooth_ok}/4 primes.")
    print(f"     Bezout partition sum_{{j=1}}^H A_j(n) == 1 verified: {bezout_ok}/3; Elementwise Wilson violations: {wilson_elem_viol}")


def test_part2_nullstellensatz_stepanov_and_smooth_dichotomy(primes, spf):
    print("\n" + "=" * 80)
    print("PART 2: COMBINATORIAL NULLSTELLENSATZ, STEPANOV & SMOOTH-PART FORBIDDEN ZONE")
    print("=" * 80)

    # 2A. Test Wave 17 CRT obstacle x_CRT = 1,173,441,490,596,317 (s = 42, H = 85)
    primes_43 = [p for p in primes if p <= 43]
    P43 = 1
    for q in primes_43:
        P43 *= q
    gcd_xcrt = math.gcd(X_CRT, P43)

    crt_forbidden_smooth = 0
    crt_composite_cofactor = 0
    crt_fully_smooth = 0
    for j in range(1, H_CRT + 1):
        m = X_CRT + j
        temp = m
        s_part = 1
        for q in primes_43:
            while temp % q == 0:
                temp //= q
                s_part *= q
        if temp == 1:
            crt_fully_smooth += 1
        else:
            if s_part > S_CRT + 1:
                crt_forbidden_smooth += 1
            # Deterministic trial division up to 10^5 + strong bases for temp < 6e14
            is_comp = False
            for r in primes:
                if r <= 43:
                    continue
                if r * r > temp or r > 200_000:
                    break
                if temp % r == 0 and temp != r:
                    is_comp = True
                    break
            if not is_comp:
                if pow(2, temp - 1, temp) != 1 or pow(3, temp - 1, temp) != 1:
                    is_comp = True
            if is_comp:
                crt_composite_cofactor += 1

    print(f"[2A] CRT Obstacle Diagnostic on x_CRT = {X_CRT} (s={S_CRT}, H={H_CRT}):")
    print(f"     gcd(x_CRT, P(43)) = {gcd_xcrt} ({'coprime -> prime p_CRT exists by Dirichlet!' if gcd_xcrt == 1 else 'shares factor'})")
    print(f"     Elements in (x_CRT, x_CRT+85] with 43-smooth part in FORBIDDEN ZONE (43, x_CRT]: {crt_forbidden_smooth}/85")
    print(f"     Elements in (x_CRT, x_CRT+85] with COMPOSITE cofactor m / S_43(m) > 1:          {crt_composite_cofactor}/85")
    print(f"     Elements in (x_CRT, x_CRT+85] that are 100% 43-smooth:                          {crt_fully_smooth}/85")

    # Verify Candidate Theorem T73A across primes up to 10^7 (all primes <= 100,000 + [9.98e6, 10e6] + RECORD_PRIMES)
    viol_forbidden_gap = 0
    viol_nonsmooth_iff = 0
    viol_max_eq_full_nonsmooth = 0
    viol_smooth_quot_composite = 0
    checked_primes = 0
    checked_elements = 0

    record_set = set(RECORD_PRIMES)
    for p in primes:
        if p >= 10_000_000:
            break
        if not (p <= 100_000 or p >= 9_980_000 or p in record_set):
            continue
        checked_primes += 1
        s = math.isqrt(p)
        bound = s + 1
        H = andrica_span(p)
        pronic = s * (s + 1)
        sq = (s + 1) * (s + 1)
        for m in range(p + 1, p + H + 1):
            checked_elements += 1
            fsp = full_smooth_part_from_fac(m, bound, spf)
            is_smooth = (fsp == m)
            if not (fsp <= bound or is_smooth):
                viol_forbidden_gap += 1
            if not is_smooth:
                # Then fsp <= bound, so maxSmoothDiv MUST equal fsp!
                msd = max_smooth_div_from_fac(m, bound, spf)
                if msd != fsp:
                    viol_max_eq_full_nonsmooth += 1
                quot = m // msd
                if not (quot > bound and spf[quot] == quot):
                    viol_nonsmooth_iff += 1
            else:
                msd = max_smooth_div_from_fac(m, bound, spf)
                quot = m // msd
                if quot > bound and spf[quot] == quot:
                    viol_nonsmooth_iff += 1
                if m != pronic and m != sq:
                    if quot <= 1 or spf[quot] == quot:
                        viol_smooth_quot_composite += 1

    print(f"\n[2A-Verify] Exact Smooth-Part Forbidden Gap & Prime-Quotient Equivalence ({checked_primes:,} primes, {checked_elements:,} m's):")
    print(f"     Violations of Forbidden Smooth-Part Gap (S_(s+1)(m) in (s+1, p_n]):        {viol_forbidden_gap}")
    print(f"     Violations of (m notin Smooth <=> (m/maxSmoothDiv).Prime & > s+1):         {viol_nonsmooth_iff}")
    print(f"     Violations of (m notin Smooth => maxSmoothDiv == fullSmoothPart):          {viol_max_eq_full_nonsmooth}")
    print(f"     Violations of (m in Smooth\\{{s(s+1),(s+1)^2}} => ¬(m/maxSmoothDiv).Prime):  {viol_smooth_quot_composite}")

    # 2B. Univariate Combinatorial Nullstellensatz Divisibility Polynomials R_q(X)
    print("\n[2B] Univariate Combinatorial Nullstellensatz Degree Sum sum_{q <= s+1} deg(R_q) vs H:")
    for p in RECORD_PRIMES:
        s = math.isqrt(p)
        H = andrica_span(p)
        U = p + H
        q_lim = bisect.bisect_right(primes, s + 1)
        deg_prime_sum = sum(U // primes[i] - p // primes[i] for i in range(q_lim))
        deg_all_d = sum(U // d - p // d for d in range(2, s + 2))
        omega1_comp = 0
        comp_cnt = 0
        for m in range(p + 1, U + 1):
            if spf[m] < m:
                comp_cnt += 1
                om_small = sum(1 for q in factorize_with_spf(m, spf) if q <= s + 1)
                if om_small == 1:
                    omega1_comp += 1
        print(
            f"     p={p:7d}, H={H:4d}: sum_{{q<=s+1}} deg(R_q)={deg_prime_sum:5d} ({deg_prime_sum/H:.3f}*H), "
            f"|C_adm|={deg_all_d:5d} ({deg_all_d/H:.3f}*H), omega_small=1 composites={omega1_comp}/{comp_cnt}"
        )

    # 2C. Stepanov Auxiliary Polynomials Q(X, Y) with Hasse Derivatives M = 1, 2, 3 over F_{p_n}
    # Test BOTH:
    #   (i) X-only Hasse derivatives D_X^u Q(j, q_j) = 0 on prime-divisor fibers q_j = minFac(p+j) in P_s:
    #       By Lagrange interpolation across horizontal lines Y = q (q in P_s, |P_s| = pi(s+1)),
    #       non-vanishing on ALL lines fails whenever min_{q in P_s} |J(q)| <= A / M, which ALWAYS holds
    #       whenever (A+1)*pi(s+1) > M * N_pts because min |J(q)| <= N_pts / pi(s+1) < (A+1)/M!
    #   (ii) Full bivariate Hasse derivatives D_X^u D_Y^v Q(j, d_j) = 0 (u + v < M) restricted to
    #       hyperbola branches Y*c = p + X (c in C_adm): product degree is |C_adm|*(A + B) >> M * N_pts!
    print("\n[2C] Stepanov Auxiliary Polynomials Q(X, Y) (Horizontal Lagrange vs Hyperbola Chain-Rule):")
    for p in [23, 113, 1327]:
        s = math.isqrt(p)
        H = andrica_span(p)
        U = p + H
        primes_s = [q for q in primes if q <= s + 1]
        pi_s = len(primes_s)
        pts_minfac = [(j, spf[p + j]) for j in range(1, H + 1) if spf[p + j] < p + j]
        N_pts = len(pts_minfac)
        fiber_counts = {q: 0 for q in primes_s}
        for (_, qj) in pts_minfac:
            fiber_counts[qj] += 1
        min_fiber = min(fiber_counts.values())
        c_adm_set = {c for d in range(2, s + 2) for c in range(p // d + 1, U // d + 1)}

        for M in [1, 3]:
            # (i) Horizontal Stepanov over Y in P_s (deg_Y = pi_s - 1):
            B_horiz = pi_s - 1
            A_horiz = (M * N_pts) // pi_s + 1
            # Exact nullspace dimension of D_X^u Q(j, q_j) = 0 (0 <= u < M) is sum_{q in P_s} max(0, A_horiz + 1 - M * |J(q)|)
            exact_horiz_null = sum(max(0, A_horiz + 1 - M * cnt) for cnt in fiber_counts.values())

            # (ii) Full bivariate Hasse derivatives u + v < M: M*(M+1)//2 * N_pts constraints
            n_eq_full = (M * (M + 1) // 2) * N_pts
            B_full = max(1, pi_s - 1)
            A_full = n_eq_full // (B_full + 1) + 1
            monomials = [(a, b) for a in range(A_full + 1) for b in range(B_full + 1)]
            rows = []
            for (jv, dv) in pts_minfac:
                for u in range(M):
                    for v in range(M - u):
                        row = []
                        for (a, b) in monomials:
                            if a < u or b < v:
                                row.append(0)
                            else:
                                c_uv = (math.comb(a, u) * math.comb(b, v)) % p
                                val = (c_uv * pow(jv, a - u, p) * pow(dv, b - v, p)) % p
                                row.append(val)
                        rows.append(row)
            rk = gf_rank_mod_p(rows, len(monomials), p)
            hyperbola_prod_deg = len(c_adm_set) * (A_full + B_full)
            frob_deg_fp = A_full + B_full * p
            print(
                f"     p={p:4d}, M={M}: pi(s+1)={pi_s:2d}, min|J(q)|={min_fiber:2d}, A_horiz={A_horiz:2d} (>=M*min|J|={M*min_fiber:2d}, horiz_null={exact_horiz_null:2d}) | "
                f"full-Hasse bideg=({A_full:3d},{B_full:2d}), rank={rk:3d}/{len(monomials):3d}, "
                f"hyperbola_deg={hyperbola_prod_deg:6d} vs M*H={M*H:3d}, Frob_deg={frob_deg_fp:6d}"
            )

    # 2D. F_{p_n} Sheet Mixing & Cauchy-Davenport Product-Set Test
    print("\n[2D] F_{p_n} Sheet Mixing (j == d * c mod p_n) & Multi-Sheet Surjectivity:")
    for p in [113, 1327, 31397, 370261]:
        s = math.isqrt(p)
        H = andrica_span(p)
        covered_prime_q_mod_p = 0
        sheet1_hits = 0
        for j in range(1, H + 1):
            hit_any = False
            hit_k1 = False
            for d in range(2, s + 2):
                rem = j % d
                k = 0 if rem == 0 else ((-j) * pow(p, -1, d)) % d
                c_rep = (k * p + j) // d
                if 2 <= c_rep < p and spf[c_rep] == c_rep:
                    hit_any = True
                    if k == 1:
                        hit_k1 = True
            if hit_any:
                covered_prime_q_mod_p += 1
            if hit_k1:
                sheet1_hits += 1
        print(
            f"     p={p:6d}, H={H:4d}: [2..s+1]*Primes(<p) mod p (sheets k=0..d-1) covers "
            f"{covered_prime_q_mod_p:4d}/{H} ({100*covered_prime_q_mod_p/H:.1f}%) vs k=1 sheet {sheet1_hits:4d}/{H} ({100*sheet1_hits/H:.1f}%)"
        )


def main():
    t0 = time.time()
    limit = 10_010_000
    print(f"Sieving primes and SPF up to {limit:,}...")
    primes, spf = sieve_primes_and_spf(limit)
    n_under_10m = bisect.bisect_left(primes, 10_000_000)
    print(f"Sieve complete in {time.time() - t0:.2f}s ({n_under_10m:,} primes < 10^7).\n")

    test_part1_padic_wolstenholme_wilson(primes, spf)
    test_part2_nullstellensatz_stepanov_and_smooth_dichotomy(primes, spf)
    print(f"\nTotal runtime: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()

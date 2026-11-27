#!/usr/bin/env python3
"""
Track A Explorer A3 — Quadratic Norm Forms, Fermat Difference-of-Squares &
Mod-p_n Hyperbola DFT / Kloosterman / Quadratic Reciprocity Lab.

Tests across primes up to 10^7 and all record-gap primes (7 .. 4,652,353):
  1. Exact Jacobi/Legendre Quadratic Reciprocity twist on m = p_n + j in (p_n, U_n]:
     - Algebraic tautology check vs Solovay-Strassen Euler-criterion pseudoprimes
     - Short character sums sum_{j=1}^H (j / p_n) (Burgess / Polya-Vinogradov scaling)
     - Stratum decomposition (Primes / (s+1)-Smooth / Semiprime-Cofactor) of (j / p_n)
     - Arithmetic-weighted Legendre twists: Lambda, mu, Liouville lambda, tau - 4,
       and norm-multiplicity R_p(m) = sum_{k | m} (k / p_n)
  2. Mod-p_n Hyperbola DFT & Kloosterman-type sums:
     - K(a, b; p_n) = sum_{m in I_n} exp(2*pi*i*(a*d*(m) + b*c*(m))/p_n)
     - Full divisor Kloosterman sums tilde_K(a, b; p_n) = sum_{d=2}^{s+1} e_p(a*d) sum_c e_p(b*c)
     - Mod-p_n product congruence {d*c mod p_n} vs integer k=1 sheet d*c = p_n + j
  3. Quadratic Norm Forms m = p_n + k*a^2 and m = a^2 - k*p_n in (p_n, U_n]:
     - Prime hit-rate falsification on {p_n + a^2 <= U_n} and {p_n + k*a^2 <= U_n}
     - Split-prime norm restriction (-k*p_n / q) = +1
  4. Fermat Parabola Clustering 4*m = (c + d)^2 - (c - d)^2:
     - Exact distribution of minimal Fermat parameter A*(m) = d*(m) + m / d*(m)
     - Cumulative composite coverage by Fermat parabolas 2s + 1 <= A <= 2s + M
     - Residue-class survival mod small conductors (8, 12, 24, 30, 60)
  5. Roughness / minFac > sqrt(s+1) Parity & Omega <= 3 Anatomy on I_n.
"""

import array
import cmath
import math
import time

LIMIT_PRIME = 10_000_000
# Need sieve up to U_max = 10^7 + 2*sqrt(10^7) + 2 <= 10,007,000
SIEVE_LIMIT = 10_010_000

RECORD_GAP_PRIMES = [
    7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733, 4652353
]


def build_spf_and_primes(limit: int):
    """Smallest prime factor array (uint32) up to limit and list of primes <= LIMIT_PRIME."""
    t0 = time.time()
    spf = array.array("I", range(limit + 1))
    spf[0] = 0
    if limit >= 1:
        spf[1] = 1
    r = math.isqrt(limit)
    for i in range(2, r + 1):
        if spf[i] == i:  # prime
            step = i
            start = i * i
            for j in range(start, limit + 1, step):
                if spf[j] == j:
                    spf[j] = i
    primes = array.array("I")
    for i in range(2, min(limit, LIMIT_PRIME) + 1):
        if spf[i] == i:
            primes.append(i)
    dt = time.time() - t0
    print(f"[Init] Built SPF up to {limit:,} and {len(primes):,} primes <= {LIMIT_PRIME:,} in {dt:.2f}s")
    return spf, primes


def jacobi_symbol(a: int, n: int) -> int:
    """Standard Jacobi symbol (a / n) for odd positive integer n >= 1."""
    if n == 1:
        return 1
    a %= n
    res = 1
    while a != 0:
        while (a & 1) == 0:
            a >>= 1
            r = n & 7
            if r == 3 or r == 5:
                res = -res
        a, n = n, a
        if (a & 3) == 3 and (n & 3) == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def factorize_spf(m: int, spf) -> list:
    """Return list of (prime, exp) for m >= 2 using spf table."""
    out = []
    while m > 1:
        p = spf[m]
        e = 1
        m //= p
        while m > 1 and spf[m] == p:
            e += 1
            m //= p
        out.append((p, e))
    return out


def divisors_from_factors(facs: list) -> list:
    divs = [1]
    for p, e in facs:
        cur = []
        pe = 1
        for _ in range(e):
            pe *= p
            for d in divs:
                cur.append(d * pe)
        divs.extend(cur)
    return divs


def max_smooth_div_from_divs(divs: list, bound: int) -> int:
    best = 1
    for d in divs:
        if d <= bound and d > best:
            best = d
    return best


def analyze_interval_full(p: int, spf):
    """Detailed anatomical, QR, Kloosterman, norm-form, and Fermat analysis of I_p = (p, U]."""
    s = math.isqrt(p)
    H = 1 + math.isqrt(4 * p)
    U = p + H
    bound = s + 1

    n_primes = 0
    n_smooth = 0
    n_cof = 0

    leg_all = 0
    leg_prime = 0
    leg_smooth = 0
    leg_cof = 0

    leg_liouville = 0
    leg_mobius = 0
    leg_tau_sub4 = 0
    sum_Rp_all = 0
    sum_Rp_comp = 0
    sum_Rp_prime = 0

    qr_mismatch = 0
    euler_pseudo_odd_comp = 0
    n_odd_comp = 0

    # Fermat A*(m) = d*(m) + c*(m) statistics on composites
    fermat_cov_c2 = 0       # A <= 2s + 2
    fermat_cov_c10 = 0      # A <= 2s + 10
    fermat_cov_sqrt = 0     # A <= 2s + isqrt(s)
    fermat_cov_tenth = 0    # A <= 2s + max(1, s // 10)
    fermat_cov_half = 0     # A <= 2s + max(1, s // 2)

    # Rough minFac > sqrt(s+1) anatomy
    r_cut = math.isqrt(bound)
    rough_primes = 0
    rough_omega2 = 0
    rough_omega3 = 0
    rough_omega4plus = 0

    # Kloosterman-type sums on maxSmoothDiv: e_p(a*d* + b*c*)
    two_pi_over_p = 2.0 * math.pi / p
    kloos_1_1 = 0j
    kloos_1_m1 = 0j
    kloos_s_1 = 0j
    kloos_1_halfp = 0j
    halfp = (p - 1) // 2

    kloos_comp_1_1 = 0j
    kloos_comp_1_halfp = 0j

    for j in range(1, H + 1):
        m = p + j
        facs = factorize_spf(m, spf)
        is_p = (len(facs) == 1 and facs[0][1] == 1)

        # Jacobi / Legendre symbol (j / p)
        lj = jacobi_symbol(j, p)
        leg_all += lj

        # Verify Jacobi Quadratic Reciprocity identity on m = 2^v * m_odd
        m_odd = m
        v2 = 0
        while (m_odd & 1) == 0:
            m_odd >>= 1
            v2 += 1
        two_p = -1 if (p & 7) in (3, 5) else 1
        sign_2 = two_p if (v2 & 1) else 1
        # QR: (m_odd / p) = (-1)^((p-1)/2 * (m_odd-1)/2) * (p / m_odd)
        flip = -1 if (((p - 1) >> 1) & 1) and (((m_odd - 1) >> 1) & 1) else 1
        pm_odd = jacobi_symbol(p, m_odd)
        if lj != sign_2 * flip * pm_odd:
            qr_mismatch += 1

        # Solovay-Strassen Euler test base p on odd composite m = p + j:
        # Since p == -j (mod m), p^((m-1)/2) == (-j)^((m-1)/2) (mod m)
        if not is_p and (m & 1) == 1:
            n_odd_comp += 1
            jm = jacobi_symbol(p, m)  # nonzero since gcd(p, m) = 1
            target = jm % m
            if pow(p % m, (m - 1) >> 1, m) == target:
                euler_pseudo_odd_comp += 1

        # Arithmetic invariants
        omega_mult = 0
        sqfree = True
        tau = 1
        max_pf = 1
        min_pf = facs[0][0]
        Rp = 1
        for q, e in facs:
            omega_mult += e
            if e > 1:
                sqfree = False
            tau *= (e + 1)
            if q > max_pf:
                max_pf = q
            qp = jacobi_symbol(q, p)
            if qp == 1:
                Rp *= (e + 1)
            else:
                # qp == -1 (since q < m < 2p and q != p)
                Rp *= (1 if (e & 1) == 0 else 0)

        liouville = -1 if (omega_mult & 1) else 1
        mobius = (liouville if sqfree else 0)

        leg_liouville += lj * liouville
        leg_mobius += lj * mobius
        leg_tau_sub4 += lj * (tau - 4)
        sum_Rp_all += Rp

        if min_pf > r_cut:
            if is_p:
                rough_primes += 1
            elif omega_mult == 2:
                rough_omega2 += 1
            elif omega_mult == 3:
                rough_omega3 += 1
            else:
                rough_omega4plus += 1

        if is_p:
            n_primes += 1
            leg_prime += lj
            sum_Rp_prime += Rp
            d_star = 1
            c_star = m
        else:
            sum_Rp_comp += Rp
            if max_pf <= bound:
                n_smooth += 1
                leg_smooth += lj
            else:
                n_cof += 1
                leg_cof += lj
            divs = divisors_from_factors(facs)
            d_star = max_smooth_div_from_divs(divs, bound)
            c_star = m // d_star
            A_star = d_star + c_star
            u_A = A_star - 2 * s
            if u_A <= 2:
                fermat_cov_c2 += 1
            if u_A <= 10:
                fermat_cov_c10 += 1
            if u_A <= math.isqrt(max(1, s)):
                fermat_cov_sqrt += 1
            if u_A <= max(1, s // 10):
                fermat_cov_tenth += 1
            if u_A <= max(1, s // 2):
                fermat_cov_half += 1

        ph11 = cmath.exp(1j * two_pi_over_p * ((d_star + c_star) % p))
        ph1m1 = cmath.exp(1j * two_pi_over_p * ((d_star - c_star) % p))
        phs1 = cmath.exp(1j * two_pi_over_p * ((s * d_star + c_star) % p))
        ph1hp = cmath.exp(1j * two_pi_over_p * ((d_star + halfp * c_star) % p))
        kloos_1_1 += ph11
        kloos_1_m1 += ph1m1
        kloos_s_1 += phs1
        kloos_1_halfp += ph1hp
        if not is_p:
            kloos_comp_1_1 += ph11
            kloos_comp_1_halfp += ph1hp

    # Check quadratic norm primes p + a^2 in I_p
    a_max = math.isqrt(H)
    norm1_primes = 0
    for a in range(1, a_max + 1):
        ma = p + a * a
        if spf[ma] == ma:
            norm1_primes += 1

    # Check real quadratic norm primes a^2 - k*p in I_p for 1 <= k <= 10
    real_norm_k10_primes = 0
    for k in range(1, 11):
        lo_sq = (k + 1) * p + 1
        hi_sq = (k + 1) * p + H
        a0 = math.isqrt(lo_sq - 1) + 1
        while a0 * a0 <= hi_sq:
            mk = a0 * a0 - k * p
            if spf[mk] == mk:
                real_norm_k10_primes += 1
            a0 += 1

    return {
        "p": p, "s": s, "H": H,
        "n_primes": n_primes, "n_smooth": n_smooth, "n_cof": n_cof,
        "leg_all": leg_all, "leg_prime": leg_prime, "leg_smooth": leg_smooth, "leg_cof": leg_cof,
        "leg_liouville": leg_liouville, "leg_mobius": leg_mobius, "leg_tau_sub4": leg_tau_sub4,
        "sum_Rp_all": sum_Rp_all, "sum_Rp_prime": sum_Rp_prime, "sum_Rp_comp": sum_Rp_comp,
        "qr_mismatch": qr_mismatch,
        "euler_pseudo_odd_comp": euler_pseudo_odd_comp, "n_odd_comp": n_odd_comp,
        "fermat_cov_c2": fermat_cov_c2, "fermat_cov_c10": fermat_cov_c10,
        "fermat_cov_sqrt": fermat_cov_sqrt, "fermat_cov_tenth": fermat_cov_tenth,
        "fermat_cov_half": fermat_cov_half,
        "rough_primes": rough_primes, "rough_omega2": rough_omega2,
        "rough_omega3": rough_omega3, "rough_omega4plus": rough_omega4plus,
        "kloos_1_1": abs(kloos_1_1), "kloos_1_m1": abs(kloos_1_m1),
        "kloos_s_1": abs(kloos_s_1), "kloos_1_halfp": abs(kloos_1_halfp),
        "kloos_comp_1_1": abs(kloos_comp_1_1), "kloos_comp_1_halfp": abs(kloos_comp_1_halfp),
        "norm1_primes": norm1_primes, "a_max": a_max,
        "real_norm_k10_primes": real_norm_k10_primes,
    }


def scan_all_primes_norm_and_fermat(primes, spf):
    """Fast scan across all 664,579 primes <= 10^7 for falsification checks."""
    t0 = time.time()
    n_total = 0
    n_ge_2m = 0

    # Falsification 1: How often does {p + a^2 : 1 <= a <= isqrt(H)} contain ZERO primes?
    zero_norm1_all = 0
    zero_norm1_ge_2m = 0
    first_zero_norm1_ge_2m = None

    # Falsification 2: How often does {p + k*a^2 : k in {1,2,3,6}, a >= 2, <= U} contain ZERO primes?
    zero_norm_k1236_ge_2m = 0
    first_zero_norm_k1236_ge_2m = None

    # Falsification 3: How often does {a^2 - k*p in (p, U] : 1 <= k <= 16} contain ZERO primes?
    zero_real_norm16_ge_2m = 0
    first_zero_real_norm16_ge_2m = None

    # Falsification 4: Short Legendre sum |sum_{j=1}^H (j / p)| / sqrt(p) across sampled primes
    # (Exact Legendre scan over every 100th prime >= 2M + all record-gap primes + primes near 10^7)
    max_leg_over_sqrtp = 0.0
    arg_max_leg = 0
    min_leg_over_sqrtp = 1e9
    arg_min_leg = 0

    # Falsification 5: On primes >= 2,000,000, check Fermat uncovered wheel-30 residues
    # Specifically: among integers m in I_n with gcd(m, 30) == 1, how many are NOT on
    # Fermat parabolas A*(m) <= 2s + isqrt(s)? And how many of those are STILL composite?
    min_nonfermat_comp_frac = 1.0

    for idx, p in enumerate(primes):
        if p < 7:
            continue
        n_total += 1
        H = 1 + math.isqrt(4 * p)
        a_max = math.isqrt(H)

        hit1 = False
        for a in range(1, a_max + 1):
            ma = p + a * a
            if spf[ma] == ma:
                hit1 = True
                break
        if not hit1:
            zero_norm1_all += 1
            if p >= 2_000_000:
                zero_norm1_ge_2m += 1
                if first_zero_norm1_ge_2m is None:
                    first_zero_norm1_ge_2m = p

        if p >= 2_000_000:
            n_ge_2m += 1
            # Test {p + k*a^2 : k in (1,2,3,6), a >= 2}
            hit_k = False
            for k in (1, 2, 3, 6):
                a = 2
                while k * a * a <= H:
                    mk = p + k * a * a
                    if spf[mk] == mk:
                        hit_k = True
                        break
                    a += 1
                if hit_k:
                    break
            if not hit_k:
                zero_norm_k1236_ge_2m += 1
                if first_zero_norm_k1236_ge_2m is None:
                    first_zero_norm_k1236_ge_2m = p

            # Test real quadratic norms a^2 - k*p in (p, p+H], 1 <= k <= 16
            hit_rn = False
            for k in range(1, 17):
                lo_sq = (k + 1) * p + 1
                hi_sq = (k + 1) * p + H
                a0 = math.isqrt(lo_sq - 1) + 1
                while a0 * a0 <= hi_sq:
                    mk = a0 * a0 - k * p
                    if spf[mk] == mk:
                        hit_rn = True
                        break
                    a0 += 1
                if hit_rn:
                    break
            if not hit_rn:
                zero_real_norm16_ge_2m += 1
                if first_zero_real_norm16_ge_2m is None:
                    first_zero_real_norm16_ge_2m = p

            # Sampled Legendre short character sum check
            if idx % 250 == 0 or idx >= len(primes) - 200:
                lsum = 0
                for j in range(1, H + 1):
                    lsum += jacobi_symbol(j, p)
                ratio = lsum / math.sqrt(p)
                if abs(ratio) > max_leg_over_sqrtp:
                    max_leg_over_sqrtp = abs(ratio)
                    arg_max_leg = p
                if ratio < min_leg_over_sqrtp:
                    min_leg_over_sqrtp = ratio
                    arg_min_leg = p

    dt = time.time() - t0
    print(f"[Global Scan] Completed scan over {n_total:,} primes <= {LIMIT_PRIME:,} "
          f"({n_ge_2m:,} primes >= 2,000,000) in {dt:.2f}s")
    return {
        "n_total": n_total,
        "n_ge_2m": n_ge_2m,
        "zero_norm1_all": zero_norm1_all,
        "zero_norm1_ge_2m": zero_norm1_ge_2m,
        "first_zero_norm1_ge_2m": first_zero_norm1_ge_2m,
        "zero_norm_k1236_ge_2m": zero_norm_k1236_ge_2m,
        "first_zero_norm_k1236_ge_2m": first_zero_norm_k1236_ge_2m,
        "zero_real_norm16_ge_2m": zero_real_norm16_ge_2m,
        "first_zero_real_norm16_ge_2m": first_zero_real_norm16_ge_2m,
        "max_leg_over_sqrtp": max_leg_over_sqrtp,
        "arg_max_leg": arg_max_leg,
        "min_leg_over_sqrtp": min_leg_over_sqrtp,
        "arg_min_leg": arg_min_leg,
    }


def check_mod_p_hyperbola_sheet_vs_congruence(p: int, spf):
    """Compare {d*c mod p : 2 <= d <= s+1, 2 <= c <= (p+H)//2} vs k=1 integer sheet d*c = p + j."""
    s = math.isqrt(p)
    H = 1 + math.isqrt(4 * p)
    bound = s + 1
    c_max = (p + H) // 2

    hit_mod_p = [False] * (H + 1)
    hit_k1 = [False] * (H + 1)

    for d in range(2, bound + 1):
        # k = 0: d*c = j <= H
        for c in range(2, H // d + 1):
            hit_mod_p[d * c] = True
        # k >= 1: k*p + 1 <= d*c <= k*p + H, with c <= c_max
        k_hi = (d * c_max) // p
        for k in range(1, k_hi + 1):
            lo_c = max(2, (k * p) // d + 1)
            hi_c = min(c_max, (k * p + H) // d)
            for c in range(lo_c, hi_c + 1):
                j = d * c - k * p
                if 1 <= j <= H:
                    hit_mod_p[j] = True
                    if k == 1:
                        hit_k1[j] = True

    cnt_mod_p = sum(1 for j in range(1, H + 1) if hit_mod_p[j])
    cnt_k1 = sum(1 for j in range(1, H + 1) if hit_k1[j])
    return H, cnt_mod_p, cnt_k1


def check_fermat_residue_obstructions(p: int, spf):
    """Check residue classes mod W in {8, 12, 24, 30, 60} on I_p vs Fermat parabolas."""
    s = math.isqrt(p)
    H = 1 + math.isqrt(4 * p)
    bound = s + 1

    # Focus on coprime-to-30 candidates in I_p
    wheel30_total = 0
    wheel30_primes = 0
    wheel30_fermat_sqrt = 0
    wheel30_fermat_tenth = 0
    wheel30_nonfermat_comp = 0

    mod24_nonfermat_comp = set()
    mod60_nonfermat_comp = set()

    for j in range(1, H + 1):
        m = p + j
        if math.gcd(m, 30) != 1:
            continue
        wheel30_total += 1
        if spf[m] == m:
            wheel30_primes += 1
            continue
        facs = factorize_spf(m, spf)
        divs = divisors_from_factors(facs)
        d_star = max_smooth_div_from_divs(divs, bound)
        c_star = m // d_star
        u_A = (d_star + c_star) - 2 * s
        if u_A <= math.isqrt(max(1, s)):
            wheel30_fermat_sqrt += 1
        else:
            wheel30_nonfermat_comp += 1
            mod24_nonfermat_comp.add(m % 24)
            mod60_nonfermat_comp.add(m % 60)
        if u_A <= max(1, s // 10):
            wheel30_fermat_tenth += 1

    return {
        "p": p, "H": H,
        "w30_total": wheel30_total,
        "w30_primes": wheel30_primes,
        "w30_fermat_sqrt": wheel30_fermat_sqrt,
        "w30_fermat_tenth": wheel30_fermat_tenth,
        "w30_nonfermat_comp": wheel30_nonfermat_comp,
        "n_mod24_classes": len(mod24_nonfermat_comp),  # out of phi(24)=8
        "n_mod60_classes": len(mod60_nonfermat_comp),  # out of phi(60)=16
    }


def extra_diagnostics(primes, spf):
    """Part 5: Extra diagnostics on {p + k*a^2}, d*(m) Legendre twist, and all-divisor Kloosterman."""
    # 5A: Check {p + k*a^2 <= U : k in {1,2,3,6}, a >= 2} below 2M, and {p + 6*a^2 <= U : a >= 1} >= 2M
    zero_k1236_lt_2m = 0
    ex_k1236_lt_2m = []
    min_k1236_ge_2m = 10**9
    arg_min_k1236_ge_2m = None

    zero_6a2_ge_2m = 0
    first_zero_6a2_ge_2m = None

    for p in primes:
        if p < 7:
            continue
        H = 1 + math.isqrt(4 * p)
        if p < 2_000_000:
            cnt = 0
            for k in (1, 2, 3, 6):
                a = 2
                while k * a * a <= H:
                    if spf[p + k * a * a] == p + k * a * a:
                        cnt += 1
                        break
                    a += 1
                if cnt > 0:
                    break
            if cnt == 0:
                zero_k1236_lt_2m += 1
                if len(ex_k1236_lt_2m) < 5:
                    ex_k1236_lt_2m.append(p)
        else:
            cnt = 0
            for k in (1, 2, 3, 6):
                a = 2
                while k * a * a <= H:
                    if spf[p + k * a * a] == p + k * a * a:
                        cnt += 1
                    a += 1
            if cnt < min_k1236_ge_2m:
                min_k1236_ge_2m = cnt
                arg_min_k1236_ge_2m = p

            cnt6 = 0
            a = 1
            while 6 * a * a <= H:
                if spf[p + 6 * a * a] == p + 6 * a * a:
                    cnt6 += 1
                    break
                a += 1
            if cnt6 == 0:
                zero_6a2_ge_2m += 1
                if first_zero_6a2_ge_2m is None:
                    first_zero_6a2_ge_2m = p

    print("\n" + "=" * 98)
    print("PART 5: SUPPLEMENTARY DIAGNOSTICS (MULTI-NORM TAIL, d*(m) LEGENDRE TWIST, DIVISOR KLOOSTERMAN)")
    print("=" * 98)
    print(f"  5A. Multi-norm {{p + k*a^2 : k in {{1,2,3,6}}, a >= 2}} below 2M: "
          f"{zero_k1236_lt_2m:,} zero-prime intervals (examples: {ex_k1236_lt_2m}); "
          f"min count in [2M, 10M] = {min_k1236_ge_2m} at p = {arg_min_k1236_ge_2m}")
    print(f"  5B. Single 6-norm {{p + 6*a^2 <= U : a >= 1}} in [2M, 10M]: "
          f"{zero_6a2_ge_2m:,} zero-prime intervals (first >= 2M: p = {first_zero_6a2_ge_2m})")

    # 5C: Check sum_{m in I_p} (d*(m) / p) and all-divisor Kloosterman tilde_K(a, b; p)
    print("\n  5C. Legendre twist on maxSmoothDiv sum_{m in I_p} (d*(m)/p) & all-divisor |tilde_K(a,b;p)|:")
    for p in [113, 1327, 31397, 370261, 1357201, 2010733, 4652353, 9_999_991]:
        s = math.isqrt(p)
        H = 1 + math.isqrt(4 * p)
        U = p + H
        bound = s + 1
        sum_leg_dstar_all = 0
        sum_leg_dstar_comp = 0
        for j in range(1, H + 1):
            m = p + j
            if spf[m] == m:
                sum_leg_dstar_all += 1
            else:
                facs = factorize_spf(m, spf)
                divs = divisors_from_factors(facs)
                ds = max_smooth_div_from_divs(divs, bound)
                val = jacobi_symbol(ds, p)
                sum_leg_dstar_all += val
                sum_leg_dstar_comp += val

        # All-divisor geometric hyperbola Kloosterman sum tilde_K(1, 1; p) and tilde_K(1, (p-1)//2; p)
        two_pi_p = 2.0 * math.pi / p
        tk_1_1 = 0j
        tk_1_hp = 0j
        hp = (p - 1) // 2
        w1 = cmath.exp(1j * two_pi_p)
        whp = cmath.exp(1j * two_pi_p * hp)
        for d in range(2, bound + 1):
            c1 = p // d + 1
            c2 = U // d
            if c1 <= c2:
                ed = cmath.exp(1j * two_pi_p * d)
                tk_1_1 += ed * (cmath.exp(1j * two_pi_p * (c2 + 1)) - cmath.exp(1j * two_pi_p * c1)) / (w1 - 1.0)
                tk_1_hp += ed * (cmath.exp(1j * two_pi_p * ((hp * (c2 + 1)) % p)) -
                                 cmath.exp(1j * two_pi_p * ((hp * c1) % p))) / (whp - 1.0)

        print(f"    p = {p:>9} (H={H:>4}): sum(d*/p)_all = {sum_leg_dstar_all:>5}, "
              f"sum(d*/p)_comp = {sum_leg_dstar_comp:>5} | "
              f"|tilde_K(1,1)| = {abs(tk_1_1):>8.2f}, |tilde_K(1,(p-1)/2)| = {abs(tk_1_hp):>6.2f}")


def main():
    spf, primes = build_spf_and_primes(SIEVE_LIMIT)

    test_primes = RECORD_GAP_PRIMES + [9_999_943, 9_999_973, 9_999_991]

    print("\n" + "=" * 98)
    print("PART 1: QUADRATIC RECIPROCITY, STRATIFIED LEGENDRE SUMS & NORM MULTIPLICITY R_p(m)")
    print("=" * 98)
    hdr = (f"{'p':>9} {'H':>5} | {'Pr':>4} {'Sm':>4} {'Cf':>4} | "
           f"{'L_all':>6} {'L_pr':>5} {'L_sm':>5} {'L_cf':>5} | "
           f"{'L_lam':>6} {'L_t-4':>6} | {'Rp_all/H':>8} {'Rp_cp/H':>8} | {'QR_err':>6} {'EuPs':>4}")
    print(hdr)
    print("-" * len(hdr))
    results = []
    for p in test_primes:
        r = analyze_interval_full(p, spf)
        results.append(r)
        H = r["H"]
        print(f"{p:>9} {H:>5} | {r['n_primes']:>4} {r['n_smooth']:>4} {r['n_cof']:>4} | "
              f"{r['leg_all']:>6} {r['leg_prime']:>5} {r['leg_smooth']:>5} {r['leg_cof']:>5} | "
              f"{r['leg_liouville']:>6} {r['leg_tau_sub4']:>6} | "
              f"{r['sum_Rp_all']/H:>8.3f} {r['sum_Rp_comp']/H:>8.3f} | "
              f"{r['qr_mismatch']:>6} {r['euler_pseudo_odd_comp']:>4}")

    print("\n" + "=" * 98)
    print("PART 2: MOD-p_n KLOOSTERMAN / HYPERBOLA DFT & PRODUCT CONGRUENCE VS k=1 SHEET")
    print("=" * 98)
    hdr2 = (f"{'p':>9} {'H':>5} | {'|K(1,1)|':>9} {'|Kc(1,1)|':>9} {'|K(1,-1)|':>9} "
            f"{'|K(s,1)|':>9} {'|K(1,hp)|':>9} {'|Kc(1,hp)|':>9} | {'N1_pr':>5} {'RN10_pr':>7}")
    print(hdr2)
    print("-" * len(hdr2))
    for r in results:
        print(f"{r['p']:>9} {r['H']:>5} | "
              f"{r['kloos_1_1']:>9.2f} {r['kloos_comp_1_1']:>9.2f} {r['kloos_1_m1']:>9.2f} "
              f"{r['kloos_s_1']:>9.2f} {r['kloos_1_halfp']:>9.2f} {r['kloos_comp_1_halfp']:>9.2f} | "
              f"{r['norm1_primes']:>5} {r['real_norm_k10_primes']:>7}")

    print("\n[Mod-p_n Congruence {d*c mod p_n} vs Integer k=1 Sheet {d*c = p_n + j}]:")
    for p in [113, 1327, 31397, 370261]:
        H, cnt_mod, cnt_k1 = check_mod_p_hyperbola_sheet_vs_congruence(p, spf)
        print(f"  p = {p:>7}: H = {H:>4}, #{ '{d*c mod p in [1,H]}' } = {cnt_mod:>4} / {H} "
              f"({100.0*cnt_mod/H:.1f}%), #{ '{d*c == p+j (k=1)}' } = {cnt_k1:>4} / {H} "
              f"(composites = {cnt_k1}, primes = {H - cnt_k1})")

    print("\n" + "=" * 98)
    print("PART 3: FERMAT PARABOLA CLUSTERING 4m = A^2 - B^2 & ROUGH minFac > sqrt(s+1) ANATOMY")
    print("=" * 98)
    hdr3 = (f"{'p':>9} {'Comp':>5} | {'A<=2s+2':>8} {'<=2s+10':>8} {'<=2s+sq':>8} "
            f"{'<=2.1s':>8} {'<=2.5s':>8} | {'R_pr':>5} {'R_w2':>5} {'R_w3':>5} {'R_w4+':>5}")
    print(hdr3)
    print("-" * len(hdr3))
    for r in results:
        comp = r["H"] - r["n_primes"]
        c_div = max(1, comp)
        print(f"{r['p']:>9} {comp:>5} | "
              f"{100*r['fermat_cov_c2']/c_div:>7.2f}% "
              f"{100*r['fermat_cov_c10']/c_div:>7.2f}% "
              f"{100*r['fermat_cov_sqrt']/c_div:>7.2f}% "
              f"{100*r['fermat_cov_tenth']/c_div:>7.2f}% "
              f"{100*r['fermat_cov_half']/c_div:>7.2f}% | "
              f"{r['rough_primes']:>5} {r['rough_omega2']:>5} {r['rough_omega3']:>5} {r['rough_omega4plus']:>5}")

    print("\n[Fermat Residue Classes Surviving Outside A*(m) <= 2s + isqrt(s) on Coprime-to-30 Integers]:")
    for p in [1327, 31397, 370261, 1357201, 2010733, 4652353, 9_999_991]:
        fr = check_fermat_residue_obstructions(p, spf)
        print(f"  p = {p:>9}: gcd(m,30)=1 count = {fr['w30_total']:>4} "
              f"(primes={fr['w30_primes']:>3}, Fermat_sqrt={fr['w30_fermat_sqrt']:>3}, "
              f"nonFermat_comp={fr['w30_nonfermat_comp']:>4}), "
              f"surviving mod24 classes = {fr['n_mod24_classes']}/8, mod60 = {fr['n_mod60_classes']}/16")

    print("\n" + "=" * 98)
    print("PART 4: GLOBAL FALSIFICATION SCAN ACROSS ALL PRIMES <= 10^7")
    print("=" * 98)
    g = scan_all_primes_norm_and_fermat(primes, spf)
    print(f"  Total primes tested (7 <= p <= 10^7): {g['n_total']:,}  (>= 2,000,000: {g['n_ge_2m']:,})")
    print(f"  1. Imaginary norm { '{p + a^2 <= U}' } has ZERO primes: "
          f"{g['zero_norm1_all']:,} / {g['n_total']:,} overall; "
          f"{g['zero_norm1_ge_2m']:,} / {g['n_ge_2m']:,} above 2M "
          f"(first >= 2M: p = {g['first_zero_norm1_ge_2m']})")
    print(f"  2. Multi-norm { '{p + k*a^2 <= U : k in {1,2,3,6}, a >= 2}' } has ZERO primes (>= 2M): "
          f"{g['zero_norm_k1236_ge_2m']:,} / {g['n_ge_2m']:,} "
          f"(first >= 2M: p = {g['first_zero_norm_k1236_ge_2m']})")
    print(f"  3. Real norm { '{a^2 - k*p in (p, U] : 1 <= k <= 16}' } has ZERO primes (>= 2M): "
          f"{g['zero_real_norm16_ge_2m']:,} / {g['n_ge_2m']:,} "
          f"(first >= 2M: p = {g['first_zero_real_norm16_ge_2m']})")
    print(f"  4. Sampled short Legendre sum |sum_{{j=1}}^H (j/p)| / sqrt(p) (>= 2M): "
          f"max = {g['max_leg_over_sqrtp']:.4f} at p = {g['arg_max_leg']}, "
          f"min signed = {g['min_leg_over_sqrtp']:.4f} at p = {g['arg_min_leg']}")

    extra_diagnostics(primes, spf)


if __name__ == "__main__":
    main()

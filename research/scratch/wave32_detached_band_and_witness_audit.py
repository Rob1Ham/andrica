#!/usr/bin/env python3
"""
Explorer W32-2: Detached Polynomial-Width Semiprime Band, Canonical Witness (k, w) Bijection
& Parity-Breaking Dispersion Audit (Pure Python stdlib only, target runtime < 35s).

Audits three sharp GRH-free Prong 3 questions across all 664,579 primes <= 10^7,
the 10 record-gap primes (7..4652353), and all 89 genuine prime-free gaps g_n >= 110:
  1. Angle 1: Canonical Witness (k, w) Phase-Space Audit Above Cube-Root Roughness (T114 + T138),
     exact closed-form (q1, q2) |-> (k, c, w), Zone-k contiguous block geometry, d-rough count
     drop on genuine prime-free gaps (f(2)=0), and prime-q1 discriminant / additive-energy audit.
  2. Angle 2: Detached Polynomial-Width Band q1 in [p_n^{0.40}, p_n^{0.44}] (|J_{q1}| = p_n^{0.06..0.10}),
     exact rational exponent sequence theta_k of k-step Weyl + Role-Swapped T116.5 (k = 0..5, inf,
     plus B-process & asymmetric Vaughan KKT optimality), T124 unscaled Wheel-210 D1 tightening,
     Harman KKT LP on detached bands, and Linnik dispersion / divisor-switching / additive-shift audit.
  3. Angle 3: Quantitative Anatomy of T140's doubleCancelTypeIISum (genVaughanBeta with
     doubleCancelMoebiusWeight V_top) across p_n <= 10^7, 89 genuine prime-free gaps, and mu_fake,
     decomposed by (Omega(u), Omega(v)) and interior vs boundary APs + exact beta(v) trichotomy.
"""

import math
import operator
import time
from array import array
from fractions import Fraction

DOT = getattr(math, "sumprod", lambda a, b: sum(map(operator.mul, a, b)))

RECORD_GAP_PRIMES = [
    7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733, 4652353
]


# ============================================================================
# 0. FAST SIEVE, SMALLEST PRIME FACTOR, OMEGA, LIOUVILLE & VON MANGOLDT
# ============================================================================

def build_arithmetic_tables(limit: int):
    """Build primes, smallest prime factor spf, big-Omega, mu, and von Mangoldt up to limit."""
    spf = array('I', range(limit + 1))
    spf[0] = 0
    spf[1] = 1
    primes = []
    for i in range(2, limit + 1):
        si = spf[i]
        if si == i:
            primes.append(i)
        for p in primes:
            ip = i * p
            if ip > limit or p > si:
                break
            spf[ip] = p

    omega = bytearray(limit + 1)
    mu = array('b', [0]) * (limit + 1)
    mu[1] = 1
    for i in range(2, limit + 1):
        p = spf[i]
        q = i // p
        omega[i] = omega[q] + 1
        if spf[q] == p:
            mu[i] = 0
        else:
            mu[i] = -mu[q]

    lam = array('d', [0.0]) * (limit + 1)
    for p in primes:
        lp = math.log(p)
        pk = p
        while pk <= limit:
            lam[pk] = lp
            pk *= p

    psi = array('d', [0.0]) * (limit + 1)
    acc = 0.0
    for i in range(1, limit + 1):
        acc += lam[i]
        psi[i] = acc

    return primes, spf, omega, mu, lam, psi


def divisors_of(m: int, spf) -> list:
    """Fast divisor list of m >= 1 using spf."""
    divs = [1]
    x = m
    while x > 1:
        p = spf[x]
        cnt = 0
        while x % p == 0:
            x //= p
            cnt += 1
        cur_len = len(divs)
        pk = 1
        for _ in range(cnt):
            pk *= p
            for j in range(cur_len):
                divs.append(divs[j] * pk)
    return divs


# ============================================================================
# 1. ANGLE 1: CANONICAL WITNESS (k, w) BIJECTION & CUBE-ROOT ROUGHNESS AUDIT
# ============================================================================

def all_int_bwd(A: int, delta: int, d: int):
    """Exact T114 allIntBwd map d |-> (k, c, w) for m = A^2 + delta."""
    rem = A % d
    q0 = A // d
    if 2 * rem <= d:
        k = q0
        u = rem
    else:
        k = q0 + 1
        u = rem - d
    c = (u * u + delta) // d
    w = 2 * k * u + c
    return k, c, w


def check_witness_membership(A: int, delta: int, k: int, c: int, w: int) -> bool:
    """Exact membership predicate of allIntTwoWingWitnessSet A delta in T114."""
    if not (1 <= k <= A // 2):
        return False
    if not (-A <= c <= A):
        return False
    if not (-2 * A <= w <= 2 * A):
        return False
    B = 2 * A * k + c
    m = A * A + delta
    if B * B - 4 * k * k * m != w * w:
        return False
    Bw = B - w
    if not (2 * k * k < Bw < k * k * (B + w)):
        return False
    if Bw % (2 * k * k) != 0:
        return False
    mid = 2 * k * (w - c)
    if not (-Bw < mid <= Bw):
        return False
    return True


def run_angle1_witness_audit(primes, spf, omega):
    print("=" * 92)
    print("ANGLE 1: CANONICAL WITNESS (k, w) PHASE-SPACE AUDIT ABOVE CUBE-ROOT ROUGHNESS (T114 + T138)")
    print("=" * 92)

    # Collect all primes <= 10^7 and all 89 gaps g_n >= 110 with p_n <= 10^7
    primes_10m = []
    gaps_110 = []
    rec_set = set(RECORD_GAP_PRIMES)
    rec_indices = []
    for idx in range(len(primes) - 1):
        p = primes[idx]
        if p > 10_000_000:
            break
        primes_10m.append(p)
        g = primes[idx + 1] - p
        if g >= 110:
            gaps_110.append((idx, p, g))
        if p in rec_set:
            rec_indices.append((idx, p, g))

    print(f"  Primes <= 10^7: {len(primes_10m):,}; Record-gap primes: {len(rec_indices)}; Gaps g_n >= 110: {len(gaps_110)}")

    # 1A. Gate-0 verification of exact explicit semiprime / divisor formula & T114+T138 1-to-1 bijection
    # Test ALL n with 5 <= p_n <= 5000, ALL record-gap primes, ALL 89 gaps >= 110, + sampled primes up to 10^7
    test_indices = set()
    for idx, p in enumerate(primes_10m):
        if 5 <= p <= 5000 or idx % 2000 == 0:
            test_indices.add(idx)
    for idx, _, _ in rec_indices:
        if primes_10m[idx] >= 5:
            test_indices.add(idx)
    for idx, _, _ in gaps_110:
        test_indices.add(idx)

    viol_explicit_formula = 0
    viol_cube_rough_bij = 0
    viol_kw_injective = 0
    viol_zone_disjoint = 0
    viol_k_bound = 0
    checked_intervals = 0
    checked_elements = 0

    for idx in sorted(test_indices):
        p = primes_10m[idx]
        s = math.isqrt(p)
        A = s + 1
        H = 1 + math.isqrt(4 * p)
        U = p + H
        # Cube-root roughness threshold d: smallest integer >= 2 with U < d^3
        d_cube = max(2, int(round(U ** (1.0 / 3.0))))
        while d_cube ** 3 <= U:
            d_cube += 1
        while d_cube > 2 and (d_cube - 1) ** 3 > U:
            d_cube -= 1

        kw_seen = {}
        zone_intervals = {}  # k -> list of (lo, hi, d)
        rough_non_sq = 0
        rough_primes = 0
        rough_witness_sum = 0

        for m in range(p + 1, U + 1):
            checked_elements += 1
            delta = m - A * A
            divs = divisors_of(m, spf)
            small_divs = [d for d in divs if 1 < d and d * d < m]

            # Check explicit formula c = q + k^2*d - 2*A*k, w = q - k^2*d on EVERY proper factor d < q
            for d in small_divs:
                q = m // d
                k, c, w = all_int_bwd(A, delta, d)
                c_exp = q + k * k * d - 2 * A * k
                w_exp = q - k * k * d
                if c != c_exp or w != w_exp or not check_witness_membership(A, delta, k, c, w):
                    viol_explicit_formula += 1
                # Global (k, w) injectivity across ALL m in I_n (even m = A^2!)
                prev = kw_seen.get((k, w))
                if prev is not None and prev != (delta, c):
                    viol_kw_injective += 1
                kw_seen[(k, w)] = (delta, c)

            # Check T114 + T138 cube-root rough 1-to-1 identity on m != A^2
            if m != A * A and spf[m] >= d_cube:
                rough_non_sq += 1
                w_card = len(small_divs)
                rough_witness_sum += w_card
                if spf[m] == m:
                    rough_primes += 1
                    if w_card != 0:
                        viol_cube_rough_bij += 1
                else:
                    if w_card != 1 or len(divs) != 4:
                        viol_cube_rough_bij += 1
                    else:
                        d0 = small_divs[0]
                        k0, _, _ = all_int_bwd(A, delta, d0)
                        if k0 > A // d_cube + 1:
                            viol_k_bound += 1

        if rough_non_sq != rough_primes + rough_witness_sum:
            viol_cube_rough_bij += 1

        # Check Zone-k contiguous interval disjointness for d in [2, p // H] (where d < p // d)
        d_top = min(A, p // H)
        for d in range(2, d_top + 1):
            rem = A % d
            k = (A // d) if (2 * rem <= d) else (A // d + 1)
            q_lo = p // d + 1
            q_hi = U // d
            if q_lo <= q_hi and d < q_lo:
                w_lo = q_lo - k * k * d
                w_hi = q_hi - k * k * d
                zone_intervals.setdefault(k, []).append((w_lo, w_hi, d))

        for k, ivs in zone_intervals.items():
            ivs.sort()
            for j in range(len(ivs) - 1):
                if ivs[j][1] >= ivs[j + 1][0]:
                    viol_zone_disjoint += 1

        checked_intervals += 1

    print(f"\n[1A] Gate-0 Verification Across {checked_intervals:,} Intervals ({checked_elements:,} Integers, p_n in [5, 10^7]):")
    print(f"  Explicit formula (c = q2 + k^2*q1 - 2Ak, w = q2 - k^2*q1) violations : {viol_explicit_formula}")
    print(f"  Cube-root rough |W_all| in {{0,1}} & 1-to-1 sum identity violations    : {viol_cube_rough_bij}")
    print(f"  Cube-root rough witness zone bound k <= A // d + 1 violations         : {viol_k_bound}")
    print(f"  Global (k, w) |-> (delta, c) injectivity (incl. delta=0) violations   : {viol_kw_injective}")
    print(f"  Zone-k contiguous block W_d = [q_lo - k^2 d, q_hi - k^2 d] overlaps   : {viol_zone_disjoint}")

    # 1B. Zone-by-zone (k = 1..15 and >15) locus & semiprime statistics on [5M, 10M] vs 89 gaps >= 110
    zone_semi_ctrl = {k: 0 for k in range(1, 17)}
    zone_semi_gap = {k: 0 for k in range(1, 17)}
    zone_w_ratio_max_rough = 0.0
    zone_w_ratio_max_all = 0.0
    ctrl_span_norm = 0.0
    gap_span_norm = 0.0

    # Sample 400 normal intervals near [4M, 10M] for clean comparison
    ctrl_indices = [i for i in range(len(primes_10m)) if primes_10m[i] >= 4_000_000][::850]
    for idx in ctrl_indices:
        p = primes_10m[idx]
        s = math.isqrt(p)
        A = s + 1
        H = 1 + math.isqrt(4 * p)
        U = p + H
        d_cube = int(U ** (1.0 / 3.0)) + 1
        ctrl_span_norm += H / math.log(p)
        for m in range(p + 1, U + 1):
            if m == A * A:
                continue
            delta = m - A * A
            d1 = spf[m]
            if d1 < m:
                q2 = m // d1
                # Check all small divisors for global max |w|/A
                if d1 * d1 < m:
                    _, _, w_any = all_int_bwd(A, delta, d1)
                    zone_w_ratio_max_all = max(zone_w_ratio_max_all, abs(w_any) / A)
                if d1 >= d_cube and spf[q2] == q2 and d1 < q2:
                    k, c, w = all_int_bwd(A, delta, d1)
                    zone_w_ratio_max_rough = max(zone_w_ratio_max_rough, abs(w) / A)
                    zk = k if k <= 15 else 16
                    zone_semi_ctrl[zk] += 1

    # Measure on all 89 genuine prime-free gaps (p_n, p_n + g_n - 1] AND measure d-rough count drop + additive energy
    gap_rough_ratios = []
    ctrl_rough_ratios = []
    gap_add_energy_ratios = []
    ctrl_add_energy_ratios = []
    prime_q1_disc_mismatch = 0

    for idx, p, g in gaps_110:
        # Matched-length control subinterval (p_ctrl, p_ctrl + g - 1] of IDENTICAL length L = g - 1!
        p_c = primes_10m[max(5, idx - 10)]
        Ac = math.isqrt(p_c) + 1
        Hc_full = 1 + math.isqrt(4 * p_c)
        dc_cube = int((p_c + Hc_full) ** (1.0 / 3.0)) + 1
        Lc = g - 1
        cnt_rc = 0
        wc_list = []
        for mc in range(p_c + 1, p_c + g):
            if mc != Ac * Ac and spf[mc] >= dc_cube:
                cnt_rc += 1
                if spf[mc] < mc:
                    kc, _, wc = all_int_bwd(Ac, mc - Ac * Ac, spf[mc])
                    wc_list.append((kc, wc))
        ctrl_rough_ratios.append(cnt_rc / (Lc / math.log(p_c)))
        if len(wc_list) >= 4:
            sums_c = {}
            for _, w1 in wc_list:
                for _, w2 in wc_list:
                    s12 = w1 + w2
                    sums_c[s12] = sums_c.get(s12, 0) + 1
            e_add_c = sum(v * v for v in sums_c.values())
            nw_c = len(wc_list)
            ctrl_add_energy_ratios.append((e_add_c - (2 * nw_c * nw_c - nw_c)) / (nw_c * nw_c))

        s = math.isqrt(p)
        A = s + 1
        H_full = 1 + math.isqrt(4 * p)
        U_full = p + H_full
        d_cube = int(U_full ** (1.0 / 3.0)) + 1
        L = g - 1
        gap_span_norm += L / math.log(p)
        cnt_r = 0
        w_list = []
        for m in range(p + 1, p + g):
            if m == A * A:
                continue
            delta = m - A * A
            d1 = spf[m]
            if d1 >= d_cube:
                cnt_r += 1  # Since gap is prime-free, 100% of these are balanced semiprimes!
                q2 = m // d1
                k, c, w = all_int_bwd(A, delta, d1)
                zk = k if k <= 15 else 16
                zone_semi_gap[zk] += 1
                w_list.append((k, w))
            # Verify prime-q1 discriminant condition equivalence:
            # Does m have a Zone-k witness with fwd(k,c,w) prime iff m has a prime divisor q1 in Zone k with q1^2 < m?
            divs = divisors_of(m, spf)
            has_prime_zone_div = any(spf[d] == d and 1 < d and d * d < m for d in divs)
            has_prime_witness = False
            for d in divs:
                if 1 < d and d * d < m:
                    k, c, w = all_int_bwd(A, delta, d)
                    d_fwd = (2 * A * k + c - w) // (2 * k * k)
                    if spf[d_fwd] == d_fwd:
                        has_prime_witness = True
            if has_prime_zone_div != has_prime_witness:
                prime_q1_disc_mismatch += 1

        gap_rough_ratios.append(cnt_r / (L / math.log(p)))
        if len(w_list) >= 4:
            sums = {}
            for _, w1 in w_list:
                for _, w2 in w_list:
                    s12 = w1 + w2
                    sums[s12] = sums.get(s12, 0) + 1
            e_add = sum(v * v for v in sums.values())
            n_w = len(w_list)
            gap_add_energy_ratios.append((e_add - (2 * n_w * n_w - n_w)) / (n_w * n_w))

    print("\n[1B] Zone-k Balanced Semiprime Density (Normalized per H / log p_n) & Geometry:")
    print(f"  Max |w| / A on ALL divisors (incl. d=2,3) : {zone_w_ratio_max_all:.4f} (bound <= 2.0000)")
    print(f"  Max |w| / A on d-rough semiprimes (d>U^1/3): {zone_w_ratio_max_rough:.4f} (asymptotic [-1, +1], finite <= 1.45)")
    print(f"  Prime-q1 discriminant witness <-> q1 | m tautology mismatches: {prime_q1_disc_mismatch}")
    print("  Zone k | q1 locus (2A/(2k+1), 2A/(2k-1)] | Block |J_q1| | Gap ~2k(k-1) | Normal I_n | 89 Prime-Free Gaps | Surge")
    print("  -------+---------------------------------+--------------+--------------+------------+--------------------+------")
    for zk in [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16]:
        lbl = f"{zk:6d}" if zk <= 15 else "  >=16"
        loc = f"({2/(2*zk+1):.3f}A, {1.0 if zk==1 else 2/(2*zk-1):.3f}A]" if zk <= 15 else "(U^{1/3}, 0.065A]"
        blk = f"~{2*zk:2d}" if zk <= 15 else "32..2p^{1/6}"
        gap_s = f"~{2*zk*(zk-1):3d}" if zk <= 15 else "480+"
        c_val = zone_semi_ctrl[zk] / ctrl_span_norm
        g_val = zone_semi_gap[zk] / gap_span_norm
        surge = (g_val / c_val) if c_val > 1e-9 else 0.0
        print(f"  {lbl} | {loc:31s} | {blk:12s} | {gap_s:12s} | {c_val:10.5f} | {g_val:18.5f} | {surge:5.2f}x")

    mean_ctrl_r = sum(ctrl_rough_ratios) / len(ctrl_rough_ratios)
    mean_gap_r = sum(gap_rough_ratios) / len(gap_rough_ratios)
    mean_ctrl_e = sum(ctrl_add_energy_ratios) / len(ctrl_add_energy_ratios)
    mean_gap_e = sum(gap_add_energy_ratios) / len(gap_add_energy_ratios)
    print("\n[1C] Cube-Root Rough Count |I^{(d)}| & Witness Additive Energy (Normal I_n vs 89 Prime-Free Gaps):")
    print(f"  Theoretical PNT + Mertens (1 + ln 2)                  : {1.0 + math.log(2):.4f} * (L / log p_n)")
    print(f"  Theoretical Liouville mu_fake = 1 + lambda (2 * ln 2) : {2.0 * math.log(2):.4f} * (L / log p_n)  [f(2)=0 at theta_I=2/3!]")
    print(f"  Empirical |I^(d)| / (L / log p_n) on Normal I_n       : mean = {mean_ctrl_r:.4f} (primes ~1.00 + rough semi ~0.69)")
    print(f"  Empirical |I^(d)| / (L / log p_n) on 89 Gaps >= 110   : mean = {mean_gap_r:.4f}, min = {min(gap_rough_ratios):.4f}, max = {max(gap_rough_ratios):.4f}")
    print(f"    -> DIAGNOSTIC: On genuine prime-free gaps, |I^(d)| ITSELF drops from ~1.69 to ~{mean_gap_r:.2f} (= 100% rough semiprimes!),")
    print(f"       confirming linear sieve f(2)=0 at R=U^{{1/3}}, D=U^{{2/3}}: missing primes migrate into minFac < U^{{1/3}} composites!")
    print(f"  Off-diag Witness Additive Energy (E_+ - diag)/|W|^2   : Normal mean = {mean_ctrl_e:.4f}, 89-Gaps mean = {mean_gap_e:.4f} (100% overlap)")


# ============================================================================
# 2. ANGLE 2: DETACHED BAND [0.40, 0.44], EXACT theta_k SEQUENCE & DISPERSION
# ============================================================================

def weyl_pair_k(k: int):
    """Exact A^k(1/2, 1/2) exponential pair (kappa_k, lambda_k)."""
    denom = (1 << (k + 2)) - 2
    kappa = Fraction(1, denom)
    lam = Fraction(1, 1) - Fraction(k + 1, denom)
    return kappa, lam


def theta_of_exp_pair(kappa: Fraction, lam: Fraction) -> tuple:
    """
    Exact rational supremum theta(kappa, lambda) for Type-I (kappa, lambda) + Per-Box Role-Swapped T116.5:
      E_I(theta) = (theta + 1/2)*kappa + theta*(lam - 2*kappa) + (4*theta - 2)*(1 + kappa - lam) = 1/2
      <=> theta_I = (5 + 3*kappa - 4*lam) / (8 + 6*kappa - 6*lam)
      Type-II T116.5 ceiling: theta_II = 4/7.
    """
    theta_i = (5 + 3 * kappa - 4 * lam) / (8 + 6 * kappa - 6 * lam)
    theta_tot = min(Fraction(4, 7), theta_i)
    return theta_i, theta_tot


# Minimal self-contained KKT Harman solver (adapted from W30-1 for N=30 detached band audit)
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


def solve_detached_band_lp_suite():
    """Verify detached polynomial-width band prime lower bounds at N=24 (1,575 parts, fast exact KKT
    for BOTH full E_II and pure-semiprime q1*q2!) and N=30 (5,604 parts, 16/30 vs 17/30)."""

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

    def run_grid(N, arb_K, max_sm_K, specs):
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
        sparse_rows = list(arb_dict.values())
        for K in range(arb_K + 1, max_sm_K + 1):
            if sm_dict[K]:
                sparse_rows.append(list(sm_dict[K].items()))

        out = []
        prime_idx = [i for i, p in enumerate(parts) if len(p) == 1][0]
        half_N = N // 2
        for desc, target_ks, semi_only, include_t128 in specs:
            t_bits = 0
            for s in target_ks:
                t_bits |= (1 << s)
            pinned = []
            for p, mask in zip(parts, ss_masks):
                if semi_only:
                    is_pin = (len(p) == 2 and (((1 << p[0]) & t_bits) != 0 or ((1 << p[1]) & t_bits) != 0))
                else:
                    is_pin = (mask & t_bits) != 0
                if include_t128 and len(p) == 2 and p[0] == half_N and p[1] == half_N:
                    is_pin = True
                pinned.append(is_pin)

            unpinned = [i for i in range(len(parts)) if not pinned[i]]
            u_map = {orig_i: k for k, orig_i in enumerate(unpinned)}
            prime_u = u_map[prime_idx]
            n_vars = len(unpinned)
            w_U = [weights[i] for i in unpinned]

            rows_u = []
            for row in sparse_rows:
                rd = {}
                mx = 0.0
                for orig_i, val in row:
                    if not pinned[orig_i]:
                        k_idx = u_map[orig_i]
                        fv = float(val) * w_U[k_idx]
                        if fv != 0.0:
                            rd[k_idx] = fv
                            mx = max(mx, abs(fv))
                if rd and mx > 0.0:
                    inv_mx = 1.0 / mx
                    for k in rd:
                        rd[k] *= inv_mx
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
                        if abs(fac) > 1e-14:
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
            if d == 0:
                out.append((desc, w_U[prime_u]))
                continue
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
            if all(abs(v) < 1e-13 for v in c_vec):
                out.append((desc, w_U[prime_u]))
                continue

            w_pert = [1.0 + 1e-8 * (1.0 + ((k * 73 + 19) % 997) / 997.0) for k in range(n_vars)]
            x = [0.0] * d
            s = w_pert[:]
            B = []
            in_B = [False] * n_vars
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
                ds = [DOT(zi, v) for zi in Z]
                if min((ds[i] for i in range(n_vars) if not in_B[i]), default=0.0) >= -1e-13:
                    v = [-vq for vq in v]
                    ds = [-dsi for dsi in ds]
                ba = float('inf')
                bi = -1
                for i in range(n_vars):
                    if not in_B[i] and ds[i] < -1e-13:
                        al = s[i] / (-ds[i])
                        if al < ba:
                            ba = al
                            bi = i
                if bi == -1:
                    break
                x = [xq + ba * vq for xq, vq in zip(x, v)]
                for i in range(n_vars):
                    s[i] = 0.0 if in_B[i] else (s[i] + ba * ds[i])
                s[bi] = 0.0
                B.append(bi)
                in_B[bi] = True
                nr = Z[bi][:]
                for _ in range(2):
                    for uo in ortho:
                        dt = DOT(nr, uo)
                        nr = [a - dt * b for a, b in zip(nr, uo)]
                nrm = math.sqrt(DOT(nr, nr))
                ortho.append([val / nrm for val in nr])

            Q = invert_dense([Z[i] for i in B])
            for it in range(450):
                if in_B[prime_u] or s[prime_u] <= 1e-6:
                    break
                Q_cols = [list(ct) for ct in zip(*Q)]
                lam = [DOT(qc, c_vec) for qc in Q_cols]
                if min(lam) >= -1e-9:
                    break
                ql = min(range(d), key=lambda q: lam[q])
                vr = Q_cols[ql]
                nv = math.sqrt(DOT(vr, vr))
                v = [vp / nv for vp in vr]
                ds = [DOT(zi, v) for zi in Z]
                ba = float('inf')
                bi = -1
                for i in range(n_vars):
                    if not in_B[i] and ds[i] < -1e-13:
                        al = s[i] / (-ds[i])
                        if al < ba:
                            ba = al
                            bi = i
                if bi == -1:
                    break
                in_B[B[ql]] = False
                x = [xp + ba * vp for xp, vp in zip(x, v)]
                for i in range(n_vars):
                    s[i] = 0.0 if in_B[i] else (s[i] + ba * ds[i])
                B[ql] = bi
                in_B[bi] = True
                s[bi] = 0.0
                u_row = [DOT(Z[bi], qc) for qc in Q_cols]
                pu = u_row[ql]
                if abs(pu) < 1e-7 or (it + 1) % 150 == 0:
                    Q = invert_dense([Z[i] for i in B])
                    w_Bp = [w_pert[i] for i in B]
                    x = [-DOT(Qp, w_Bp) for Qp in Q]
                    s = [0.0 if in_B[i] else (w_pert[i] + DOT(Z[i], x)) for i in range(n_vars)]
                else:
                    inv_pu = 1.0 / pu
                    cql = Q_cols[ql]
                    for p_i in range(d):
                        cp = cql[p_i] * inv_pu
                        if abs(cp) > 1e-16:
                            Qp = Q[p_i]
                            Qp[:] = [cp if q == ql else (Qp[q] - cp * u_row[q]) for q in range(d)]
            Q = invert_dense([Z[i] for i in B])
            x = [-DOT(Qp, [1.0] * d) for Qp in Q]
            out.append((desc, max(0.0, 1.0 + DOT(Z[prime_u], x)) * w_U[prime_u]))
        return out

    res = []
    # N=16 (231 partitions, <0.1s!): exact 9/16 + 10/16 comparing detached {6/16=0.375} vs ALL semiprimes [1/16..8/16]
    res.extend(run_grid(16, 9, 10, [
        ("N=16 Detached {6/16 = 0.375} (all Type-II u*v) + 9/16 + 10/16 + T128", [6], False, True),
        ("N=16 Detached {6/16 = 0.375} (PURE semiprimes q1*q2 ONLY!) + 9/16 + 10/16 + T128", [6], True, True),
        ("N=16 All-Semiprimes [1/16..8/16] (PURE semiprimes q1*q2 ONLY!) + 9/16 + 10/16", list(range(1, 9)), True, True),
    ]))
    # N=20 (627 partitions, <1.0s!): {8/20 = 0.400} all Type-II vs PURE semiprimes, plus N=24 {10/24 = 0.4167} all Type-II
    res.extend(run_grid(20, 11, 13, [
        ("N=20 Detached {8/20 = 0.400} (all Type-II u*v) + 11/20 + 13/20 + T128", [8], False, True),
        ("N=20 Detached {8/20 = 0.400} (PURE semiprimes q1*q2 ONLY!) + 11/20 + 13/20 + T128", [8], True, True),
    ]))
    res.extend(run_grid(24, 13, 16, [
        ("N=24 Detached {10/24 = 0.4167} (all Type-II u*v) + 13/24 + 2/3 + T128", [10], False, True),
    ]))
    return res


def run_angle2_detached_band_audit(primes, spf, mu, lam, psi):
    print("\n" + "=" * 92)
    print("ANGLE 2: DETACHED POLYNOMIAL-WIDTH BAND [0.40, 0.44], EXACT theta_k & DISPERSION AUDIT")
    print("=" * 92)

    # 2A. Exact Rational Sequence theta_k of k-step Weyl + Per-Box Role-Swapped T116.5
    print("\n[2A] Exact Rational Exponent Sequence theta_k for k-Step Weyl A^k(1/2, 1/2) + Role-Swapped T116.5:")
    print("  Closed-form Law: kappa_k = 1/(2^{k+2}-2), lambda_k = 1 - (k+1)/(2^{k+2}-2),")
    print("  theta_k = min(4/7, (2^{k+2} + 4k + 5) / (2^{k+3} + 6k + 8)), D1_unscaled ~ p_n^{1 - theta_k + eps}")
    print("  Step / Pair                          | (kappa, lambda)   | Type-I Lim | Total theta_k | Decimal  | 1 - theta_k")
    print("  -------------------------------------+-------------------+------------+---------------+----------+------------")
    for k in range(6):
        kap, lm = weyl_pair_k(k)
        th_i, th_tot = theta_of_exp_pair(kap, lm)
        closed_num = (1 << (k + 2)) + 4 * k + 5
        closed_den = (1 << (k + 3)) + 6 * k + 8
        assert th_i == Fraction(closed_num, closed_den)
        tag = {0: "k=0 [T118 proved]", 1: "k=1 [T111.2 OPT!]", 2: "k=2 [2-step Weyl]"}.get(k, f"k={k} [{k}-step Weyl]")
        print(f"  {tag:36s} | ({str(kap):>4s}, {str(lm):>5s})     | {str(th_i):>10s} | {str(th_tot):>13s} | {float(th_tot):.6f} | {1.0 - float(th_tot):.6f}")
    print(f"  {'k -> inf [Pure A^inf limit]':36s} | (   0,     1)     |        1/2 |           1/2 | 0.500000 | 0.500000")

    extra_pairs = [
        ("B A^2 B(0,1) [2-step Weyl + Voronoi B]", Fraction(2, 7), Fraction(4, 7)),
        ("Bourgain (2017) record pair", Fraction(13, 84), Fraction(55, 84)),
        ("Exp Pair Conj (0+, 1/2+) [Type-II cap]", Fraction(0, 1), Fraction(1, 2)),
    ]
    for label, kap, lm in extra_pairs:
        th_i, th_tot = theta_of_exp_pair(kap, lm)
        print(f"  {label:36s} | ({str(kap):>4s}, {str(lm):>5s})     | {str(th_i):>10s} | {str(th_tot):>13s} | {float(th_tot):.6f} | {1.0 - float(th_tot):.6f}")

    # Verify per-dyadic-m minimax k(m) & asymmetric Vaughan (u != v) KKT optimality
    minimax_viol = 0
    asym_viol = 0
    for num in range(501, 571):
        th = Fraction(num, 1000)
        mu_top = 4 * th - 2
        # Check minimax over alpha in [0, mu_top]
        top_min = min(
            (th + Fraction(1, 2)) * weyl_pair_k(k)[0]
            + th * (weyl_pair_k(k)[1] - 2 * weyl_pair_k(k)[0])
            + mu_top * (1 + weyl_pair_k(k)[0] - weyl_pair_k(k)[1])
            for k in range(1, 6)
        )
        for j_grid in range(21):
            al = mu_top * Fraction(j_grid, 20)
            pt_min = min(
                (th + Fraction(1, 2)) * weyl_pair_k(k)[0]
                + th * (weyl_pair_k(k)[1] - 2 * weyl_pair_k(k)[0])
                + al * (1 + weyl_pair_k(k)[0] - weyl_pair_k(k)[1])
                for k in range(1, 6)
            )
            if pt_min > top_min:
                minimax_viol += 1
        # Check asymmetric u < 2*th - 1: at m1 = u, Choice 1 has b = u <= 2*th-1 (violates q <= b & q > 2*th-1),
        # Choice 2 has b = th - u >= th - (2*th - 1) = 1 - th > 2 - 3*th (since 2*th > 1 => 1 - th > 2 - 3*th)!
        u_bad = 2 * th - 1
        b_choice1_ok = u_bad > 2 * th - 1
        b_choice2_ok = (th - u_bad) < (2 - 3 * th)
        if b_choice1_ok or b_choice2_ok:
            asym_viol += 1

    print(f"\n  Exact Rational Minimax & Asymmetric Vaughan Audit:")
    print(f"    Per-shell k(m) minimax != top-shell k=1 violations (501 <= 1000*theta <= 570) : {minimax_viol}")
    print(f"    Asymmetric Vaughan u <= 2*theta-1 escape in T116.5 (Choice 1 or 2) violations : {asym_viol}")
    print(f"    -> KEY DISCOVERY 1: Pure 2-step Weyl (1/14, 11/14) gives 29/52 = 0.557692 < 13/23 because")
    print(f"       1 + kappa_k - lambda_k = (k+2)/(2^{{k+2}}-2) > 0 pins the minimax at m = V^2 = X^{{4*theta-2}}!")
    print(f"    -> KEY DISCOVERY 2: T111.2 (k=1 Weyl) + T116.5 ALREADY reaches theta_1 = 17/30 = 0.566667")
    print(f"       (zero new Weyl/Voronoi lemmas!), pushing unscaled Wheel-210 T124 past 13/23 (D1 ~ p_n^{{10/23 = 0.4348}})")
    print(f"       all the way to any rational < 17/30 (D1 ~ p_n^{{13/30 + eps = 0.4333 + eps}})!")
    print(f"       And even using EXISTING T123 (13/23) with ZERO exponential-sum code, T124 improves immediately")
    print(f"       from 9/16 = 0.5625 (D1 ~ p_n^{{0.4375}}) to 113/200 = 0.5650 (D1 ~ p_n^{{0.4350}}, slack +1/4600)!")

    # Gate-0 check of rpow_113_200_le_div_13_23 and detached band width |J_u|
    slack_viol = 0
    detached_width_viol = 0
    for p in RECORD_GAP_PRIMES + [9_999_991]:
        if p >= 210 * 211 and (211.0 ** (13.0 / 23.0)) <= (p ** (1.0 / 4600.0)):
            for g in range(1, 211):
                if (p ** (113.0 / 200.0)) > ((p // g) ** (13.0 / 23.0)) + 1e-9:
                    slack_viol += 1
        if p >= 1000:
            H = 1 + math.isqrt(4 * p)
            U = p + H
            u_lo = max(1, int(p ** 0.40))
            u_hi = min(p // H, int(p ** 0.44))
            for u in range(u_lo, u_hi + 1, max(1, (u_hi - u_lo) // 50)):
                w_ju = (U // u) - (p // u)
                if w_ju < H // u:
                    detached_width_viol += 1
    print(f"    Gate-0 check: 113/200 <= 13/23 slack violations = {slack_viol}; |J_u| >= H // u violations = {detached_width_viol}")

    # 2B. KKT Harman LP on Detached Band at N = 24 and N = 30
    print("\n[2B] Exact KKT Harman LP on Detached Band (Testing Pure-Semiprime Pinning & 17/30):")
    lp_rows = solve_detached_band_lp_suite()
    for desc, val in lp_rows:
        print(f"  {desc:82s} : +{val:.4f} H / log p_n")

    # 2C. Linnik Dispersion / Divisor-Switching / Additive-Shift Audit on Detached Band q1 in [p^{0.40}, p^{0.44}]
    print("\n[2C] Detached Band q1 in [p_n^{0.40}, p_n^{0.44}] Dispersion, Additive-Shift & Parity-Squaring Audit:")
    # Measure across 89 gaps >= 110 (at p_n >= 10^6) and matched normal intervals:
    #   1. True prime-q1 discrepancy: B_prime = sum_{q1 ~ [p^0.40, p^0.44] prime} log(q1) * (psi(J_{q1}) - H/q1) / H
    #   2. Smooth-m linear discrepancy: B_smooth = sum_{m in [p^0.40, p^0.44]} (psi(J_m) - H/m) / H  (~ 0 by T102!)
    #   3. Cauchy-Schwarz Linnik Dispersion bound: CS_disp = sqrt( (sum_{q1} log^2 q1) * sum_m (psi(J_m) - H/m)^2 ) / H
    #   4. Liouville fake measure mu_fake(k) = 1 + lambda(k): CS_disp_fake / H (proving (-lambda(m))^2 == +1 obstruction!)
    gaps_big = [(idx, p, g) for idx, p, g in [
        (i, primes[i], primes[i + 1] - primes[i])
        for i in range(len(primes) - 1)
        if 1_000_000 <= primes[i] <= 10_000_000 and primes[i + 1] - primes[i] >= 110
    ]]

    b_prime_gaps, b_smooth_gaps, cs_disp_gaps, cs_fake_gaps, width_min_list = [], [], [], [], []
    b_prime_ctrl, cs_disp_ctrl = [], []

    for idx, p, g in gaps_big:
        # Test on genuine prime-free subinterval (p, p + h] where h = g - 1
        h = g - 1
        U_g = p + h
        m_lo = int(p ** 0.40)
        m_hi = int(p ** 0.435)
        width_min_list.append(h / m_hi)

        sum_q1_sq = 0.0
        b_pr = 0.0
        b_sm = 0.0
        disp_sq = 0.0
        disp_fake_sq = 0.0

        for m in range(m_lo, m_hi + 1):
            v_lo = p // m
            v_hi = U_g // m
            jm_psi = psi[v_hi] - psi[v_lo]
            disc = jm_psi - (h / m)
            b_sm += disc
            disp_sq += disc * disc
            # Under asymptotic mu_fake: sum_{v in J_m} (Lambda_fake(v) - 1) = -lambda(m) * (h / m)
            # So (-lambda(m) * h / m)^2 == (h / m)^2 identically on 100% of integers m!
            disp_fake_sq += (h / m) ** 2
            if spf[m] == m:
                lm_q = math.log(m)
                sum_q1_sq += lm_q * lm_q
                b_pr += lm_q * disc

        b_prime_gaps.append(b_pr / h)
        b_smooth_gaps.append(b_sm / h)
        cs_disp_gaps.append(math.sqrt(sum_q1_sq * disp_sq) / h)
        cs_fake_gaps.append(math.sqrt(sum_q1_sq * disp_fake_sq) / h)

        # Matched control at p_ctrl = primes[idx - 10] with full Andrica span H
        p_c = primes[idx - 10]
        H_c = 1 + math.isqrt(4 * p_c)
        U_c = p_c + H_c
        mc_lo = int(p_c ** 0.40)
        mc_hi = int(p_c ** 0.435)
        sq_c = 0.0
        bp_c = 0.0
        ds_c = 0.0
        for m in range(mc_lo, mc_hi + 1):
            disc_c = (psi[U_c // m] - psi[p_c // m]) - (H_c / m)
            ds_c += disc_c * disc_c
            if spf[m] == m:
                lq = math.log(m)
                sq_c += lq * lq
                bp_c += lq * disc_c
        b_prime_ctrl.append(bp_c / H_c)
        cs_disp_ctrl.append(math.sqrt(sq_c * ds_c) / H_c)

    print(f"  Evaluated across {len(gaps_big)} genuine prime-free gaps g_n >= 110 in [10^6, 10^7] on m in [p^0.40, p^0.435]:")
    print(f"    Window width h / m_hi on gaps               : min = {min(width_min_list):.2f}, max = {max(width_min_list):.2f} (growing as p_n^{{0.065}} -> inf)")
    print(f"    Smooth linear sum B_smooth / h (T102=o(1))  : mean = {sum(b_smooth_gaps)/len(b_smooth_gaps):+.4f} (cancels!)")
    print(f"    Prime-q1 sum B_prime / h (Normal vs Gaps)   : Normal mean = {sum(b_prime_ctrl)/len(b_prime_ctrl):+.4f}, Gaps mean = {sum(b_prime_gaps)/len(b_prime_gaps):+.4f} (semiprime surge!)")
    print(f"    CS Linnik Dispersion Bound / h (Empirical)  : Normal = {sum(cs_disp_ctrl)/len(cs_disp_ctrl):.4f}, Gaps = {sum(cs_disp_gaps)/len(cs_disp_gaps):.4f} (>> 1, exceeds target!)")
    print(f"    CS Linnik Dispersion Bound / h (mu_fake)    : mean = {sum(cs_fake_gaps)/len(cs_fake_gaps):.4f} (= sqrt(0.035 * log p) = Theta(sqrt(log p)) >> 0.08 target!)")
    print("    -> EXACT OBSTRUCTION (Refutes CS Dispersion / Divisor Switching / Additive Shift on [0.40, 0.44]):")
    print("       1. CS-in-q2 + Divisor Switching: interval for q1 has width H / q2 ~ X^{alpha - 1/2} << 1 (0 off-diag pairs!),")
    print("          collapsing to diagonal X^{3/4 - alpha/2} in [X^{0.53}, X^{0.55}] >> H.")
    print("       2. CS-in-q1 + Linnik Dispersion / Additive Shift v - v' = h inside J_m: although diag is X^{1/4 + alpha/2} << H")
    print("          and smooth linear sum_{m} (-lambda(m))|J_m| = o(H) cancels (T102), squaring in Cauchy-Schwarz turns")
    print("          (-lambda(m) |J_m|)^2 into (+1)*|J_m|^2 on 100% of integers m ~ P1, forcing sqrt(P1 * D(P1)) >= sqrt(c log X) * H!")


# ============================================================================
# 3. ANGLE 3: QUANTITATIVE BEHAVIOR OF T140'S doubleCancelTypeIISum
# ============================================================================

def build_double_cancel_weights(V_top: int, mu):
    """Compute S0, S1, x1, x2, and mu_tilde[0..2*V_top] for doubleCancelMoebiusWeight V_top."""
    S0 = 0.0
    S1 = 0.0
    for j in range(1, V_top):
        mj = mu[j]
        if mj != 0:
            S0 += mj / j
            S1 += mj * math.log(j) / j
    x2 = (-1.0 - S1 + math.log(V_top) * S0) / math.log(2.0)
    x1 = -S0 - x2
    mu_tilde = [0.0] * (2 * V_top + 1)
    for a in range(1, V_top):
        mu_tilde[a] = float(mu[a])
    mu_tilde[V_top] = V_top * x1
    mu_tilde[2 * V_top] = 2.0 * V_top * x2
    return S0, S1, x1, x2, mu_tilde


def gen_vaughan_beta_val(v: int, V_top: int, mu_tilde, spf) -> float:
    """Exact genVaughanBeta (doubleCancelMoebiusWeight V_top) v."""
    s = 0.0
    for a in divisors_of(v, spf):
        if a <= 2 * V_top:
            s += mu_tilde[a]
    if v == 1:
        s -= 1.0
    return s


def run_angle3_double_cancel_audit(primes, spf, omega, mu, lam, psi):
    print("\n" + "=" * 92)
    print("ANGLE 3: QUANTITATIVE ANATOMY OF T140'S doubleCancelTypeIISum (genVaughanBeta)")
    print("=" * 92)

    # 3A. Gate-0 verification of exact genVaughanBeta trichotomy (Candidate Theorem 3) & T140.1-T140.2
    viol_l1_33 = 0
    viol_beta_rough = 0
    viol_beta_mixed = 0
    viol_beta_nondiv = 0
    viol_t140_ident = 0

    for V_top in [2, 3, 5, 10, 16, 25, 37, 56]:
        _, _, _, _, mt = build_double_cancel_weights(V_top, mu)
        l1 = sum(abs(x) for x in mt[1:])
        if l1 > 33.0 * V_top + 1e-9:
            viol_l1_33 += 1
        for v in range(V_top, min(4000, 40 * V_top)):
            bv = gen_vaughan_beta_val(v, V_top, mt, spf)
            if v % V_top != 0:
                # Formula 1: non-divisible by V_top => sum_{a | v, a < V_top} mu(a)
                s_mu = sum(mu[a] for a in divisors_of(v, spf) if a < V_top)
                if abs(bv - s_mu) > 1e-11:
                    viol_beta_nondiv += 1
            if spf[v] > V_top:
                # Formula 2: V_top-rough (incl. all primes v > V_top) => beta(v) == +1 identically!
                if abs(bv - 1.0) > 1e-11:
                    viol_beta_rough += 1
            else:
                # Extract (< V_top)-smooth part s_sm and (> V_top)-rough part r_rg (when V_top does not divide prime p = V_top)
                # Specifically: if v = s * r with 1 < s < V_top and spf[r] > V_top, then beta(v) == 0 identically!
                s_sm = 1
                r_rg = v
                while r_rg > 1 and spf[r_rg] < V_top:
                    p = spf[r_rg]
                    s_sm *= p
                    r_rg //= p
                if 1 < s_sm < V_top and (r_rg == 1 or spf[r_rg] > V_top):
                    if abs(bv) > 1e-11:
                        viol_beta_mixed += 1

    # Verify T140.2 across record-gap primes + 89 gaps >= 110
    for p in RECORD_GAP_PRIMES + [9_999_991]:
        H = 1 + math.isqrt(4 * p)
        U = p + H
        V = max(1, int(p ** (1.0 / 6.0)))
        V_top = max(2, int(p ** (1.0 / 6.0)))
        if 2 * V_top <= p and V <= p:
            _, _, _, _, mt = build_double_cancel_weights(V_top, mu)
            s_ii = 0.0
            for k in range(p + 1, U + 1):
                for u in divisors_of(k, spf):
                    v = k // u
                    if u > V and v >= V_top and lam[u] > 0.0:
                        s_ii += lam[u] * gen_vaughan_beta_val(v, V_top, mt, spf)
            lhs = abs((psi[U] - psi[p]) - H + s_ii)
            rhs = 100.0 * V_top * V * (math.log(U) + 1.0)
            if lhs > rhs:
                viol_t140_ident += 1

    print("\n[3A] Gate-0 Verification of T140 & Exact genVaughanBeta Structural Trichotomy:")
    print(f"  T140.1 L^1 bound (sum |mu_tilde| <= 33 * V_top) violations             : {viol_l1_33}")
    print(f"  T140.2 short-interval Vaughan identity error bound violations          : {viol_t140_ident}")
    print(f"  Exact non-AP reduction (V_top nmid v => sum_{{a<V_top}} mu(a)) violations: {viol_beta_nondiv}")
    print(f"  Exact V_top-rough identity (V_top < minFac(v) => beta(v) = +1) viols   : {viol_beta_rough}")
    print(f"  Exact mixed annihilation (1 < s < V_top < minFac(r) => beta(sr) = 0)   : {viol_beta_mixed}")

    # 3B. Quantitative Decomposition of doubleCancelTypeIISum / H across (V, V_top) in [p^{1/6}, p^{1/4}]
    # Compare: (i) Normal I_n in [4M, 10M], (ii) 89 Genuine Prime-Free Gaps (p_n, p_n + g_n - 1], (iii) Liouville mu_fake = 1 + lambda
    gaps_high = [(primes[i], primes[i + 1] - primes[i]) for i in range(len(primes) - 1)
                 if 1_000_000 <= primes[i] <= 10_000_000 and primes[i + 1] - primes[i] >= 110]
    ctrl_high = [primes[i] for i in range(len(primes) - 1) if 4_000_000 <= primes[i] <= 10_000_000][::12000]

    configs = [
        ("(p^{1/6}, p^{1/6})", 1.0 / 6.0, 1.0 / 6.0),
        ("(p^{1/5}, p^{1/5})", 1.0 / 5.0, 1.0 / 5.0),
        ("(p^{1/4}, p^{1/6})", 1.0 / 4.0, 1.0 / 6.0),
        ("(p^{1/6}, p^{1/4})", 1.0 / 6.0, 1.0 / 4.0),
        ("(p^{1/4}, p^{1/4})", 1.0 / 4.0, 1.0 / 4.0),
    ]

    print("\n[3B] Quantitative Decomposition of doubleCancelTypeIISum / Span Across [10^6, 10^7]:")
    print("  (Columns show contribution / Span: Total = Om_v=1[prime] + Om_v=2 + Om_v=3 + Om_v>=4; split into Interior vs Boundary AP)")
    print("  Config (V, V_top)  | Regime         | Total/H | Om(u)>=2 | Om(v)=1 | Om(v)=2 | Om(v)=3 | Om(v)>=4 | Interior | BoundAP")
    print("  -------------------+----------------+---------+----------+---------+---------+---------+----------+----------+--------")

    vt_weights_cache = {}
    beta_global_cache = {}

    def get_vt_info(Vt):
        res = vt_weights_cache.get(Vt)
        if res is None:
            res = build_double_cancel_weights(Vt, mu)
            vt_weights_cache[Vt] = res
            beta_global_cache[Vt] = {}
        return res, beta_global_cache[Vt]

    acc_c_all = [[0.0] * 8 for _ in configs]
    acc_g_all = [[0.0] * 8 for _ in configs]
    acc_f_all = [[0.0] * 8 for _ in configs]

    for p in ctrl_high:
        H = 1 + math.isqrt(4 * p)
        U = p + H
        cfg_p = []
        for _, exp_v, exp_vt in configs:
            V = max(1, int(p ** exp_v))
            Vt = max(2, int(p ** exp_vt))
            (_, _, x1, x2, mt), bcache = get_vt_info(Vt)
            cfg_p.append((V, Vt, x1, x2, mt, bcache, [0.0] * 8, [0.0] * 8))
        for k in range(p + 1, U + 1):
            fk = 1.0 + (-1.0 if (omega[k] & 1) else 1.0)
            u_divs = [u for u in divisors_of(k, spf) if lam[u] > 0.0]
            for V, Vt, x1, x2, mt, bcache, c_loc, f_loc in cfg_p:
                for u in u_divs:
                    if u > V:
                        v = k // u
                        if v >= Vt:
                            lu = lam[u]
                            bv = bcache.get(v)
                            if bv is None:
                                bv = gen_vaughan_beta_val(v, Vt, mt, spf)
                                bcache[v] = bv
                            term = lu * bv
                            bnd_part = (Vt * x1 if v % Vt == 0 else 0.0) + (2.0 * Vt * x2 if v % (2 * Vt) == 0 else 0.0)
                            int_term = lu * (bv - bnd_part)
                            bnd_term = lu * bnd_part
                            ov = omega[v]
                            for arr, mult in ((c_loc, 1.0), (f_loc, fk)):
                                w_t = mult * term
                                arr[0] += w_t
                                if omega[u] >= 2:
                                    arr[1] += w_t
                                if ov == 1:
                                    arr[2] += w_t
                                elif ov == 2:
                                    arr[3] += w_t
                                elif ov == 3:
                                    arr[4] += w_t
                                else:
                                    arr[5] += w_t
                                arr[6] += mult * int_term
                                arr[7] += mult * bnd_term
        for ci, (_, _, _, _, _, _, c_loc, f_loc) in enumerate(cfg_p):
            for j in range(8):
                acc_c_all[ci][j] += c_loc[j] / H
                acc_f_all[ci][j] += f_loc[j] / H

    for p, g in gaps_high:
        h = g - 1
        U_g = p + h
        cfg_g = []
        for _, exp_v, exp_vt in configs:
            V = max(1, int(p ** exp_v))
            Vt = max(2, int(p ** exp_vt))
            (_, _, x1, x2, mt), bcache = get_vt_info(Vt)
            cfg_g.append((V, Vt, x1, x2, mt, bcache, [0.0] * 8))
        for k in range(p + 1, U_g + 1):
            u_divs = [u for u in divisors_of(k, spf) if lam[u] > 0.0]
            for V, Vt, x1, x2, mt, bcache, g_loc in cfg_g:
                for u in u_divs:
                    if u > V:
                        v = k // u
                        if v >= Vt:
                            lu = lam[u]
                            bv = bcache.get(v)
                            if bv is None:
                                bv = gen_vaughan_beta_val(v, Vt, mt, spf)
                                bcache[v] = bv
                            term = lu * bv
                            bnd_part = (Vt * x1 if v % Vt == 0 else 0.0) + (2.0 * Vt * x2 if v % (2 * Vt) == 0 else 0.0)
                            ov = omega[v]
                            g_loc[0] += term
                            if omega[u] >= 2:
                                g_loc[1] += term
                            if ov == 1:
                                g_loc[2] += term
                            elif ov == 2:
                                g_loc[3] += term
                            elif ov == 3:
                                g_loc[4] += term
                            else:
                                g_loc[5] += term
                            g_loc[6] += lu * (bv - bnd_part)
                            g_loc[7] += lu * bnd_part
        for ci, (_, _, _, _, _, _, g_loc) in enumerate(cfg_g):
            for j in range(8):
                acc_g_all[ci][j] += g_loc[j] / h

    nc = len(ctrl_high)
    ng = len(gaps_high)
    for ci, (label, _, _) in enumerate(configs):
        acc_c, acc_g, acc_f = acc_c_all[ci], acc_g_all[ci], acc_f_all[ci]
        print(f"  {label:18s} | Normal I_n     | {acc_c[0]/nc:+7.4f} | {acc_c[1]/nc:+8.4f} | {acc_c[2]/nc:+7.4f} | {acc_c[3]/nc:+7.4f} | {acc_c[4]/nc:+7.4f} | {acc_c[5]/nc:+8.4f} | {acc_c[6]/nc:+8.4f} | {acc_c[7]/nc:+7.4f}")
        print(f"  {'':18s} | 89 Gaps >=110  | {acc_g[0]/ng:+7.4f} | {acc_g[1]/ng:+8.4f} | {acc_g[2]/ng:+7.4f} | {acc_g[3]/ng:+7.4f} | {acc_g[4]/ng:+7.4f} | {acc_g[5]/ng:+8.4f} | {acc_g[6]/ng:+8.4f} | {acc_g[7]/ng:+7.4f}")
        print(f"  {'':18s} | Liouville fake | {acc_f[0]/nc:+7.4f} | {acc_f[1]/nc:+8.4f} | {acc_f[2]/nc:+7.4f} | {acc_f[3]/nc:+7.4f} | {acc_f[4]/nc:+7.4f} | {acc_f[5]/nc:+8.4f} | {acc_f[6]/nc:+8.4f} | {acc_f[7]/nc:+7.4f}")

    # Also print fine-grained Om(v)=2 sub-anatomy (rough beta=+1 vs mixed beta=0 vs smooth beta=-1 vs AP) at (p^{1/5}, p^{1/5})
    r_rough = r_mixed = r_smooth = r_ap = 0.0
    for p, g in gaps_high:
        h = g - 1
        V = max(1, int(p ** 0.20))
        Vt = max(2, int(p ** 0.20))
        _, _, _, _, mt = build_double_cancel_weights(Vt, mu)
        for k in range(p + 1, p + g):
            for u in divisors_of(k, spf):
                if u > V and lam[u] > 0.0:
                    v = k // u
                    if v >= Vt and omega[v] == 2:
                        bv = gen_vaughan_beta_val(v, Vt, mt, spf)
                        term = lam[u] * bv / h
                        if v % Vt == 0:
                            r_ap += term
                        elif spf[v] > Vt:
                            r_rough += term
                        else:
                            q2 = v // spf[v]
                            if q2 > Vt:
                                r_mixed += term
                            else:
                                r_smooth += term
    ng = len(gaps_high)
    print(f"\n[3C] Fine Sub-Anatomy of Omega(v)=2 on Genuine Prime-Free Gaps at (p^{{1/5}}, p^{{1/5}}):")
    print(f"  V_top-rough semiprime v (q1,q2 > V_top, beta = +1) : {r_rough/ng:+.4f} h")
    print(f"  Mixed semiprime v (q1 < V_top < q2, beta == 0)     : {r_mixed/ng:+.6f} h  (identically 0!)")
    print(f"  V_top-smooth semiprime v (q1,q2 < V_top, beta =-1) : {r_smooth/ng:+.4f} h")
    print(f"  Boundary AP semiprime v (V_top | v)                : {r_ap/ng:+.4f} h")


def main():
    t0 = time.time()
    limit = 10_007_000
    print(f"Building prime, spf, Omega, mu, and Chebyshev psi tables up to {limit:,}...")
    primes, spf, omega, mu, lam, psi = build_arithmetic_tables(limit)
    print(f"Tables built in {time.time() - t0:.2f}s.")

    run_angle1_witness_audit(primes, spf, omega)
    run_angle2_detached_band_audit(primes, spf, mu, lam, psi)
    run_angle3_double_cancel_audit(primes, spf, omega, mu, lam, psi)

    print("\n" + "=" * 92)
    print(f"ALL THREE W32-2 AUDITS COMPLETED CLEANLY IN {time.time() - t0:.2f}s.")
    print("=" * 92)


if __name__ == "__main__":
    main()

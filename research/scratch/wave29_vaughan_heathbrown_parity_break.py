#!/usr/bin/env python3
"""
Explorer W29-1: Depth-2 Vaughan / Heath-Brown Identity on S_cof(n) & Liouville-Fake Parity Breaking.
Pure Python stdlib only (math, cmath, fractions, array). Target runtime < 10s.
"""

import math
import time
from array import array
from fractions import Fraction


def build_sieves(prime_limit: int, arith_limit: int):
    t0 = time.time()
    is_prime = bytearray(b"\x01") * (prime_limit + 1)
    is_prime[0] = 0
    is_prime[1] = 0
    is_prime[4::2] = bytes((prime_limit - 4) // 2 + 1)
    r = int(math.isqrt(prime_limit))
    for p in range(3, r + 1, 2):
        if is_prime[p]:
            step = 2 * p
            start = p * p
            is_prime[start::step] = bytes((prime_limit - start) // step + 1)

    primes = [2] + [p for p in range(3, prime_limit + 1, 2) if is_prime[p]]

    mu = array("b", [0]) * (arith_limit + 1)
    lam = array("b", [0]) * (arith_limit + 1)
    Lambda = array("d", [0.0]) * (arith_limit + 1)
    spf = array("i", [0]) * (arith_limit + 1)

    mu[1] = 1
    lam[1] = 1
    small_primes = []
    for i in range(2, arith_limit + 1):
        if spf[i] == 0:
            spf[i] = i
            small_primes.append(i)
            mu[i] = -1
            lam[i] = -1
            pk = i
            lp = math.log(i)
            while pk <= arith_limit:
                Lambda[pk] = lp
                pk *= i
        for p in small_primes:
            ip = i * p
            if ip > arith_limit:
                break
            spf[ip] = p
            lam[ip] = -lam[i]
            if p == spf[i]:
                mu[ip] = 0
                break
            else:
                mu[ip] = -mu[i]

    return primes, mu, lam, Lambda, spf, time.time() - t0


def gcd210_coprime_table(limit: int):
    cop = bytearray(limit + 1)
    for d in range(1, limit + 1):
        if d % 2 != 0 and d % 3 != 0 and d % 5 != 0 and d % 7 != 0:
            cop[d] = 1
    return cop


DIVS_210 = [
    (1, 1), (2, -1), (3, -1), (5, -1), (7, -1),
    (6, 1), (10, 1), (14, 1), (15, 1), (21, 1), (35, 1),
    (30, -1), (42, -1), (70, -1), (105, -1), (210, 1),
]


_VAUGHAN_CACHE = {}


def get_vaughan_tables(V_int: int, zero_sum_boundary: bool, max_k: int, mu, Lambda):
    key = (V_int, zero_sum_boundary)
    if key in _VAUGHAN_CACHE and len(_VAUGHAN_CACHE[key][1]) > max_k:
        return _VAUGHAN_CACHE[key]
    lim = max(max_k, 915_000)
    mu_w = [float(mu[m]) for m in range(V_int + 1)]
    if zero_sum_boundary:
        s0_prev = sum(mu_w[m] / m for m in range(1, V_int))
        mu_w[V_int] = -V_int * s0_prev

    beta = array("d", [0.0]) * (lim + 1)
    for m in range(1, V_int + 1):
        mw = mu_w[m]
        if mw != 0.0:
            for mult in range(m, lim + 1, m):
                beta[mult] += mw

    max_a = V_int * V_int
    c_arr = array("d", [0.0]) * (max_a + 1)
    for m in range(1, V_int + 1):
        mw = mu_w[m]
        if mw == 0.0:
            continue
        for l in range(2, V_int + 1):
            lam_l = Lambda[l]
            if lam_l != 0.0:
                c_arr[m * l] += mw * lam_l

    _VAUGHAN_CACHE[key] = (mu_w, beta, c_arr, max_a)
    return _VAUGHAN_CACHE[key]


def vaughan_s_cof_analysis(
    X: float, H: float, D1: int, v_exp: float, mu, lam, Lambda, cop210,
    zero_sum_boundary: bool = False, compute_r_ii: bool = False
):
    V_int = max(2, int(math.floor(X ** v_exp)))
    if zero_sum_boundary:
        while mu[V_int] == 0:
            V_int += 1
    max_k = int(math.floor((X + H) / 11.0))
    if D1 < 11 or max_k == 0:
        return None

    mu_w, beta, c_arr, max_a = get_vaughan_tables(V_int, zero_sum_boundary, max_k, mu, Lambda)

    def F_xlogx(t: float) -> float:
        return t * (math.log(t) - 1.0) if t > 0.0 else 0.0

    s_cof_true = 0.0
    s_L0 = 0.0
    s_TIA = 0.0
    s_TIB = 0.0
    s_TII_signed = 0.0
    s_TII_abs_d = 0.0
    s_TIA_main = 0.0
    s_TIB_main = 0.0
    s_Hd = 0.0
    s_fake_asymp = 0.0
    u_buckets = {}
    v_cut_minus_1 = V_int - 1 if zero_sum_boundary else V_int

    for d in range(11, D1 + 1):
        if not cop210[d]:
            continue
        lo = X / d
        hi = (X + H) / d
        k_start = int(math.floor(lo)) + 1
        k_end = int(math.floor(hi))
        hd = H / d
        s_Hd += hd
        s_fake_asymp += (-lam[d]) * hd

        tia_m_d = 0.0
        for m in range(1, V_int + 1):
            mw = mu_w[m]
            if mw != 0.0:
                tia_m_d += mw * (F_xlogx(hi / m) - F_xlogx(lo / m))
        s_TIA_main += tia_m_d

        tib_m_d = 0.0
        for a in range(2, max_a + 1):
            ca = c_arr[a]
            if ca != 0.0:
                tib_m_d -= ca * (hd / a)
        s_TIB_main += tib_m_d

        d_tii = 0.0
        for k in range(k_start, k_end + 1):
            lk = Lambda[k]
            s_cof_true += lk
            if k <= V_int:
                s_L0 += lk

            tia_k = 0.0
            tib_k = 0.0
            tii_k = 0.0
            r = int(math.isqrt(k))
            for div1 in range(1, r + 1):
                if k % div1 == 0:
                    div2 = k // div1
                    pairs = ((div1, div2), (div2, div1)) if div1 != div2 else ((div1, div2),)
                    for m_cand, b_cand in pairs:
                        if m_cand <= V_int:
                            mw = mu_w[m_cand]
                            if mw != 0.0 and b_cand > 1:
                                tia_k += mw * math.log(b_cand)
                        if m_cand <= max_a:
                            ca = c_arr[m_cand]
                            if ca != 0.0:
                                tib_k -= ca
                        u_cand, v_cand = m_cand, b_cand
                        if u_cand > V_int and v_cand > v_cut_minus_1:
                            lu = Lambda[u_cand]
                            bv = beta[v_cand]
                            if lu != 0.0 and bv != 0.0:
                                term = -lu * bv
                                tii_k += term
                                u_buckets[u_cand] = u_buckets.get(u_cand, 0.0) + term

            l0_k = lk if k <= V_int else 0.0
            if abs(lk - (l0_k + tia_k + tib_k + tii_k)) > 1e-8:
                raise AssertionError(f"Pointwise Vaughan mismatch at k={k}")

            s_TIA += tia_k
            s_TIB += tib_k
            d_tii += tii_k

        s_TII_signed += d_tii
        s_TII_abs_d += abs(d_tii)

    m_ii = 0.0
    r_ii = 0.0
    if compute_r_ii:
        k_lo_red = int(math.floor(X / D1)) + 1
        k_hi_red = int(math.floor(X / 11.0))
        for u_c in range(V_int + 1, k_hi_red // max(1, v_cut_minus_1) + 1):
            lu = Lambda[u_c]
            if lu == 0.0:
                continue
            v_lo = max(v_cut_minus_1 + 1, (k_lo_red + u_c - 1) // u_c)
            v_hi = k_hi_red // u_c
            for v_c in range(v_lo, v_hi + 1):
                bv = beta[v_c]
                if bv == 0.0:
                    continue
                k_prod = u_c * v_c
                tii_val = -lu * bv
                m_ii += (8.0 / 35.0) * H * tii_val / k_prod
                saw_210 = 0.0
                for g, mug in DIVS_210:
                    gk = g * k_prod
                    saw_210 += mug * (((X + H) / gk - math.floor((X + H) / gk)) - (X / gk - math.floor(X / gk)))
                r_ii += (-tii_val) * saw_210

    s_cof_net = s_cof_true - s_Hd
    typeI_total = s_L0 + s_TIA + s_TIB
    typeI_main_total = s_TIA_main + s_TIB_main
    typeI_main_net = typeI_main_total - s_Hd
    typeI_saw = typeI_total - typeI_main_total

    return {
        "H": H,
        "D1": D1,
        "V": V_int,
        "s_cof_net_H": s_cof_net / H,
        "typeI_main_net_H": typeI_main_net / H,
        "typeI_saw_H": typeI_saw / H,
        "TII_signed_H": s_TII_signed / H,
        "M_II_H": m_ii / H,
        "R_II_H": r_ii / H,
        "cancel_main_H": (typeI_main_net + m_ii) / H,
        "TII_abs_d_H": s_TII_abs_d / H,
        "TII_abs_u_H": sum(abs(v) for v in u_buckets.values()) / H,
        "fake_asymp_H": s_fake_asymp / H,
    }


def factorize_int(m: int, small_primes):
    flat = []
    temp = m
    for p in small_primes:
        if p * p > temp:
            break
        while temp % p == 0:
            temp //= p
            flat.append(p)
    if temp > 1:
        flat.append(temp)
    return flat


def verify_heath_brown_identity_pointwise(X: int, H: int, K: int, mu, small_primes):
    Z = int(math.ceil(((X + H) / 2.0) ** (1.0 / K))) + 1
    samples = [X + 1, X + H // 4, X + H // 2, X + (3 * H) // 4, X + H]
    max_err = 0.0
    for m in samples:
        flat = factorize_int(m, small_primes)
        divs = [1]
        for p in set(flat):
            cnt = flat.count(p)
            new_divs = []
            for d in divs:
                pk = 1
                for _ in range(cnt + 1):
                    new_divs.append(d * pk)
                    pk *= p
            divs = new_divs
        divs.sort()

        fZ = {1: 0}
        for d in divs:
            if d > 1:
                fZ[d] = -sum(mu[a] for a in divs if d % a == 0 and a <= Z)

        conv = {d: (1 if d == 1 else 0) for d in divs}
        for _ in range(K):
            nxt = {d: 0 for d in divs}
            for d in divs:
                for a in divs:
                    if d % a == 0:
                        nxt[d] += conv[a] * fZ[d // a]
            conv = nxt

        rem_m = 0.0
        for a in divs:
            if a > 1:
                fa = factorize_int(a, small_primes)
                if len(set(fa)) == 1:
                    rem_m += math.log(fa[0]) * conv[m // a]
        max_err = max(max_err, abs(rem_m))
    return Z, max_err


def t116_dispersed_succeeds(alpha_sm: Fraction, mu_var: Fraction, rho_var: Fraction, b_free: bool = True) -> bool:
    mu = min(mu_var, rho_var)
    rho = max(mu_var, rho_var)
    if mu <= 0:
        return False
    q_req = max(2 * (mu + rho) - 1, 3 * mu + 4 * rho - 2)
    q_lo = max(Fraction(0), q_req)
    q_hi = mu + 2 * rho - Fraction(1, 2)
    if q_req >= q_hi:
        return False
    kap, lam = (Fraction(1, 6), Fraction(2, 3)) if b_free else (Fraction(1, 2), Fraction(1, 2))
    lhs = (1 + lam - 2 * kap) * mu + (2 - 2 * kap) * rho + kap + kap * q_lo
    return lhs < 1


def hb_box_handled(alphas, betas, b_free: bool = True) -> str:
    if any(a > Fraction(1, 2) for a in alphas):
        return "Triv_TypeI(>1/2)"
    if len(alphas) >= 2:
        top2 = sorted(alphas, reverse=True)[:2]
        if top2[0] + top2[1] > Fraction(3, 4):
            return "Voronoi_2Smooth(>3/4)"
    all_idx = [("a", idx, val) for idx, val in enumerate(alphas) if val > 0] + [
        ("b", idx, val) for idx, val in enumerate(betas) if val > 0
    ]
    for idx_a, a_sm in enumerate(alphas):
        if a_sm <= Fraction(3, 7):
            continue
        rem = [val for k, (_, _, val) in enumerate(all_idx) if not (all_idx[k][0] == "a" and all_idx[k][1] == idx_a)]
        m_rem = len(rem)
        tot_rem = sum(rem, Fraction(0))
        for mask in range(1, (1 << m_rem) - 1):
            mu_v = sum((rem[bit] for bit in range(m_rem) if (mask >> bit) & 1), Fraction(0))
            rho_v = tot_rem - mu_v
            if t116_dispersed_succeeds(a_sm, mu_v, rho_v, b_free=b_free):
                return "T116_T123_RoleSwap"
    return "SURVIVES"


def audit_heath_brown_simplex(K: int, z_vec, grid_denom: int = 12):
    counts = {}
    surviving_examples = []

    def gen_tuples(length: int, total: int, caps=None):
        if length == 1:
            if caps is None or total <= caps[0]:
                yield (total,)
            return
        hi = total if caps is None else min(total, caps[0])
        for v in range(0, hi + 1):
            for rest in gen_tuples(length - 1, total - v, None if caps is None else caps[1:]):
                yield (v,) + rest

    for mask in range(1, 1 << K):
        caps = [int(round(z_vec[r] * grid_denom)) for r in range(K) if (mask >> r) & 1]
        j = len(caps)
        for b_sum in range(0, min(grid_denom, sum(caps)) + 1):
            a_sum = grid_denom - b_sum
            for b_tup in gen_tuples(j, b_sum, caps):
                for a_tup in gen_tuples(j, a_sum, None):
                    alphas = [Fraction(x, grid_denom) for x in a_tup]
                    betas = [Fraction(x, grid_denom) for x in b_tup]
                    tag = hb_box_handled(alphas, betas, b_free=False)
                    counts[tag] = counts.get(tag, 0) + 1
                    if tag == "SURVIVES" and len(surviving_examples) < 3:
                        surviving_examples.append((j, [float(a) for a in alphas], [float(b) for b in betas]))
    return counts, surviving_examples


def selberg_2d_bbal_integral(u_lo: float, Theta: float, steps: int = 10000) -> float:
    du = (0.5 - u_lo) / steps
    tot = 0.0
    for i in range(steps):
        u = u_lo + (i + 0.5) * du
        tot += (2.0 / (u * (Theta - u))) * du
    return tot


def main():
    t_start = time.time()
    print("=== Explorer W29-1: Depth-2 Vaughan / Heath-Brown Identity & Parity-Breaking Audit ===")
    primes, mu, lam, Lambda, spf, dt_sieve = build_sieves(10_000_000, 920_000)
    cop210 = gcd210_coprime_table(2000)
    small_primes = [p for p in primes if p <= 3200]
    print(f"Sieves built in {dt_sieve:.2f}s: {len(primes)} primes <= 10^7.")

    record_primes = [7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733, 4652353]
    gaps_110 = [(primes[i], primes[i + 1] - primes[i]) for i in range(len(primes) - 1) if primes[i + 1] - primes[i] >= 110]

    print("\n--- PART 1A: Sharp Vaughan at v = 11/96 (d*a <= p^(2/3)) & Exact TI_main + M_II Cancellation ---")
    print(f"{'p_n':>9} {'D1':>4} {'V':>2} | {'S_cof/H':>8} {'TI_mn/H':>8} {'TI_sw/H':>8} {'TII_sg/H':>9} | {'M_II/H':>8} {'(TI+M)/H':>9} {'R_II/H':>8}")
    for p in record_primes:
        D1 = int(math.floor(p ** (7.0 / 16.0)))
        if D1 < 11:
            continue
        H = 2.0 * math.sqrt(p) + 1.0
        r = vaughan_s_cof_analysis(float(p), H, D1, 11.0 / 96.0, mu, lam, Lambda, cop210, False, True)
        print(
            f"{p:9d} {r['D1']:4d} {r['V']:2d} | "
            f"{r['s_cof_net_H']:+8.4f} {r['typeI_main_net_H']:+8.4f} {r['typeI_saw_H']:+8.4f} {r['TII_signed_H']:+9.4f} | "
            f"{r['M_II_H']:+8.4f} {r['cancel_main_H']:+9.4f} {r['R_II_H']:+8.4f}"
        )

    print("\n--- PART 1B: Zero-Sum Boundary Vaughan (S_0(V) == 0 identically) on Record Primes (v = 11/96) ---")
    print(f"{'p_n':>9} {'D1':>4} {'Vt':>2} | {'S_cof/H':>8} {'TI_mn/H':>8} {'TI_sw/H':>8} {'TII_sg/H':>9} {'TII_|d|/H':>10} {'Fake/H':>8}")
    for p in record_primes:
        D1 = int(math.floor(p ** (7.0 / 16.0)))
        if D1 < 11:
            continue
        H = 2.0 * math.sqrt(p) + 1.0
        r = vaughan_s_cof_analysis(float(p), H, D1, 11.0 / 96.0, mu, lam, Lambda, cop210, True, False)
        print(
            f"{p:9d} {r['D1']:4d} {r['V']:2d} | "
            f"{r['s_cof_net_H']:+8.4f} {r['typeI_main_net_H']:+8.4f} {r['typeI_saw_H']:+8.4f} "
            f"{r['TII_signed_H']:+9.4f} {r['TII_abs_d_H']:10.4f} {r['fake_asymp_H']:+8.4f}"
        )

    print("\n--- PART 1C: Zero-Sum Boundary Vaughan (S_0(V)==0, v=11/96) Across 89 Prime-Free Gaps (g_n >= 110) ---")
    gap_res = [vaughan_s_cof_analysis(float(p), float(g - 1), int(p ** (7.0 / 16.0)), 11.0 / 96.0, mu, lam, Lambda, cop210, True, False) for p, g in gaps_110]
    and_res = [vaughan_s_cof_analysis(float(p), 2.0 * math.sqrt(p) + 1.0, int(p ** (7.0 / 16.0)), 11.0 / 96.0, mu, lam, Lambda, cop210, True, False) for p, g in gaps_110]
    print("  [Prime-free subinterval h = g_n - 1]:")
    for k in ["s_cof_net_H", "typeI_main_net_H", "typeI_saw_H", "TII_signed_H", "TII_abs_d_H", "TII_abs_u_H"]:
        vals = [x[k] for x in gap_res]
        print(f"    {k:18s}: min={min(vals):+8.4f}, mean={sum(vals)/len(vals):+8.4f}, max={max(vals):+8.4f}")
    print("  [Full Andrica interval H = 2*sqrt(p_n) + 1]:")
    for k in ["s_cof_net_H", "typeI_main_net_H", "typeI_saw_H", "TII_signed_H", "TII_abs_d_H", "TII_abs_u_H"]:
        vals = [x[k] for x in and_res]
        print(f"    {k:18s}: min={min(vals):+8.4f}, mean={sum(vals)/len(vals):+8.4f}, max={max(vals):+8.4f}")

    print("\n--- PART 1D: 3-Variable (d, u, v) Dispersion Exponent Audit Across (delta, mu, nu) Simplex ---")
    sample_triples = [
        ("Top-of-band sym (d~X^0.435, u~X^0.2825, v~X^0.2825)", Fraction(87, 200), Fraction(565, 2000), Fraction(565, 2000)),
        ("T123 edge (d~X^0.430, u~X^0.285, v~X^0.285)", Fraction(43, 100), Fraction(57, 200), Fraction(57, 200)),
        ("Below 3/7 wall (d~X^0.40, u~X^0.30, v~X^0.30)", Fraction(2, 5), Fraction(3, 10), Fraction(3, 10)),
        ("Mid-band (d~X^0.25, u~X^0.375, v~X^0.375)", Fraction(1, 4), Fraction(3, 8), Fraction(3, 8)),
        ("Asym mid-band (d~X^0.25, u~X^0.15, v~X^0.60)", Fraction(1, 4), Fraction(3, 20), Fraction(3, 5)),
        ("Bottom d~11 (d~X^0.02, u~X^0.49, v~X^0.49)", Fraction(1, 50), Fraction(49, 100), Fraction(49, 100)),
    ]
    for lbl, d_e, u_e, v_e in sample_triples:
        ok_bfree = t116_dispersed_succeeds(d_e, u_e, v_e, b_free=True)
        ok_all = t116_dispersed_succeeds(d_e, u_e, v_e, b_free=False)
        # Physical-space 2-var CS diagonal exponent when grouping M = d*u vs v, or v vs d*u:
        cs_du_diag = Fraction(1, 4) + (d_e + u_e) / 2 if (d_e + u_e) >= Fraction(1, 2) else Fraction(1, 2)
        print(f"  {lbl:52s}: T123_Bfree={str(ok_bfree):5s}, AllExpPair={str(ok_all):5s}, 2VarCS_exp={float(cs_du_diag):.4f} (>=0.50)")

    print("\n--- PART 2A: Pointwise Heath-Brown (-zeta'/zeta)(1 - zeta M_Z)^K == 0 Check on (p_n, U_n] ---")
    for K in (2, 3, 4):
        Z_4m, err_4m = verify_heath_brown_identity_pointwise(4652353, 4314, K, mu, small_primes)
        print(f"  K = {K}: Z = ceil((U_n/2)^(1/{K})) + 1 = {Z_4m:4d}, max |Remainder_K(m)| on I_n = {err_4m:.2e}")

    print("\n--- PART 2B: Heath-Brown Dyadic Simplex Audit (even with ALL-exp-pair limit (1/2,1/2)) ---")
    configs = [
        ("K=2 sym (1/2, 1/2)", 2, [0.5, 0.5], 12),
        ("K=2 asym (7/16, 9/16)", 2, [7 / 16, 9 / 16], 16),
        ("K=3 sym (1/3, 1/3, 1/3)", 3, [1 / 3, 1 / 3, 1 / 3], 12),
        ("K=3 asym (1/4, 1/3, 5/12)", 3, [1 / 4, 1 / 3, 5 / 12], 12),
        ("K=3 asym (1/6, 1/3, 1/2)", 3, [1 / 6, 1 / 3, 1 / 2], 12),
        ("K=4 sym (1/4, 1/4, 1/4, 1/4)", 4, [0.25, 0.25, 0.25, 0.25], 8),
        ("K=4 asym (1/8, 1/4, 1/4, 3/8)", 4, [0.125, 0.25, 0.25, 0.375], 8),
    ]
    for label, K, zv, gd in configs:
        cnts, surv = audit_heath_brown_simplex(K, zv, grid_denom=gd)
        tot = sum(cnts.values())
        n_surv = cnts.get("SURVIVES", 0)
        print(f"  {label:30s}: total={tot:5d}, SURVIVES={n_surv:4d} ({100.0*n_surv/tot:5.1f}%), sample={surv[0] if surv else None}")

    print("\n--- PART 2C: Balanced Semiprime Core B_bal(n) Exact Log-Mass vs Fiber Selberg Upper Bounds ---")
    for label, u_lo in [("7/16..9/16 (T118/T124)", 7.0 / 16.0), ("10/23..13/23 (T123)", 10.0 / 23.0), ("3/7..4/7 (All-Exp-Pair)", 3.0 / 7.0)]:
        true_c = math.log((1.0 - u_lo) / u_lo)
        fake_c = 2.0 * true_c
        s_916 = selberg_2d_bbal_integral(u_lo, 9.0 / 16.0)
        s_23 = selberg_2d_bbal_integral(u_lo, 2.0 / 3.0)
        s_34 = selberg_2d_bbal_integral(u_lo, 3.0 / 4.0)
        s_100 = selberg_2d_bbal_integral(u_lo, 1.0)
        print(
            f"  {label:24s}: true={true_c:.4f} H, LiouvilleFake={fake_c:.4f} H | "
            f"Selberg(Theta=9/16)={s_916:.4f} H, (2/3)={s_23:.4f} H, (3/4)={s_34:.4f} H, (1)={s_100:.4f} H"
        )

    print(f"\nTotal runtime: {time.time() - t_start:.2f}s")


if __name__ == "__main__":
    main()

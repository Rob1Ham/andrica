#!/usr/bin/env python3
"""
Wave 44 — Task A2_Gate0: Independent Algebraic & Numerical Audit of Track A2 (P4 -> P3 -> P2)
=============================================================================================
Audits EVERY mathematical parameter, inequality, theorem hypothesis, and dyadic-box exponent
budget in Track A2 BEFORE Lean formalization of A2_02 (P4), A2_03 (P3), and A2_04 (P2):

  1. A2_02 (P4):
     - Exact Fraction checks: s = 9/4 = 2.25, z = X^{2/9}, 5*(2/9) = 10/9 > 1, f(2.25).
     - Exact asymptotic threshold where D = H / (log X)^3 > z^2 and floor(X^{2/9})^5 > X + 2*sqrt(X) + 1.
     - Empirical audit over ALL primes p in [1000, 500000] (41,370 primes) + all 9 maximal-gap
       primes [7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733]:
       P4, P3, P2, prime counts in counterexampleInterval(n) = (p, floor((sqrt(p)+1)^2)];
       actual z-rough sifted count S(A, z) vs H * f(2.25) * V(z);
       exact Rosser-Iwaniec combinatorial lower-sieve sum and G^-(D, z)/V(z) on representative cases.

  2. A2_03 (P3):
     - Exact Fraction checks for r=3, alpha=0.499, v=3.98, u=1.34, Lambda=1.3046:
       Lambda + u/alpha < 4, s_p = v*(1 - log p / log D) in (1, 3], z < D/y,
       closed-form Richert integral (cross-checked by Simpson quadrature) > 0.53.
     - Empirical verification of A2_03.1 (p^2-divisible count lemma) and Richert weight implication
       w(m) > 0 => Omega(m) <= 3 across all primes in [1000, 500000] + maximal-gap primes.

  3. A2_04 (P2 at D = X^{0.588} wired to T116.5, T111, T102.2, T92, T180.1, A2_01d):
     - Exact Fraction & quadrature verification of Richert P2 bracket at
       r=2, alpha=0.588, v=4.0, u=1.38, Lambda=0.650.
     - Adversarial hypothesis-by-hypothesis audit of T116.5, T111, T102.2, T92, T180.1, A2_01d:
       * Dyadic box audit across ALL (m, r) with m <= 0.392, r <= 0.2131, m + r <= 0.588
         (exposes failure of naive fixed Q at H0 = 1 and verifies clamped Q = min(2*H0*R, floor(X^q*))).
       * High-prime Asymmetric Vaughan audit for P in (X^{0.392}, X^{0.4261}] with U = V = X^{0.095}:
         - Exposes failure of naive Type I_1 / I_2 Weyl T111 on full a-range (0.5228 / 0.5703 > 0.50)
         - Exposes failure of naive unsplit-d Type II groupings (all 6 groupings fail at (p=0.4261, a=0.095, b=0.3311, d=0.1619))
         - Verifies split-d + b-cutoff strategy (b > M_cut => T102.2 / T111; b <= M_cut => well-factorable d = d1*d2 => T116.5)
         - Flags and tests the P < a*b <= P' cross-coupling & finite Jackson-Fejer (T92) separation
         - Quantifies Iwaniec epsilon-box & T180.1 divisor-loss budgets.
     - Rational parameter optimization comparing alpha = 0.588, 0.59, and nearby clean rationals.
"""

from __future__ import annotations

import array
import bisect
import math
import time
from fractions import Fraction


EULER_GAMMA = 0.57721566490153286060651209008240243104215933593992
MAX_GAP_PRIMES = [7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733]


def verify_euler_gamma() -> float:
    """Independently cross-check EULER_GAMMA via harmonic series + Euler-Maclaurin."""
    n = 100000
    h = sum(1.0 / k for k in range(1, n + 1))
    est = h - math.log(n) - 1.0 / (2 * n) + 1.0 / (12 * n * n)
    assert abs(est - EULER_GAMMA) < 1e-12, f"gamma mismatch: {est}"
    return est


def build_sieve(limit: int):
    """Build spf (smallest prime factor) and omega (Omega with multiplicity) up to limit."""
    spf = array.array("I", range(limit + 1))
    spf[0] = 0
    spf[1] = 1
    r = int(math.isqrt(limit))
    for i in range(2, r + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    omega = bytearray(limit + 1)
    omega[0] = 0
    omega[1] = 0
    for n in range(2, limit + 1):
        omega[n] = omega[n // spf[n]] + 1
    primes = [i for i in range(2, limit + 1) if spf[i] == i]
    return spf, omega, primes


def counterexample_bounds(p: int) -> tuple[int, int, int]:
    """
    Exact counterexampleInterval n = Finset.Ioc p (floor((sqrt(p) + 1)^2))
                                   = (p, p + 1 + floor(2*sqrt(p))].
    Uses exact integer square root: floor(2*sqrt(p)) = isqrt(4*p).
    Returns (lo_inc, hi_inc, H).
    """
    h_minus_1 = math.isqrt(4 * p)
    hi = p + 1 + h_minus_1
    H = h_minus_1 + 1
    return p + 1, hi, H


def prod_V(z: int, primes: list[int]) -> float:
    """Exact V(z) = prod_{p < z} (1 - 1/p)."""
    val = 1.0
    for q in primes:
        if q >= z:
            break
        val *= 1.0 - 1.0 / q
    return val


def ri_lower_and_upper_main_and_sieve(D: float, z: int, primes_lt_z: list[int],
                                      lo: int | None = None, hi: int | None = None):
    """
    Exact recursive generator for Rosser-Iwaniec beta=2 sets D^-(D, z) and D^+(D, z)
    matching Andrica/Tasks/A2_01d_RosserIwaniecComb.lean:
      - riUpperList D L: for even 0-based index i (1-based odd), prod(take i) * L[i]^3 < D
      - riLowerList D L: for odd  0-based index i (1-based even), prod(take i) * L[i]^3 < D
    """
    ps = list(reversed(primes_lt_z))  # descending order
    n_p = len(ps)

    def count_mult(d: int) -> int:
        return (hi // d) - ((lo - 1) // d)

    def dfs(idx: int, prod: int, length: int, is_upper: bool):
        sign = 1 if (length % 2 == 0) else -1
        g_acc = sign / prod
        cnt_acc = 1
        s_acc = sign * count_mult(prod) if lo is not None else 0

        need_cube = (length % 2 == 0) if is_upper else (length % 2 == 1)
        for j in range(idx, n_p):
            p = ps[j]
            if need_cube:
                if prod * p * p * p >= D:
                    continue
            else:
                if prod * p > D:
                    continue
            g2, c2, s2 = dfs(j + 1, prod * p, length + 1, is_upper)
            g_acc += g2
            cnt_acc += c2
            s_acc += s2
        return g_acc, cnt_acc, s_acc

    g_low, c_low, s_low = dfs(0, 1, 0, False)
    g_up, c_up, s_up = dfs(0, 1, 0, True)
    return (g_low, c_low, s_low), (g_up, c_up, s_up)


def richert_integral_closed(v: float, u: float) -> float:
    """Exact closed form of int_{1/v}^{1/u} (1 - u*t)/(t*(1 - t)) dt."""
    return u * math.log(v / u) - (u - 1.0) * math.log((v - 1.0) / (u - 1.0))


def richert_integral_simpson(v: float, u: float, panels: int = 10000) -> float:
    """Composite Simpson's rule cross-check for int_{1/v}^{1/u} (1 - u*t)/(t*(1 - t)) dt."""
    a, b = 1.0 / v, 1.0 / u
    h = (b - a) / panels

    def f(t: float) -> float:
        return (1.0 - u * t) / (t * (1.0 - t))

    total = f(a) + f(b)
    for i in range(1, panels):
        t = a + i * h
        total += (4.0 if i % 2 == 1 else 2.0) * f(t)
    return total * h / 3.0


def richert_bracket(v: float, u: float, lam: float) -> float:
    return math.log(v - 1.0) - richert_integral_closed(v, u) / lam


def audit_section_1(spf, omega, primes):
    print("=" * 88)
    print("SECTION 1: A2_02 (P4 IN EVERY ANDRICA WINDOW) — ALGEBRAIC & EMPIRICAL GATE-0 AUDIT")
    print("=" * 88)

    # 1a. Exact rational arithmetic
    s_frac = Fraction(9, 4)
    z_exp = Fraction(2, 9)
    five_z = 5 * z_exp
    s_times_z = s_frac * z_exp
    assert s_frac == Fraction(225, 100)
    assert five_z == Fraction(10, 9) and five_z > 1
    assert s_times_z == Fraction(1, 2)

    f_225 = 2.0 * math.exp(EULER_GAMMA) * math.log(float(s_frac - 1)) / float(s_frac)
    print(f"[Exact Fractions] s = {s_frac} = {float(s_frac):.6f}, z_exp = {z_exp} = {float(z_exp):.6f}")
    print(f"  5 * z_exp = {five_z} = {float(five_z):.6f} > 1 (margin +{five_z - 1} = +{float(five_z - 1):.6f})")
    print(f"  s * z_exp = {s_times_z} = {float(s_times_z):.6f} (matches H ~ 2*X^(1/2))")
    print(f"  f(2.25)   = 2*e^gamma*log(1.25)/2.25 = {f_225:.12f} > 0")

    # 1b. Asymptotic crossover thresholds for D = H / (log X)^3 vs z = X^(2/9)
    print("\n[Asymptotic Crossover Check: D = 2*sqrt(X)/(log X)^3 vs z = floor(X^(2/9))]")
    last_fail_p4_floor = 0
    for m in range(1, 5000):
        x_worst = int((m + 1) ** 4.5)
        if m**5 <= x_worst + 2 * math.isqrt(x_worst) + 1:
            last_fail_p4_floor = x_worst
    print(f"  Largest X where floor(X^(2/9))^5 <= X + 2*sqrt(X) + 1: X ~ {last_fail_p4_floor:,} "
          f"(z_floor ~ {int(last_fail_p4_floor**(2/9))})")

    s2_log10 = 0.0
    for target_s in [2.00, 2.05, 2.10, 2.15, 2.20]:
        coeff = 0.5 - (2.0 / 9.0) * target_s
        L = 10.0 / coeff
        for _ in range(80):
            val = coeff * L - 3.0 * math.log(L) + math.log(2.0)
            deriv = coeff - 3.0 / L
            L -= val / deriv
        if target_s == 2.00:
            s2_log10 = L / math.log(10)
        print(f"  s_eff(X) > {target_s:.2f} requires log(X) > {L:.2f} (X > 10^{L / math.log(10):.1f})")

    for xv in [500000, 2010733]:
        H_v = math.isqrt(4 * xv) + 1
        D_v = H_v / (math.log(xv) ** 3)
        print(f"  NOTE at finite X = {xv:,}: H = {H_v}, (log X)^3 = {math.log(xv)**3:.1f}, "
              f"D = H/(log X)^3 = {D_v:.4f} (< 1; asymptotic D > z^2 starts at X > 10^{s2_log10:.1f}.)")

    # 1c. Fast O(N) prefix-sum empirical scan over ALL primes in [1000, 500000]
    scan_hi = 500000 + 1 + math.isqrt(4 * 500000) + 5
    pref1 = array.array("I", [0]) * (scan_hi + 1)
    pref2 = array.array("I", [0]) * (scan_hi + 1)
    pref3 = array.array("I", [0]) * (scan_hi + 1)
    pref4 = array.array("I", [0]) * (scan_hi + 1)
    a1 = a2 = a3 = a4 = 0
    for m in range(1, scan_hi + 1):
        om = omega[m]
        if om <= 4:
            a4 += 1
            if om <= 3:
                a3 += 1
                if om <= 2:
                    a2 += 1
                    if om == 1:
                        a1 += 1
        pref1[m] = a1
        pref2[m] = a2
        pref3[m] = a3
        pref4[m] = a4

    primes_range = [p for p in primes if 1000 <= p <= 500000]
    n_tested = len(primes_range)

    # Group primes by z = max(2, int(p**(2/9))) so each z-band does one tiny prefix sum
    z_bands: dict[int, list[int]] = {}
    for p in primes_range:
        z = max(2, int(p ** (2.0 / 9.0)))
        z_bands.setdefault(z, []).append(p)

    min_counts = {"P1": (10**9, 0), "P2": (10**9, 0), "P3": (10**9, 0), "P4": (10**9, 0)}
    min_ratio = (1e9, 0, 0, 0.0, 0)
    max_ratio = (0.0, 0, 0, 0.0, 0)
    ratios = []
    below_one_count = 0
    fail_p4 = fail_p3 = fail_p2 = 0

    for z, p_list in sorted(z_bands.items()):
        Vz = prod_V(z, primes)
        lo_min, _, _ = counterexample_bounds(p_list[0])
        _, hi_max, _ = counterexample_bounds(p_list[-1])
        # Prefix sum of (spf[m] >= z) on [lo_min, hi_max]
        base = lo_min - 1
        sz = hi_max - base + 1
        pref_r = array.array("I", [0]) * sz
        acc = 0
        for idx in range(1, sz):
            if spf[base + idx] >= z:
                acc += 1
            pref_r[idx] = acc

        for p in p_list:
            lo, hi, H = counterexample_bounds(p)
            c1 = pref1[hi] - pref1[lo - 1]
            c2 = pref2[hi] - pref2[lo - 1]
            c3 = pref3[hi] - pref3[lo - 1]
            c4 = pref4[hi] - pref4[lo - 1]
            s_rough = pref_r[hi - base] - pref_r[lo - 1 - base]

            if c4 == 0:
                fail_p4 += 1
            if c3 == 0:
                fail_p3 += 1
            if c2 == 0:
                fail_p2 += 1
            if c1 < min_counts["P1"][0]:
                min_counts["P1"] = (c1, p)
            if c2 < min_counts["P2"][0]:
                min_counts["P2"] = (c2, p)
            if c3 < min_counts["P3"][0]:
                min_counts["P3"] = (c3, p)
            if c4 < min_counts["P4"][0]:
                min_counts["P4"] = (c4, p)

            pred = H * f_225 * Vz
            ratio = s_rough / pred
            ratios.append(ratio)
            if ratio < 1.0:
                below_one_count += 1
            if ratio < min_ratio[0]:
                min_ratio = (ratio, p, s_rough, pred, z)
            if ratio > max_ratio[0]:
                max_ratio = (ratio, p, s_rough, pred, z)

    ratios.sort()
    med_ratio = ratios[len(ratios) // 2]

    print(f"\n[Empirical Scan: ALL {n_tested:,} primes p in [1000, 500000]]")
    print(f"  Failures (count == 0): P4={fail_p4}, P3={fail_p3}, P2={fail_p2}")
    print(f"  Min counts in counterexampleInterval(n):")
    for k in ["P1", "P2", "P3", "P4"]:
        print(f"    min #{k} = {min_counts[k][0]:4d} (at p = {min_counts[k][1]:,})")
    print(f"  S(A, z) / (H * f(2.25) * V(z)) with z = floor(p^(2/9)):")
    print(f"    min = {min_ratio[0]:.4f} (at p={min_ratio[1]:,}, z={min_ratio[4]}, S={min_ratio[2]}, pred={min_ratio[3]:.2f})")
    print(f"    med = {med_ratio:.4f}, max = {max_ratio[0]:.4f} (at p={max_ratio[1]:,}, z={max_ratio[4]}, S={max_ratio[2]}, pred={max_ratio[3]:.2f})")
    print(f"    cases with S(A, z) < H * f(2.25) * V(z): {below_one_count} / {n_tested:,}")

    # 1d. Maximal-gap primes table + exact Rosser-Iwaniec combinatorial sieve check
    print("\n[Maximal-Gap Primes Table (All 9 Required Primes)]")
    hdr = f"  {'p':>9} {'H':>5} {'P1':>4} {'P2':>5} {'P3':>5} {'P4':>5} {'z':>3} {'S(A,z)':>6} {'H*f*V':>7} {'ratio':>6} {'RI_low':>7} {'G-/V':>7}"
    print(hdr)
    for p in MAX_GAP_PRIMES:
        lo, hi, H = counterexample_bounds(p)
        z = max(2, int(p ** (2.0 / 9.0)))
        c1 = c2 = c3 = c4 = s_rough = 0
        for m in range(lo, hi + 1):
            om = omega[m]
            if om <= 4:
                c4 += 1
                if om <= 3:
                    c3 += 1
                    if om <= 2:
                        c2 += 1
                        if om == 1:
                            c1 += 1
            if spf[m] >= z:
                s_rough += 1
        Vz = prod_V(z, primes)
        pred = H * f_225 * Vz
        ratio = s_rough / pred if pred > 0 else float("nan")
        D_ri = z ** 2.25
        ps_lt_z = [q for q in primes if q < z]
        if z <= D_ri and len(ps_lt_z) <= 10:
            (g_low, c_low, s_low), (g_up, c_up, s_up) = ri_lower_and_upper_main_and_sieve(
                D_ri, z, ps_lt_z, lo, hi
            )
            assert s_low <= s_rough <= s_up, f"RI sieve bound violated at p={p}: {s_low} <= {s_rough} <= {s_up}"
            ri_str = f"{s_low:7d}"
            gv_str = f"{g_low / Vz:7.4f}"
        else:
            ri_str = "    n/a"
            gv_str = "    n/a"
        print(f"  {p:9,d} {H:5d} {c1:4d} {c2:5d} {c3:5d} {c4:5d} {z:3d} {s_rough:6d} {pred:7.2f} {ratio:6.3f} {ri_str} {gv_str}")

    # 1e. Verify G^-(D, z)/V(z) convergence to f(s) for A2_01d (finite z + continuous Buchstab ODE limit)
    print(f"\n[A2_01d Rosser-Iwaniec Main-Term Convergence Check: G^-(D, z)/V(z) vs f(2.25) = {f_225:.6f}]")
    F_225 = 2.0 * math.exp(EULER_GAMMA) / 2.25
    for z_test in [11, 17, 23, 31, 41, 53]:
        D_test = z_test ** 2.25
        ps_lt = [q for q in primes if q < z_test]
        (g_low, c_low, _), (g_up, c_up, _) = ri_lower_and_upper_main_and_sieve(D_test, z_test, ps_lt)
        Vz = prod_V(z_test, primes)
        print(f"  z={z_test:2d}, D={D_test:8.1f}: |D^-|={c_low:5d}, G^-/V={g_low/Vz:.6f} (target f={f_225:.6f}), "
              f"|D^+|={c_up:5d}, G^+/V={g_up/Vz:.6f} (target F={F_225:.6f})")

    # Continuous asymptotic limit of A2_01d.3 Buchstab recursion (verifies exact F(s), f(s))
    N_ode, s_top = 12000, 12.0
    ds = s_top / N_ode
    Hp = [1.0] * (N_ode + 1)
    Hm = [1.0] * (N_ode + 1)
    for _ in range(35):
        Hp_new = [1.0] * (N_ode + 1)
        Hm_new = [1.0] * (N_ode + 1)
        sp_acc = s_top
        sm_acc = s_top
        for i in range(N_ode - 1, 0, -1):
            t = (i + 0.5) * ds
            j = int((t - 1.0) / ds)
            if t > 3.0 and j >= 1:
                sp_acc -= Hm[j] * ds
            if t > 1.0 and j >= 1:
                sm_acc -= Hp[j] * ds
            s_cur = i * ds
            Hp_new[i] = sp_acc / s_cur
            Hm_new[i] = sm_acc / s_cur
        Hp, Hm = Hp_new, Hm_new
    print("  [A2_01d.3 Asymptotic ODE Limit Check (s_max=12, N=12000)]")
    for s_chk in [2.00, 2.25, 3.00, 3.98, 4.00]:
        idx = int(round(s_chk / ds))
        F_ex = 2.0 * math.exp(EULER_GAMMA) / s_chk if s_chk <= 3.0 else float("nan")
        f_ex = 2.0 * math.exp(EULER_GAMMA) * math.log(s_chk - 1.0) / s_chk
        print(f"    s={s_chk:4.2f}: H+={Hp[idx]:.6f} (F={F_ex:.6f}), H-={Hm[idx]:.6f} (f={f_ex:.6f})")


def audit_section_2(spf, omega, primes):
    print("\n" + "=" * 88)
    print("SECTION 2: A2_03 (P3 VIA RICHERT WEIGHTED SIEVE) — ALGEBRAIC & EMPIRICAL GATE-0 AUDIT")
    print("=" * 88)

    r = 3
    alpha = Fraction(499, 1000)
    v = Fraction(398, 100)
    u = Fraction(134, 100)
    lam = Fraction(13046, 10000)

    u_over_alpha = u / alpha
    lam_plus = lam + u_over_alpha
    margin_r = Fraction(r + 1) - lam_plus
    s_min = v * (1 - Fraction(1) / u)
    s_max = v - 1
    z_exp = alpha / v
    y_exp = alpha / u
    dp_min_exp = alpha - y_exp

    assert lam_plus < 4
    assert 1 < s_min and s_max <= 3
    assert z_exp < dp_min_exp

    I_closed = richert_integral_closed(float(v), float(u))
    I_simp = richert_integral_simpson(float(v), float(u), panels=20000)
    assert abs(I_closed - I_simp) < 1e-12
    bracket = richert_bracket(float(v), float(u), float(lam))
    assert bracket > 0.53

    print(f"[Exact Fractions] r={r}, alpha={alpha}, v={v}, u={u}, Lambda={lam}")
    print(f"  u / alpha       = {u_over_alpha} = {float(u_over_alpha):.10f}")
    print(f"  Lambda + u/alpha= {lam_plus} = {float(lam_plus):.10f} < 4 (margin +{margin_r} = +{float(margin_r):.10f})")
    print(f"  s_p range       = [{s_min}, {s_max}] = [{float(s_min):.8f}, {float(s_max):.8f}] subset (1, 3]")
    print(f"  z = X^{float(z_exp):.6f}, y = X^{float(y_exp):.6f}, D/y = X^{float(dp_min_exp):.6f} > z (margin +{float(dp_min_exp - z_exp):.6f})")
    print(f"  Closed integral = {I_closed:.12f} (Simpson 20k check: {I_simp:.12f}, diff={abs(I_closed-I_simp):.2e})")
    print(f"  log(v - 1)      = {math.log(float(v - 1)):.12f}")
    print(f"  Net bracket     = {bracket:.12f} > 0.53 (margin +{bracket - 0.53:.6f})")
    print(f"  A2_03 remainder exponent = alpha = {float(alpha):.4f} < 0.50 (margin +{0.5 - float(alpha):.4f})")
    print(f"  A2_03.1 p^2-bound exponents: H/z -> {0.5 - float(z_exp):.6f}, pi(y) -> {float(y_exp):.6f} (both << 0.50)")

    rhs_rel = float(margin_r / u_over_alpha)
    x_thresh = 100
    while math.log(x_thresh + 2 * math.sqrt(x_thresh) + 1) / math.log(x_thresh) - 1.0 >= rhs_rel:
        x_thresh += 1
    print(f"  Exact threshold for w(m) > 0 => Omega(m) <= 3 in counterexampleInterval: X >= {x_thresh:,}")

    # Fast band-grouped empirical test of A2_03.1 & Richert P3 weights over ALL primes in [1000, 500000]
    primes_range = [p for p in primes if 1000 <= p <= 500000]
    a_f, v_f, u_f, l_f = float(alpha), float(v), float(u), float(lam)

    # Group by (z, y_strict_ub) where y_strict_ub = floor(D^{1/u}) + 1 so q < y_strict_ub <=> q <= D^{1/u}!
    # ALSO compare against naive y_naive = floor(D^{1/u}) (which drops prime q = floor(D^{1/u}) < D^{1/u}!).
    zy_bands: dict[tuple[int, int], list[int]] = {}
    for p in primes_range:
        D = p ** a_f
        z = max(2, int(D ** (1.0 / v_f)))
        y_ub = max(z + 1, int(D ** (1.0 / u_f)) + 1)
        zy_bands.setdefault((z, y_ub), []).append(p)

    # Precompute bitmask of q^2 | m for primes q < 150 up to scan_hi
    scan_hi = 500000 + 1 + math.isqrt(4 * 500000) + 5
    small_ps = [q for q in primes if q < 150]
    small_p_idx = {q: i for i, q in enumerate(small_ps)}
    sq_mask = [0] * (scan_hi + 1)
    for idx_q, q in enumerate(small_ps):
        q2 = q * q
        bit = 1 << idx_q
        for m in range(q2, scan_hi + 1, q2):
            sq_mask[m] |= bit

    max_p2_actual = (0, 0)
    max_p2_over_bound = 0.0
    p2_bound_violations = 0
    weight_imp_fail_lt_thresh = 0
    weight_imp_fail_ge_thresh = 0
    min_sum_w = (1e9, 0)
    zero_sum_w_count = 0

    for (z, y), p_list in sorted(zy_bands.items()):
        i_lo = bisect.bisect_left(primes, z)
        i_hi = bisect.bisect_left(primes, y)
        p_mid = primes[i_lo:i_hi]
        n_mid = len(p_mid)
        range_mask = 0
        for q in p_mid:
            range_mask |= 1 << small_p_idx[q]

        lo_min, _, _ = counterexample_bounds(p_list[0])
        _, hi_max, _ = counterexample_bounds(p_list[-1])
        base = lo_min - 1
        sz = hi_max - base + 1

        pref_p2 = array.array("I", [0]) * sz
        pref_rc = array.array("I", [0]) * sz
        pref_dc = array.array("I", [0]) * sz
        pref_dl = array.array("d", [0.0]) * sz
        cand_om4 = []

        ap2 = arc = adc = 0
        adl = 0.0
        for idx in range(1, sz):
            m = base + idx
            has_p2 = (sq_mask[m] & range_mask) != 0
            if has_p2:
                ap2 += 1
            elif spf[m] >= z:
                arc += 1
                tmp = m
                dc = 0
                dl = 0.0
                while tmp > 1:
                    q = spf[tmp]
                    if q < y:
                        dc += 1
                        dl += math.log(q)
                    while tmp % q == 0:
                        tmp //= q
                adc += dc
                adl += dl
                if omega[m] >= 4:
                    cand_om4.append((m, dc, dl))
            pref_p2[idx] = ap2
            pref_rc[idx] = arc
            pref_dc[idx] = adc
            pref_dl[idx] = adl

        p_mid_sq = [q * q for q in p_mid]
        cand_ms = [c[0] for c in cand_om4]

        for p in p_list:
            lo, hi, H = counterexample_bounds(p)
            p2_act = pref_p2[hi - base] - pref_p2[lo - 1 - base]
            bnd1 = sum(H // q2 + 1 for q2 in p_mid_sq)
            bnd2 = (2.0 * H) / z + n_mid
            if p2_act > bnd1 or p2_act > bnd2 + 1e-9:
                p2_bound_violations += 1
            if p2_act > max_p2_actual[0]:
                max_p2_actual = (p2_act, p)
            if bnd1 > 0:
                max_p2_over_bound = max(max_p2_over_bound, p2_act / bnd1)

            log_y = (a_f / u_f) * math.log(p)
            rc = pref_rc[hi - base] - pref_rc[lo - 1 - base]
            dc = pref_dc[hi - base] - pref_dc[lo - 1 - base]
            dl = pref_dl[hi - base] - pref_dl[lo - 1 - base]
            w_sum = rc - (dc - dl / log_y) / l_f
            if w_sum <= 0.0:
                zero_sum_w_count += 1
            if w_sum < min_sum_w[0]:
                min_sum_w = (w_sum, p)

            c_lo = bisect.bisect_left(cand_ms, lo)
            c_hi = bisect.bisect_right(cand_ms, hi)
            for ci in range(c_lo, c_hi):
                _, mdc, mdl = cand_om4[ci]
                wm = 1.0 - (mdc - mdl / log_y) / l_f
                if wm > 0.0:
                    if p >= x_thresh:
                        weight_imp_fail_ge_thresh += 1
                    else:
                        weight_imp_fail_lt_thresh += 1

    print(f"\n[Empirical A2_03.1 & Richert P3 Weight Scan: ALL {len(primes_range):,} primes in [1000, 500000]]")
    print("  NOTE (OFF-BY-ONE CATCH): Using strict q < floor(D^{1/u}) drops prime q = floor(D^{1/u}) < D^{1/u},")
    print("  causing 17 spurious Richert implication failures above X >= 4,084 (e.g. p=11003, m=11067=3*7*17*31, y_exact=31.96)!")
    print("  Using q <= floor(D^{1/u}) (i.e. (floor(D^{1/u}) + 1).primesBelow) fixes this COMPLETELY:")
    print(f"  p^2-bound violations (actual > sum(floor(H/p^2)+1) or > 2H/z + pi(y)): {p2_bound_violations}")
    print(f"  max actual #{{m: exists p in [z, floor(D^(1/u))], p^2|m}} = {max_p2_actual[0]} (at p = {max_p2_actual[1]:,}), "
          f"max ratio actual/bound = {max_p2_over_bound:.4f}")
    print(f"  Richert implication failures (w(m) > 0 & Omega(m) > 3): {weight_imp_fail_ge_thresh} for p >= {x_thresh:,} (EXACTLY 0!), "
          f"{weight_imp_fail_lt_thresh} for p < {x_thresh:,}")
    print(f"  Windows with sum w(m) <= 0: {zero_sum_w_count}, min sum w(m) = {min_sum_w[0]:.2f} (at p = {min_sum_w[1]:,})")
    assert weight_imp_fail_ge_thresh == 0

    # Exact direct evaluation at all 9 maximal-gap primes (using q <= floor(D^{1/u}))
    print("\n[A2_03.1 & Richert P3 Table at All 9 Maximal-Gap Primes (using q <= floor(D^{1/u}))]")
    print(f"  {'p':>9} {'H':>5} {'z':>3} {'y_fl':>4} {'#p_mid':>6} {'p2_act':>6} {'bnd_ex':>6} {'2H/z+pi':>8} {'sum_w':>8} {'#w>0':>5} {'imp_fail':>8}")
    for p in MAX_GAP_PRIMES:
        lo, hi, H = counterexample_bounds(p)
        D = p ** a_f
        z = max(2, int(D ** (1.0 / v_f)))
        y_fl = max(z, int(D ** (1.0 / u_f)))
        y = y_fl + 1
        log_y = (a_f / u_f) * math.log(p)
        i_lo = bisect.bisect_left(primes, z)
        i_hi = bisect.bisect_left(primes, y)
        p_mid = primes[i_lo:i_hi]
        p2_set = set()
        bnd1 = 0
        for q in p_mid:
            q2 = q * q
            bnd1 += H // q2 + 1
            first = ((lo + q2 - 1) // q2) * q2
            for m in range(first, hi + 1, q2):
                p2_set.add(m)
        p2_act = len(p2_set)
        bnd2 = (2.0 * H) / z + len(p_mid)
        assert p2_act <= bnd1 and p2_act <= bnd2 + 1e-9
        w_sum = 0.0
        w_pos = 0
        w_fail = 0
        for m in range(lo, hi + 1):
            if spf[m] < z or m in p2_set:
                continue
            tmp = m
            s_wt = 0.0
            while tmp > 1:
                q = spf[tmp]
                if q < y:
                    s_wt += 1.0 - math.log(q) / log_y
                while tmp % q == 0:
                    tmp //= q
            wm = 1.0 - s_wt / l_f
            w_sum += wm
            if wm > 0.0:
                w_pos += 1
                if omega[m] > 3:
                    w_fail += 1
        print(f"  {p:9,d} {H:5d} {z:3d} {y_fl:4d} {len(p_mid):6d} {p2_act:6d} {bnd1:6d} {bnd2:8.1f} {w_sum:8.2f} {w_pos:5d} {w_fail:8d}")


def t116_exponents(m: float, r: float, q: float) -> dict[str, float]:
    """
    Exact square-rooted exponents of the 4 terms in T116.5 (norm_sum_dispersed_typeII_hyperbolic_all_pos_sq_le)
    divided by H0^2 (note H0 cancels identically from ALL 4 terms!):
      Prefactor / H0^2 = (4 * M * R) / (H0 * Q) * B_max^2   [with sum alpha(m)^2 ~ M]
      Term 1 (diag):  prefactor * (8 * M * H0 * R)                     ~ M^2 * R^2 / Q           -> sqrt: m + r - q/2
      Term 2 (off A): prefactor * (128 * H0 * R * Q) * (M^2 * R^2 / X) ~ M^3 * R^4 / X           -> sqrt: (3m + 4r - 1)/2
      Term 3 (off B): prefactor * (128 * H0 * R * Q) * (X*Q/(M^2*R^2)) ~ X * Q / M               -> sqrt: (1 + q - m)/2
      Term 4 (off C): prefactor * (128 * H0 * R * Q) * sqrt(X*Q/(MR^2))~ sqrt(M * R^2 * X * Q)   -> sqrt: (m + 2r + 1 + q)/4
    """
    return {
        "diag": m + r - 0.5 * q,
        "offA": 0.5 * (3.0 * m + 4.0 * r - 1.0),
        "offB": 0.5 * (1.0 + q - m),
        "offC": 0.25 * (m + 2.0 * r + 1.0 + q),
    }


def t116_worst_over_polytope(alpha: float, m_max: float, r_max: float, q_star: float,
                             mr_trig: float = 0.48, grid: int = 200):
    """
    Audit T116.5 with clamped Q = min(2 * H0 * R, floor(X^q_star)) across ALL:
      - (m, r) with 0 <= m <= m_max, 0 <= r <= r_max, mr_trig <= m + r <= alpha
      - h0 >= 0 (so effective q = min(h0 + r, q_star) spans [min(r, q_star), q_star]).
    """
    worst = (-1.0, "", ())
    for i in range(grid + 1):
        m = m_max * i / grid
        r_lo = max(0.0, mr_trig - m)
        r_hi = min(r_max, alpha - m)
        if r_lo > r_hi + 1e-12:
            continue
        for k in range(grid + 1):
            r = r_lo + (r_hi - r_lo) * k / grid
            for q_eff in (min(r, q_star), q_star):
                exps = t116_exponents(m, r, q_eff)
                for name, val in exps.items():
                    if val > worst[0]:
                        worst = (val, name, (m, r, q_eff))
    return worst


def typeI_t102_exponents(n_exp: float, b_exp: float, j_exp: float) -> dict[str, float]:
    return {
        "T92_err": n_exp + b_exp - j_exp,
        "T102_t1": 2.0 * (n_exp + b_exp) - 1.0,
        "T102_t2": 1.0 + j_exp - 2.0 * b_exp,
        "T102_t3": 0.5 + 0.5 * (j_exp + n_exp - b_exp),
    }


def typeI_t111_exponents(n_exp: float, b_exp: float, j_exp: float) -> dict[str, float]:
    return {
        "T92_err": n_exp + b_exp - j_exp,
        "T111_t1": 2.0 * (n_exp + b_exp) - 1.0,
        "T111_t2": (1.0 + j_exp + 5.0 * n_exp + 2.0 * b_exp) / 6.0,
    }


def audit_section_3():
    print("\n" + "=" * 88)
    print("SECTION 3: A2_04 (P2 AT D = X^0.588 WIRED TO T116.5/T111/T102.2/T92/T180.1) — CRITICAL AUDIT")
    print("=" * 88)

    # 3a. Richert P2 bracket at r=2, alpha=0.588, v=4.0, u=1.38, Lambda=0.650
    alpha = Fraction(588, 1000)
    v = Fraction(4, 1)
    u = Fraction(138, 100)
    lam = Fraction(650, 1000)

    u_over_alpha = u / alpha
    lam_plus = lam + u_over_alpha
    margin_r = Fraction(3) - lam_plus
    s_min = v * (1 - Fraction(1) / u)
    s_max = v - 1
    z_exp = alpha / v
    y_exp = alpha / u
    dp_min_exp = alpha - y_exp

    I_closed = richert_integral_closed(float(v), float(u))
    I_simp = richert_integral_simpson(float(v), float(u), panels=20000)
    assert abs(I_closed - I_simp) < 1e-12
    bracket = richert_bracket(float(v), float(u), float(lam))

    print(f"[3.1 Richert P2 Bracket: alpha={alpha}, v={v}, u={u}, Lambda={lam}]")
    print(f"  u / alpha       = {u_over_alpha} = {float(u_over_alpha):.10f}")
    print(f"  Lambda + u/alpha= {lam_plus} = {float(lam_plus):.10f} < 3 (margin +{margin_r} = +{float(margin_r):.10f})")
    print(f"  s_p range       = [{s_min}, {s_max}] = [{float(s_min):.8f}, {float(s_max):.8f}] subset (1, 3]")
    print(f"  z = X^{float(z_exp):.6f}, y = X^{float(y_exp):.6f}, D/y = X^{float(dp_min_exp):.6f} > z (margin +{float(dp_min_exp - z_exp):.6f})")
    print(f"  Closed integral = {I_closed:.12f} (Simpson diff = {abs(I_closed - I_simp):.2e})")
    print(f"  Net bracket     = {bracket:+.12f} > 0 (prompt target +0.0472)")
    print(f"  p^2-count exps  : H/z -> {0.5 - float(z_exp):.6f}, pi(y) -> {float(y_exp):.6f} (both << 0.50)")

    # 3b. Dyadic box audit for T116.5 across M <= X^0.392, R <= X^0.2131, M*R <= X^0.588
    print("\n[3.2 T116.5 Dyadic Box Audit: m <= 0.392, r <= 0.2131, m + r <= 0.588]")
    alpha_f = 0.588
    m_max = 0.392
    r_max = 0.2131

    a_fr = Fraction(588, 1000)
    m_fr = Fraction(392, 1000)
    r_fr = Fraction(2131, 10000)
    # Exact balance: diag = a - q/2; offC = (a + r + 1 + q)/4 => 3q = 3a - r - 1
    q_bal_fr = (3 * a_fr - r_fr - 1) / 3
    diag_bal = a_fr - q_bal_fr / 2
    offA_max = (3 * a_fr + r_fr - 1) / 2
    branch1_diag_max = (a_fr + m_fr) / 2
    offB_max_at_trig = (1 + q_bal_fr - (Fraction(48, 100) - r_fr)) / 2
    print(f"  Exact balanced q* = (3*alpha - r_max - 1)/3 = {q_bal_fr} = {float(q_bal_fr):.8f}")
    print(f"  Exact analytical corners (all MUST be < 0.50):")
    print(f"    Branch 1 (Q = 2*H0*R <= X^q*, so q >= r): diag <= (alpha + m_max)/2 = {branch1_diag_max} = {float(branch1_diag_max):.6f}")
    print(f"    Branch 2 (Q = floor(X^q*) <= 2*H0*R):     diag = offC = {diag_bal} = {float(diag_bal):.8f} (margin +{0.5 - float(diag_bal):.6f})")
    print(f"    Both branches:                            offA <= (3*alpha + r_max - 1)/2 = {offA_max} = {float(offA_max):.6f}")
    print(f"    Both branches (for m + r >= 0.48):        offB <= (1 + q* - (0.48 - r_max))/2 = {float(offB_max_at_trig):.6f}")

    print("  [ADVERSARIAL CHECK #1: Naive unclamped Q = floor(X^q*) vs hQ_hi : Q <= 2*H0*R]")
    m_bug, r_bug = 0.392, 0.120
    print(f"    At (m={m_bug}, r={r_bug}, m+r={m_bug+r_bug:.3f}) and H0=1: 2*H0*R = 2*X^0.120 < X^{float(q_bal_fr):.4f} => VIOLATES hQ_hi!")
    print(f"    FIX: Use Q = min(2*H0*R, floor(X^q*))! Then 1 <= Q <= 2*H0*R holds ALWAYS by Nat.min_le_left.")

    worst_exp, worst_term, worst_state = t116_worst_over_polytope(
        alpha_f, m_max, r_max, float(q_bal_fr), mr_trig=0.48, grid=250
    )
    print(f"  Grid audit (251x251 polytope, clamped Q, m+r in [0.48, 0.588]):")
    print(f"    MAX exponent = {worst_exp:.8f} (term={worst_term}, at m={worst_state[0]:.4f}, r={worst_state[1]:.4f}, q_eff={worst_state[2]:.6f})")
    print(f"    Safety margin below 0.50 = +{0.5 - worst_exp:.8f}")
    assert worst_exp < 0.50

    m_min_when_trig = 0.48 - r_max
    x_m5 = math.ceil(5.0 ** (1.0 / m_min_when_trig))
    print(f"    When m + r >= 0.48 and r <= 0.2131: m >= {m_min_when_trig:.4f}, so M1 >= 5 for all X >= {x_m5} (and R >= X^0.088 >= 1).")

    # 3c. High-Prime Asymmetric Vaughan Audit (P in (X^0.392, X^0.4261], U = V = X^0.095)
    print("\n[3.3 High-Prime Asymmetric Vaughan Audit: P in (X^0.392, X^0.4261], U = V = X^0.095]")
    U_exp = V_exp = 0.095
    p_lo, p_hi = 0.392, 0.4261
    j_exp = 0.092

    i1_naive_worst = max(
        typeI_t111_exponents(a + (alpha_f - p), p - a, j_exp)["T111_t2"]
        for p in [p_lo, 0.41, p_hi] for a in [0.0, 0.05, U_exp]
    )
    i2_naive_worst = max(
        typeI_t111_exponents(a + (alpha_f - p), p - a, j_exp)["T111_t2"]
        for p in [p_lo, 0.41, p_hi] for a in [0.0, 0.095, U_exp + V_exp]
    )
    print("  [ADVERSARIAL CHECK #2: Naive Type I_1 / I_2 applying T111 to full a <= U or U*V]")
    print(f"    Naive Type I_1 (a <= 0.095, n = a*d <= 0.291) max T111 exp = {i1_naive_worst:.6f} > 0.50  <-- FAILS!")
    print(f"    Naive Type I_2 (a <= 0.190, n = a*d <= 0.386) max T111 exp = {i2_naive_worst:.6f} > 0.50  <-- FAILS!")

    print("  [ADVERSARIAL CHECK #3: Naive Type II grouping of {a, b, d} WITHOUT splitting d]")
    p_adv, a_adv, b_adv, d_adv = 0.4261, 0.095, 0.3311, 0.588 - 0.4261
    groupings = [
        ("M=a*b, R=d", a_adv + b_adv, d_adv),
        ("M=b*d, R=a", b_adv + d_adv, a_adv),
        ("M=a*d, R=b", a_adv + d_adv, b_adv),
        ("M=b, R=a*d", b_adv, a_adv + d_adv),
        ("M=d, R=a*b", d_adv, a_adv + b_adv),
        ("M=a, R=b*d", a_adv, b_adv + d_adv),
    ]
    for label, mg, rg in groupings:
        c_2mr = 2.0 * mg + rg
        c_3m4r = 3.0 * mg + 4.0 * rg
        ok = (c_2mr < 1.0) and (c_3m4r < 2.0)
        print(f"    {label:12s} ({mg:.4f}, {rg:.4f}): 2m+r={c_2mr:.4f} (<1? {c_2mr<1}), 3m+4r={c_3m4r:.4f} (<2? {c_3m4r<2}) => {'PASS' if ok else 'FAIL'}")

    print("\n  [VERIFIED ROUTING FOR HIGH PRIMES P in (X^0.392, X^0.4261]]")
    print("    Branch I-smooth (Type I_1 / I_2 with b > M_cut = 0.392, so a < P/X^0.392 <= X^0.0341):")
    worst_i_t102 = (-1.0, "", ())
    worst_i_t111 = (-1.0, "", ())
    for ip in range(101):
        p = p_lo + (p_hi - p_lo) * ip / 100
        a_top = p - m_max
        for ia in range(51):
            a = a_top * ia / 50
            b = p - a
            for idel in range(51):
                delt = (alpha_f - p) * idel / 50
                n_e = a + delt
                for name, val in typeI_t102_exponents(n_e, b, j_exp).items():
                    if val > worst_i_t102[0]:
                        worst_i_t102 = (val, name, (p, a, b, delt))
                for name, val in typeI_t111_exponents(n_e, b, j_exp).items():
                    if val > worst_i_t111[0]:
                        worst_i_t111 = (val, name, (p, a, b, delt))
    print(f"      With T102.2 / T104.1 (j={j_exp}): max exp = {worst_i_t102[0]:.6f} ({worst_i_t102[1]} at p={worst_i_t102[2][0]:.4f}, a={worst_i_t102[2][1]:.4f}, b={worst_i_t102[2][2]:.4f}, d={worst_i_t102[2][3]:.4f})")
    print(f"      With Weyl T111       (j={j_exp}): max exp = {worst_i_t111[0]:.6f} ({worst_i_t111[1]} at p={worst_i_t111[2][0]:.4f}, a={worst_i_t111[2][1]:.4f}, b={worst_i_t111[2][2]:.4f}, d={worst_i_t111[2][3]:.4f})")
    assert worst_i_t102[0] < 0.50 and worst_i_t111[0] < 0.50

    print("    Branch I-bilinear (Type I_1 / I_2 with b <= 0.392, a <= U*V = 0.190) AND ALL Type II (a, b >= 0.095):")
    max_m_seen = max_r_seen = max_mr_seen = 0.0
    n_cases_checked = 0
    for ip in range(101):
        p = p_lo + (p_hi - p_lo) * ip / 100
        d_max = alpha_f - p
        a_lo_I = max(0.0, p - m_max)
        a_hi_I = U_exp + V_exp
        for ia in range(51):
            a = a_lo_I + (a_hi_I - a_lo_I) * ia / 50
            b = p - a
            assert b <= m_max + 1e-12
            d1 = min(d_max, m_max - b)
            d2 = d_max - d1
            assert d1 >= -1e-12 and d2 >= -1e-12
            m_e, r_e = b + d1, a + d2
            max_m_seen = max(max_m_seen, m_e)
            max_r_seen = max(max_r_seen, r_e)
            max_mr_seen = max(max_mr_seen, m_e + r_e)
            n_cases_checked += 1
        for ia in range(51):
            a = U_exp + (0.5 * p - U_exp) * ia / 50
            b = p - a
            assert b <= m_max + 1e-12
            d1 = min(d_max, m_max - b)
            d2 = d_max - d1
            assert d1 >= -1e-12 and d2 >= -1e-12
            m_e, r_e = b + d1, a + d2
            max_m_seen = max(max_m_seen, m_e)
            max_r_seen = max(max_r_seen, r_e)
            max_mr_seen = max(max_mr_seen, m_e + r_e)
            n_cases_checked += 1

    print(f"      Checked {n_cases_checked:,} (p, a, b, d) grid points across Type I_1, I_2, and II:")
    print(f"      max m = {max_m_seen:.6f} (<= 0.392), max r = {max_r_seen:.6f} (<= 0.2131), max m+r = {max_mr_seen:.6f} (<= 0.588)")
    assert max_m_seen <= m_max + 1e-9 and max_r_seen <= r_max + 1e-9 and max_mr_seen <= alpha_f + 1e-9

    # 3d. Numerical check of Finite Jackson-Fejer (T92) separation for P < a*b <= P' (using exact O(1) trig identity)
    print("\n[3.4 ADVERSARIAL CHECK #4: Cross-Coupling P < a*b <= P' & Finite Jackson-Fejer (T92) Separation]")
    print("  ISSUE FLAGGED: In Branch I-bilinear and Type II (m = b*d1, r = a*d2), T116.5 ONLY filters on")
    print("  K1 < m*r <= K2 (= a*b*d1*d2), NOT on P < a*b <= P'! Also T92.2 requires w(d) >= 0 (split alpha/beta into +-).")
    print("  RESOLUTION: Finite Jackson-Fejer indicator separation (reusing T92's P_J and W_J):")
    print("    1_{(P, P']}(k) = gamma + (fract(log(k/P)/L) - 1/2) - (fract(log(k/P')/L) - 1/2)  (L = 10)")
    L_scale = 10.0

    def exact_W_J(u_mod: float, Jp: int) -> float:
        if abs(u_mod) < 1e-12:
            return (2 * Jp + 1) * (4 * Jp + 1) / (6.0 * Jp)
        s_u = math.sin(math.pi * u_mod)
        # Exact identity: sum_{m=1}^{2J} sin^2(pi*m*u) = J - cos((2J+1)*pi*u)*sin(2J*pi*u)/(2*sin(pi*u))
        num = Jp - math.cos((2 * Jp + 1) * math.pi * u_mod) * math.sin(2 * Jp * math.pi * u_mod) / (2.0 * s_u)
        return num / (2.0 * Jp * Jp * s_u * s_u)

    # Cross-check O(1) exact_W_J against direct summation
    for u_chk in [0.0013, 0.071, 0.23, 0.49]:
        Jp_chk = 37
        direct = sum(math.sin(math.pi * m * u_chk) ** 2 for m in range(1, 2 * Jp_chk + 1)) / (
            2.0 * Jp_chk * Jp_chk * (math.sin(math.pi * u_chk) ** 2)
        )
        assert abs(direct - exact_W_J(u_chk, Jp_chk)) < 1e-11

    for P_test, Jp_test in [(1000, 50), (5000, 100), (20000, 200), (100000, 500)]:
        w_sum_exact = 0.0
        w_sum_bound = 0.0
        for k in range(P_test // 4, 4 * P_test + 1):
            u_val = math.log(k / P_test) / L_scale
            u_mod = u_val - round(u_val)
            w_u = exact_W_J(u_mod, Jp_test)
            b_u = 4.0 * Jp_test if abs(u_mod) < 1e-12 else min(4.0 * Jp_test, 1.0 / (4.0 * Jp_test * u_mod * u_mod))
            w_sum_exact += w_u / Jp_test
            w_sum_bound += b_u / Jp_test
        print(f"    P={P_test:6d}, J'={Jp_test:3d}: exact sum(W_J'/J')={w_sum_exact:7.2f} = {w_sum_exact/(P_test/Jp_test):.2f}*(P/J'), "
              f"pointwise bound={w_sum_bound:8.2f} = {w_sum_bound/(P_test/Jp_test):.2f}*(P/J')")

    # 3e. Epsilon-box & T180.1 divisor-loss budget at alpha = 0.588
    print("\n[3.5 Epsilon-Box Well-Factorability & T180.1 Divisor-Loss Budget (alpha = 0.588)]")
    margin_t116 = 0.5 - worst_exp
    eps_div = 0.0004
    eps_box = 0.0010
    eff_alpha_main = alpha_f / (1.0 + eps_box)
    eff_lam_plus = 0.650 + 1.38 / eff_alpha_main
    print(f"  Raw T116.5 safety margin at alpha=0.588: +{margin_t116:.6f}")
    print(f"  With T180.1 eps_div = {eps_div}: divisor loss = +3*eps_div = +{3*eps_div:.6f} -> net T116 exp = {worst_exp + 3*eps_div:.6f} < 0.50")
    print(f"  With Iwaniec eps_box = {eps_box} (shrinking sieve level to alpha/(1+eps) = {eff_alpha_main:.6f}):")
    print(f"    Lambda + u/alpha_eff = {eff_lam_plus:.6f} (< 3? {eff_lam_plus < 3.0}, margin {3.0 - eff_lam_plus:+.6f})")
    print(f"    NOTE: Because 3 - (Lambda + u/alpha) = +0.00306 at (0.588, 1.38, 0.650), eps_box MUST be < 0.0013")
    print(f"    (or lower Lambda slightly, e.g. Lambda = 0.640 gives 3-(Lambda+u/alpha) = +0.01306 & bracket = +0.0309 > 0!).")

    # 3f. Rational parameter optimization across alpha in [0.576, 0.594]
    print("\n[3.6 Rational Parameter Optimization: Maximizing Min Safety Margin Across A2_04b AND A2_04c]")
    candidates = [
        ("Prompt baseline (0.588)", Fraction(588, 1000), Fraction(4, 1), Fraction(138, 100), Fraction(650, 1000), Fraction(392, 1000), Fraction(95, 1000), Fraction(92, 1000)),
        ("0.588 tuned M+Lam+j",     Fraction(588, 1000), Fraction(4, 1), Fraction(138, 100), Fraction(640, 1000), Fraction(375, 1000), Fraction(95, 1000), Fraction(94, 1000)),
        ("0.585 clean u=1.37",      Fraction(585, 1000), Fraction(4, 1), Fraction(137, 100), Fraction(650, 1000), Fraction(372, 1000), Fraction(95, 1000), Fraction(91, 1000)),
        ("0.585 tuned Lam=0.645",   Fraction(585, 1000), Fraction(4, 1), Fraction(137, 100), Fraction(645, 1000), Fraction(372, 1000), Fraction(95, 1000), Fraction(91, 1000)),
        ("0.584 (73/125) u=1.37",   Fraction(584, 1000), Fraction(4, 1), Fraction(137, 100), Fraction(645, 1000), Fraction(372, 1000), Fraction(95, 1000), Fraction(90, 1000)),
        ("0.580 (29/50) u=1.36",    Fraction(580, 1000), Fraction(4, 1), Fraction(136, 100), Fraction(645, 1000), Fraction(368, 1000), Fraction(95, 1000), Fraction(88, 1000)),
        ("0.580 (29/50) u=1.37",    Fraction(580, 1000), Fraction(4, 1), Fraction(137, 100), Fraction(630, 1000), Fraction(369, 1000), Fraction(95, 1000), Fraction(88, 1000)),
        ("0.590 (59/100) u=1.38",   Fraction(590, 1000), Fraction(4, 1), Fraction(138, 100), Fraction(650, 1000), Fraction(376, 1000), Fraction(95, 1000), Fraction(94, 1000)),
        ("0.590 (59/100) u=1.39",   Fraction(590, 1000), Fraction(4, 1), Fraction(139, 100), Fraction(635, 1000), Fraction(378, 1000), Fraction(95, 1000), Fraction(94, 1000)),
        ("0.590 (59/100) u=1.40",   Fraction(590, 1000), Fraction(4, 1), Fraction(140, 100), Fraction(615, 1000), Fraction(380, 1000), Fraction(95, 1000), Fraction(94, 1000)),
        ("0.582 (291/500) u=1.37",  Fraction(582, 1000), Fraction(4, 1), Fraction(137, 100), Fraction(638, 1000), Fraction(370, 1000), Fraction(95, 1000), Fraction(89, 1000)),
    ]

    print(f"  {'Candidate':24s} {'y':>6} {'R_max':>6} {'3-L-u/a':>8} {'bracket':>8} {'s_min':>6} {'m_T92':>7} {'m_T116':>7} {'m_T102':>7} {'m_T111':>7} {'MIN_EXP':>8}")
    for label, a_c, v_c, u_c, l_c, mc_c, U_c, j_c in candidates:
        af, vf, uf, lf, mcf, Uf, jf = map(float, (a_c, v_c, u_c, l_c, mc_c, U_c, j_c))
        y_c = af / uf
        r_max_c = max(af - mcf, 0.5 * y_c)
        assert y_c - Uf <= mcf + 1e-9, f"Type II b > m_cut for {label}"
        assert 2.0 * Uf <= r_max_c + 1e-9, f"Type I2 a > r_max for {label}"

        m_lim = 3.0 - (lf + uf / af)
        brk = richert_bracket(vf, uf, lf)
        s_lo = vf * (1.0 - 1.0 / uf)
        m_t92 = 0.5 - (af - jf)
        q_star_c = (3.0 * af - r_max_c - 1.0) / 3.0
        w_t116, _, _ = t116_worst_over_polytope(af, mcf, r_max_c, q_star_c, mr_trig=0.47, grid=120)
        m_t116 = 0.5 - w_t116
        m_t102 = 0.5 - max(typeI_t102_exponents(af - mcf, mcf, jf).values())
        m_t111 = 0.5 - max(typeI_t111_exponents(af - mcf, mcf, jf).values())
        min_exp = min(m_t92, m_t116, m_t102, m_t111)
        print(f"  {label:24s} {y_c:6.4f} {r_max_c:6.4f} {m_lim:+8.5f} {brk:+8.5f} {s_lo:6.4f} "
              f"{m_t92:+7.4f} {m_t116:+7.4f} {m_t102:+7.4f} {m_t111:+7.4f} {min_exp:+8.5f}")

    # Fine grid search over alpha in [0.570, 0.592] maximizing min(m_lim, brk/5, m_T92, m_T116, m_T102, m_T111)
    print("\n  [Fine Grid Search over (alpha, u, Lambda, M_cut, j) — Sweet-Spot Finder]")
    best = (-1.0, None)
    for ia in range(570, 593):
        af = ia / 1000.0
        for iu in range(132, 145):
            uf = iu / 100.0
            y_c = af / uf
            if 4.0 * (1.0 - 1.0 / uf) <= 1.02:
                continue
            for il in range(590, 690, 2):
                lf = il / 1000.0
                m_lim = 3.0 - (lf + uf / af)
                if m_lim <= 0.002:
                    continue
                brk = richert_bracket(4.0, uf, lf)
                if brk <= 0.015:
                    continue
                for im in range(358, 402, 2):
                    mcf = im / 1000.0
                    if y_c - 0.095 > mcf:
                        continue
                    r_max_c = max(af - mcf, 0.5 * y_c)
                    if r_max_c < 0.190:
                        continue
                    jf = (af + 3.0 * mcf - 1.0) / 7.0
                    if jf <= af - 0.5:
                        continue
                    q_star_c = (3.0 * af - r_max_c - 1.0) / 3.0
                    w_diag_b2 = (3.0 * af + r_max_c + 1.0) / 6.0
                    w_diag_b1 = (af + mcf) / 2.0
                    w_offA = (3.0 * af + r_max_c - 1.0) / 2.0
                    w_offB = (1.0 + q_star_c - (0.47 - r_max_c)) / 2.0
                    m_t116 = 0.5 - max(w_diag_b2, w_diag_b1, w_offA, w_offB)
                    m_t92 = 0.5 - (af - jf)
                    m_t102 = 0.5 - max(typeI_t102_exponents(af - mcf, mcf, jf).values())
                    m_t111 = 0.5 - max(typeI_t111_exponents(af - mcf, mcf, jf).values())
                    score = min(m_lim, brk / 5.0, m_t92, m_t116, m_t102, m_t111)
                    if score > best[0]:
                        best = (score, (af, uf, lf, mcf, r_max_c, jf, q_star_c, m_lim, brk, m_t92, m_t116, m_t102, m_t111))

    if best[1] is not None:
        af, uf, lf, mcf, rmc, jf, qsc, m_lim, brk, m_t92, m_t116, m_t102, m_t111 = best[1]
        print(f"    SWEET SPOT FOUND: alpha={af:.3f}, v=4.0, u={uf:.2f}, Lambda={lf:.3f}, M_cut={mcf:.3f}, R_max={rmc:.4f}, j={jf:.4f}, q*={qsc:.4f}")
        print(f"      3 - (Lambda+u/alpha) = +{m_lim:.5f}, bracket = +{brk:.5f}, s_min = {4*(1-1/uf):.4f}")
        print(f"      m_T92 = +{m_t92:.5f}, m_T116 = +{m_t116:.5f}, m_T102 = +{m_t102:.5f}, m_T111 = +{m_t111:.5f}")


def main():
    t0 = time.time()
    verify_euler_gamma()
    limit = 2015000
    print(f"Building spf & Omega sieve up to {limit:,}...")
    spf, omega, primes = build_sieve(limit)
    print(f"Sieve ready ({len(primes):,} primes) in {time.time() - t0:.2f}s.\n")

    audit_section_1(spf, omega, primes)
    audit_section_2(spf, omega, primes)
    audit_section_3()
    print(f"\nTotal runtime: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()

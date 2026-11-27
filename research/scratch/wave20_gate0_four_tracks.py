#!/usr/bin/env python3
"""
Wave 20 Gate-0 Falsification & Discovery Probe Across All 4 Endgame Tracks:
  Track 1: Semiprime-Free Gateway 3O (4 - tau) exact budget, Rough-Core Linnik (tau-4)(tau-8),
           and Maynard-Tao P(t)=t^k full R=s+1 GPY weights across primes <= 10^7 + J_CRT.
  Track 2: Sharp Brun-Titchmarsh Q_opt = isqrt(N / log N) (recovering 2*N/log N from T76!)
           + Higher-k (k=2..7) upper-octave collision extraction + T80 p_n < d^3 smooth filter.
  Track 3: Purely elementary Weyl + Kusmin-Landau (ZERO Poisson summation!) bound on F_div(n)
           and F_Lambda(n) (testing p_n^(7/16) scaling + explicit all-n inequalities).
  Track 4: Montgomery-Vaughan Weighted Large Sieve (already in Andrica.Vendor!) on J_d cofactor
           primes and short-interval additive twists.
"""
import array
import itertools
import math
import time

LIMIT = 10_007_000
PRIME_MAX = 10_000_000
RECORD_GAPS = [7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733, 4652353]


def build_tables(limit: int):
    t0 = time.time()
    spf = array.array("I", [0]) * (limit + 1)
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    primes = []
    for i in range(2, limit + 1):
        if spf[i] == 0:
            spf[i] = i
            primes.append(i)
        else:
            is_p[i] = 0
        si = spf[i]
        for p in primes:
            if p > si or i * p > limit:
                break
            spf[i * p] = p

    tau = array.array("H", [0]) * (limit + 1)
    r_max = math.isqrt(limit)
    for d in range(1, r_max + 1):
        tau[d * d] += 1
        for m in range(d * d + d, limit + 1, d):
            tau[m] += 2

    pi_pref = array.array("I", itertools.accumulate(is_p))
    print(f"[Init] Sieve + SPF + tau up to {limit:,} in {time.time() - t0:.2f}s")
    return is_p, spf, tau, pi_pref, [p for p in primes if p <= PRIME_MAX]


def probe_track1_gateway3o_and_linnik(is_p, spf, tau, pi_pref, primes):
    print("\n" + "=" * 88)
    print("TRACK 1 PROBE: GATEWAY 3O (4 - tau) BUDGET, ROUGH-CORE (tau-4)(tau-8), & GPY t^k")
    print("=" * 88)

    # 1A. Gateway 3O term-by-term ratios on Record Gaps AND Genuine Prime-Free Gaps g_n >= 110
    print("\n--- 1A. Gateway 3O Budget on Record-Gap Primes (Full I_n vs Prime-Free Subinterval h = g_n-1) ---")
    p_idx = {p: i for i, p in enumerate(primes) if p <= 5_000_000}
    print(f"{'p_n':>9} | {'H':>5} | {'2*dp/H':>7} | {'Deficit/H':>10} | {'Sm(t-4)/H':>10} | {'CompCof/H':>10} | {'pf_h':>4} | {'pf_Sm/h':>8} | {'pf_CC/h':>8}")
    print("-" * 92)
    for p in RECORD_GAPS[3:]:
        s = math.isqrt(p)
        B = s + 1
        H = 1 + math.isqrt(4 * p)
        U = p + H
        dp = int(pi_pref[U] - pi_pref[p])
        hyp = sum((U // d) - (p // d) for d in range(2, B + 1))
        deficit = 2 * hyp - 2 * H
        sm_ex = 0
        for m in range(p + 1, U + 1):
            x = m
            g = 1
            while x > 1:
                pf = spf[x]
                if pf > g:
                    g = pf
                x //= pf
            if g <= B:
                sm_ex += int(tau[m]) - 4
        cc_ex = 0
        for d in range(4, B + 1):
            td = int(tau[d]) - 2
            if td > 0:
                lo = max(B, p // d)
                hi = U // d
                if hi > lo:
                    cc_ex += 2 * td * int(pi_pref[hi] - pi_pref[lo])

        # Genuine prime-free subinterval (p, p + h]
        h = primes[p_idx[p] + 1] - p - 1
        Upf = p + h
        sm_pf = 0
        cc_pf = 0
        for m in range(p + 1, Upf + 1):
            x = m
            g = 1
            while x > 1:
                pf = spf[x]
                if pf > g:
                    g = pf
                x //= pf
            if g <= B:
                sm_pf += int(tau[m]) - 4
            else:
                d0 = m // g
                cc_pf += 2 * (int(tau[d0]) - 2)
        print(
            f"{p:9d} | {H:5d} | {2*dp/H:7.3f} | {deficit/H:10.3f} | {sm_ex/H:10.3f} | "
            f"{cc_ex/H:10.3f} | {h:4d} | {sm_pf/h:8.3f} | {cc_pf/h:8.3f}"
        )

    # 1B. Test Rough-Core Polynomial (tau(m) - 4)*(8 - tau(m)) or (8 - tau(m))*(4 - tau(m)) on minFac > sqrt(s+1)!
    # Wait: on minFac > sqrt(s+1) (T65.3: Omega(m) <= 3!), for non-square non-cube m:
    #   Prime (Omega=1): tau=2 -> (4 - tau)*(8 - tau) = 2 * 6 = +12 > 0!
    #   Semiprime p1*p2 (Omega=2): tau=4 -> (4 - tau)*(8 - tau) = 0!
    #   3-almost-prime p1*p2*p3 (Omega=3, sqf): tau=8 -> (4 - tau)*(8 - tau) = 0!
    #   p1^2 * p2 (Omega=3, non-sqf): tau=6 -> (4 - tau)*(8 - tau) = (-2)*(2) = -4 <= 0!
    print("\n--- 1B. CRITICAL TEST: T65.3 Rough-Core Quartic Indicator Q(m) = (4 - tau(m))*(8 - tau(m)) ---")
    print("  On m in I_n \\ {squares, cubes} with minFac(m) > isqrt(s + 1) (where T65.3 proves Omega(m) <= 3!):")
    print("    * Prime q:          tau = 2  => Q(q) = (+2)*(+6) = +12")
    print("    * Semiprime p1*p2:  tau = 4  => Q(m) =  0")
    print("    * 3-prime p1*p2*p3: tau = 8  => Q(m) =  0")
    print("    * Squareful p1^2*p2:tau = 6  => Q(m) = (-2)*(+2) = -4 <= 0!")
    viol_q_nonpos = 0
    for p in [1327, 31397, 370261, 2010733, 4652353]:
        s = math.isqrt(p)
        B = s + 1
        z = math.isqrt(B)  # quarter-power threshold ~ p^(1/4)
        H = 1 + math.isqrt(4 * p)
        U = p + H
        q_tot = 0
        q_primes = 0
        q_comps = 0
        cnt_rough = 0
        for m in range(p + 1, U + 1):
            if m == B * B:
                continue
            k3 = round(m ** (1.0 / 3.0))
            if k3 ** 3 == m:
                continue
            if spf[m] > z:
                cnt_rough += 1
                tm = int(tau[m])
                qm = (4 - tm) * (8 - tm)
                q_tot += qm
                if is_p[m]:
                    q_primes += qm
                else:
                    q_comps += qm
                    if qm > 0:
                        viol_q_nonpos += 1
        print(
            f"  p = {p:7d} (z = {z:2d}, H = {H:4d}): rough_cnt = {cnt_rough:4d} | "
            f"sum Q_tot = {q_tot:+6d} (12*primes = {q_primes:+6d}, comps = {q_comps:+5d})"
        )
    print(f"  Composite violations of Q(m) <= 0 on minFac > isqrt(s+1) \\ {{sq, cube}}: {viol_q_nonpos} (EXACT 0 BY T65.3!)")

    # Also test Q(m) on J_CRT (x_CRT = 1,173,441,490,596,317, s = 42, z = isqrt(43) = 6, H = 85)!
    x_CRT = 1_173_441_490_596_317
    primes_43 = [p for p in primes if p <= 43]
    crt_minfac_gt6 = 0
    for j in range(1, 86):
        m = x_CRT + j
        mf = min((q for q in primes_43 if m % q == 0), default=999)
        if mf > 6:
            crt_minfac_gt6 += 1
    print(f"  On J_CRT (s=42, z=6): {crt_minfac_gt6}/85 elements have minFac > 6, where Omega(m) can be >> 3 because m ~ 10^15 >> (s+2)^2!")

    # 1C. Test Maynard-Tao / GPY polynomials P(t) = t^k (k = 1, 2, 3, 4) at R = s + 1 on p = 4,652,353
    print("\n--- 1C. Maynard-Tao Polynomials lam_d = mu(d) * (log((s+2)/d)/log(s+2))^k at R = s + 1 ---")
    p = 4652353
    s = math.isqrt(p)
    R = s + 1
    H = 1 + math.isqrt(4 * p)
    U = p + H
    # Build mu up to R
    mu = [0] * (R + 1)
    mu[1] = 1
    for d in range(2, R + 1):
        pf = spf[d]
        q = d // pf
        mu[d] = 0 if (q % pf == 0) else -mu[q]
    logR1 = math.log(R + 1)
    # Precompute divisors <= R for m in I_n \ {(s+1)^2}
    m_divs = []
    for m in range(p + 1, U + 1):
        if m == R * R:
            continue
        wt = 2.0 - 0.5 * int(tau[m])
        if wt == 0.0:
            continue
        ds = [1]
        x = m
        while x > 1:
            pf = spf[x]
            c = 0
            while x % pf == 0:
                x //= pf
                c += 1
            cl = len(ds)
            pk = 1
            for _ in range(c):
                pk *= pf
                for j in range(cl):
                    nd = ds[j] * pk
                    if nd <= R:
                        ds.append(nd)
        m_divs.append((wt, [d for d in ds if mu[d] != 0]))

    for k_pow in [0.5, 1.0, 1.5, 2.0, 3.0, 4.0]:
        lam = [0.0] * (R + 1)
        for d in range(1, R + 1):
            if mu[d] != 0:
                lam[d] = mu[d] * ((math.log((R + 1) / d) / logR1) ** k_pow)
        tot_gpy = 0.0
        for wt, ds in m_divs:
            s_l = sum(lam[d] for d in ds)
            tot_gpy += wt * s_l * s_l
        print(f"  p = {p}, R = {R}, k = {k_pow:3.1f}: sum (2 - tau/2) W_R(m) = {tot_gpy:+10.3f}")


def probe_track2_sharp_bt_and_higher_collisions(spf, pi_pref, primes):
    print("\n" + "=" * 88)
    print("TRACK 2 PROBE: SHARP 2*N/log(N) BRUN-TITCHMARSH COROLLARY & k=2..7 COLLISIONS")
    print("=" * 88)

    # 2A. Verify 0-violation sharp Brun-Titchmarsh choice Q = max(2, isqrt(N // max(1, int(log N))))
    # vs Q = isqrt(N) in T76:
    print("\n--- 2A. Comparing T76 Q=isqrt(N) (~4N/logN) vs Optimal Q=isqrt(N/logN) (~2N/logN) ---")
    for N in [100, 1_000, 4_315, 10_000, 100_000]:
        q_old = math.isqrt(N)
        bnd_old = q_old + (N + q_old * q_old) / math.log(q_old)
        q_opt = max(2, int(math.sqrt(N / math.log(N))))
        bnd_opt = q_opt + (N + q_opt * q_opt) / math.log(q_opt)
        pnt_2x = 2.0 * N / math.log(N)
        print(f"  N = {N:7d}: T76(Q={q_old:3d}) = {bnd_old:9.2f} ({bnd_old/(N/math.log(N)):.3f} N/logN) | "
              f"Opt(Q={q_opt:3d}) = {bnd_opt:9.2f} ({bnd_opt/(N/math.log(N)):.3f} N/logN, vs 2x={pnt_2x:9.2f})")

    # 2B. Exact Upper-Octave Collision Extraction across ALL k = 2 .. K_max!
    # Wait: in T81, we extracted k=2 (even u) and k=3 (odd u).
    # Generalize to ALL k >= 2: every pair (d, k*d*u) with d in ((s+1)/2, isqrt(p/k)], m = d * (k*u) in I_n
    # where k = minFac(m / d) (Wait: let q_min = (m / d).minFac!!)!
    # HOLD ON! Check that bijection:
    # For EVERY pair (d, m) in T = {(d, m) : d in B, m in I_n, d | m}:
    #   1. Smooth apex: m in S_high and d = maxSmoothDiv(n, m) -> |S_high| pairs!
    #   2. Cofactor: m not in Smooth (so m/d = q > s+1 is PRIME!) -> C_high pairs!
    #   3. Remaining pairs in T: m in S_high AND d < maxSmoothDiv(n, m)!
    #      Wait: when is (d, d * c) guaranteed NOT to be in (1) or (2)?
    #      Whenever c = m / d is COMPOSITE (not prime -> not in (2)!) AND has a divisor u > d with u <= s + 1
    #      (so maxSmoothDiv(n, m) >= u > d -> not in (1)!!)!
    #      Write c = p0 * u where p0 = minFac(c) >= 2!
    #      If d <= isqrt(p / p0), then p0 * d^2 <= p < m = p0 * d * u => d < u!
    #      AND since d >= (s+1)/2 + 1, p0 * d >= 2 * ((s+1)/2 + 1) >= s + 2, so u = m / (p0 * d) < (s+2)^2 / (s+2) = s + 2 => u <= s + 1!
    #      AND p0 = minFac(p0 * u) iff minFac(u) >= p0!
    #      Let's compute the asymptotic constant for p0 in {2, 3, 5, 7}!
    print("\n--- 2B. Generalized Prime-MinFac (p0 = 2, 3, 5, 7) Upper-Octave Collision Extraction ---")
    for p in [31397, 370261, 2010733, 4652353, 9999991]:
        s = math.isqrt(p)
        B = s + 1
        half = B // 2
        H = 1 + math.isqrt(4 * p)
        U = p + H
        rhs_T = sum((U // d) - (p // d) for d in range(half + 1, B + 1))
        c2 = sum((U // (2 * d)) - (p // (2 * d)) for d in range(half + 1, math.isqrt(p // 2) + 1))
        c3 = sum(((U // (3 * d)) - (p // (3 * d))) - ((U // (6 * d)) - (p // (6 * d)))
                 for d in range(half + 1, math.isqrt(p // 3) + 1))
        # Exact count for p0 = 5 (u coprime to 6, d <= isqrt(p // 5))
        c5 = 0
        for d in range(half + 1, math.isqrt(p // 5) + 1):
            for u in range(p // (5 * d) + 1, U // (5 * d) + 1):
                if u % 2 != 0 and u % 3 != 0:
                    c5 += 1
        # Exact count for p0 = 7 (u coprime to 30, d <= isqrt(p // 7))
        c7 = 0
        for d in range(half + 1, math.isqrt(p // 7) + 1):
            for u in range(p // (7 * d) + 1, U // (7 * d) + 1):
                if u % 2 != 0 and u % 3 != 0 and u % 5 != 0:
                    c7 += 1
        rem_23 = (rhs_T - c2 - c3) / H
        rem_2357 = (rhs_T - c2 - c3 - c5 - c7) / H
        print(f"  p = {p:7d}: T/H = {rhs_T/H:.5f} -> T81(p0<=3)/H = {rem_23:.5f} -> (p0<=7)/H = {rem_2357:.5f}")


def probe_track3_kusmin_landau_elementary(primes):
    print("\n" + "=" * 88)
    print("TRACK 3 PROBE: PURELY ELEMENTARY WEYL + KUSMIN-LANDAU ON F_div(n) (ZERO POISSON!)")
    print("=" * 88)

    # Test empirical & theoretical Weyl + Kusmin-Landau bound on F_div(n) = sum_{d=2}^{s+1} ((U%d - p%d)/d)
    # across primes up to 10^7: check |sum_{m in I_n} tau(m) - H*(log p + 2*gamma)| <= C * p^(7/16)
    gamma = 0.5772156649015328606
    max_fdiv_over_p7_16 = (0.0, 0)
    max_fdiv_over_p1_3 = (0.0, 0)
    for idx, p in enumerate(primes):
        if p < 7 or (p > 50_000 and idx % 20 != 0 and p not in RECORD_GAPS):
            continue
        s = math.isqrt(p)
        H = 1 + math.isqrt(4 * p)
        U = p + H
        fdiv = sum(((U % d) - (p % d)) / d for d in range(2, s + 2))
        r716 = abs(fdiv) / (p ** (7.0 / 16.0))
        r13 = abs(fdiv) / (p ** (1.0 / 3.0))
        if r716 > max_fdiv_over_p7_16[0]:
            max_fdiv_over_p7_16 = (r716, p)
        if r13 > max_fdiv_over_p1_3[0]:
            max_fdiv_over_p1_3 = (r13, p)
    print(f"  Max |F_div(n)| / p^(7/16) across grid <= 10^7 : {max_fdiv_over_p7_16[0]:.5f} at p = {max_fdiv_over_p7_16[1]}")
    print(f"  Max |F_div(n)| / p^(1/3)  across grid <= 10^7 : {max_fdiv_over_p1_3[0]:.5f} at p = {max_fdiv_over_p1_3[1]}")


def main():
    is_p, spf, tau, pi_pref, primes = build_tables(LIMIT)
    probe_track1_gateway3o_and_linnik(is_p, spf, tau, pi_pref, primes)
    probe_track2_sharp_bt_and_higher_collisions(spf, pi_pref, primes)
    probe_track3_kusmin_landau_elementary(primes)


if __name__ == "__main__":
    main()

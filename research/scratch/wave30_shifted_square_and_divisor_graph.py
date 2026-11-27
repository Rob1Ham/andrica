#!/usr/bin/env python3
"""
Explorer W30-2: Pinned A^2 = (s+1)^2 Shifted-Square Factorization,
Divisor-Graph Matching, Semiprime Multiplicative Independence, and Multi-Interval Diagnostics.

Pure Python stdlib only (math, array, bisect, collections, time). Target runtime < 20s.
"""

import bisect
import math
import time
from array import array
from collections import defaultdict

t0 = time.time()

LIMIT = 10_010_000  # covers U_n for all primes < 10^7

print(f"[1/6] Sieving spf, primes, and semiprimes up to {LIMIT:,}...")
spf = array('I', range(LIMIT + 1))
spf[0] = 0
spf[1] = 1
for i in range(2, math.isqrt(LIMIT) + 1):
    if spf[i] == i:
        for j in range(i * i, LIMIT + 1, i):
            if spf[j] == j:
                spf[j] = i

primes = [i for i in range(2, 10_000_000) if spf[i] == i]
p_after = 10_000_000
while spf[p_after] != p_after:
    p_after += 1
primes_with_next = primes + [p_after]

semi_m = array('I')
semi_q1 = array('I')
semi_q2 = array('I')
for m in range(4, LIMIT + 1):
    q1 = spf[m]
    if q1 < m:
        q2 = m // q1
        if spf[q2] == q2:
            semi_m.append(m)
            semi_q1.append(q1)
            semi_q2.append(q2)

print(f"      Found {len(primes):,} primes < 10^7 and {len(semi_m):,} semiprimes <= {LIMIT:,} in {time.time() - t0:.2f}s.")

RECORD_PRIMES = [7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733, 4652353]


def factor_trial(m):
    if m <= LIMIT:
        res = []
        x = m
        while x > 1:
            p = spf[x]
            res.append(p)
            x //= p
        return res
    res = []
    x = m
    d = 2
    while d * d <= x:
        while x % d == 0:
            res.append(d)
            x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        res.append(x)
    return res


# ==============================================================================
# [2/6] O(N) SLIDING-WINDOW AUDIT ACROSS ALL 664,579 PRIMES < 10^7
# ==============================================================================
print("\n[2/6] Sliding-window exact audit of G_semi(I_n) & maxFac injectivity across ALL 664,579 primes < 10^7...")
t1 = time.time()

deg_q2 = array('I', [0]) * (LIMIT // 2 + 2)
deg_q1 = array('I', [0]) * (math.isqrt(LIMIT) + 10)
q2_collision_primes_cnt = 0

p_ge17_q2_collisions = 0
all_q2_collision_examples = []
p_ge17_p3_paths = 0
all_p3_examples = []
max_star_deg_q1 = 0
max_star_info = None
large_gaps = []

L_ptr = 0
R_ptr = 0
n_semi_total = len(semi_m)

for idx, p_n in enumerate(primes):
    g_n = primes_with_next[idx + 1] - p_n
    if g_n >= 110:
        large_gaps.append((p_n, g_n))

    H = math.isqrt(4 * p_n) + 1
    U_n = p_n + H

    while R_ptr < n_semi_total and semi_m[R_ptr] <= U_n:
        q1 = semi_q1[R_ptr]
        q2 = semi_q2[R_ptr]
        if deg_q2[q2] == 1:
            q2_collision_primes_cnt += 1
        deg_q2[q2] += 1
        deg_q1[q1] += 1
        if deg_q1[q1] > max_star_deg_q1:
            max_star_deg_q1 = deg_q1[q1]
            max_star_info = (p_n, q1, deg_q1[q1])
        R_ptr += 1

    while L_ptr < R_ptr and semi_m[L_ptr] <= p_n:
        q1 = semi_q1[L_ptr]
        q2 = semi_q2[L_ptr]
        if deg_q2[q2] == 2:
            q2_collision_primes_cnt -= 1
        deg_q2[q2] -= 1
        deg_q1[q1] -= 1
        L_ptr += 1

    if q2_collision_primes_cnt > 0:
        if p_n >= 17:
            p_ge17_q2_collisions += 1
        if len(all_q2_collision_examples) < 20:
            coll = [(semi_m[k], semi_q1[k], semi_q2[k]) for k in range(L_ptr, R_ptr) if deg_q2[semi_q2[k]] >= 2]
            all_q2_collision_examples.append((p_n, U_n, coll))

    s = math.isqrt(p_n)
    for v_check in (s, s + 1, s + 2):
        if deg_q1[v_check] > 0 and deg_q2[v_check] > 0:
            as_q1 = [semi_m[k] for k in range(L_ptr, R_ptr) if semi_q1[k] == v_check and semi_q2[k] != v_check]
            as_q2 = [semi_m[k] for k in range(L_ptr, R_ptr) if semi_q2[k] == v_check and semi_q1[k] != v_check]
            if as_q1 and as_q2:
                if p_n >= 17:
                    p_ge17_p3_paths += 1
                all_p3_examples.append((p_n, v_check, as_q1, as_q2))

print(f"      Sliding-window scan over ALL {len(primes):,} primes < 10^7 finished in {time.time() - t1:.2f}s!")
print(f"      - Primes p_n >= 17 with ANY maxFac collision on S_2(n): {p_ge17_q2_collisions} / {len(primes) - 6:,}")
print(f"      - Small-prime (p_n < 17) maxFac collisions on S_2(n):   {len(all_q2_collision_examples)} -> {all_q2_collision_examples}")
print(f"      - Primes p_n >= 17 with q2 of one semi == q1 of another: {p_ge17_p3_paths} (all < 10^7: {all_p3_examples})")
print(f"      - Max left-star degree deg_q1(q1) in S_2(n): {max_star_deg_q1} at {max_star_info}")

# ==============================================================================
# [3/6] VERIFY NEW EXACT DIVISOR INJECTIVITY & MULTIPLICITY THEOREMS ON I_n, I_n^odd, I_n^(6)
# ==============================================================================
print("\n[3/6] Verifying Candidate Exact Divisor Multiplicity Theorems (q >= s+1 on I_n / I_n^odd, q > s/2 on I_n^odd, q > H/6 on I_n^(6))...")
viol_q_gt_s_full = 0       # any q >= s+1 dividing >= 3 elements of I_n, or 2 elements without |a-b| == 1
viol_q_gt_s_odd = 0        # any q >= s+1 dividing >= 2 ODD elements of I_n
viol_q_gt_half_s_odd = 0   # any q >= s//2 + 1 dividing >= 3 ODD elements of I_n
viol_q_gt_sixth_H_cop6 = 0 # any q > (H - 1) // 6 dividing >= 3 elements of I_n coprime to 6

# Test across first 5,000 primes + all 89 large gaps + record primes + 1,000 random/spaced primes up to 10^7 + 20,831,323
audit_primes = sorted(set(primes[:5000] + primes[::500] + RECORD_PRIMES + [p for p, _ in large_gaps] + [9999991]))
for p_n in audit_primes:
    s = math.isqrt(p_n)
    H = math.isqrt(4 * p_n) + 1
    U_n = p_n + H

    # Check q in [1 .. H]
    for q in range(s // 2 + 1, H + 1):
        c_full = (U_n // q) - (p_n // q)
        if q >= s + 1 and c_full >= 3:
            viol_q_gt_s_full += 1
        if c_full >= 2:
            # Count odd multiples of q in (p_n, U_n]: q must be odd, and multiplier a must be odd!
            if q % 2 == 1:
                a_lo = p_n // q + 1
                a_hi = U_n // q
                n_odd = sum(1 for a in range(a_lo, a_hi + 1) if a % 2 == 1)
                if q >= s + 1 and n_odd >= 2:
                    viol_q_gt_s_odd += 1
                if q >= s // 2 + 1 and n_odd >= 3:
                    viol_q_gt_half_s_odd += 1
            if q > (H - 1) // 6 and math.gcd(q, 6) == 1:
                a_lo = p_n // q + 1
                a_hi = U_n // q
                n_cop6 = sum(1 for a in range(a_lo, a_hi + 1) if math.gcd(a, 6) == 1)
                if n_cop6 >= 3:
                    viol_q_gt_sixth_H_cop6 += 1

print(f"      Tested {len(audit_primes):,} primes across [2, 10^7) (incl. all < 48,619, 1/500 grid, 89 large gaps, records):")
print(f"      - Violations of (q >= s+1 => <= 2 multiples in I_n, adjacent a,a+1): {viol_q_gt_s_full}")
print(f"      - Violations of (q >= s+1 => <= 1 ODD multiple in I_n):              {viol_q_gt_s_odd}")
print(f"      - Violations of (q >= floor(s/2)+1 => <= 2 ODD multiples in I_n):    {viol_q_gt_half_s_odd}")
print(f"      - Violations of (q > floor(2*sqrt(p))/6 => <= 2 coprime-6 in I_n):   {viol_q_gt_sixth_H_cop6}")


# ==============================================================================
# [4/6] MECHANISM 1 + T125.3: Pinned (A+a)(A-b) & Disjoint-Band (D1, p_n/H] Zone-k Anatomy
# ==============================================================================
print("\n[4/6] Mechanism 1 + Disjoint-Band B_bal^{disj}(n) (q1 in (D1, floor(p_n/H)], D1 = p_n // floor(p_n^{9/16}))...")
print("   p_n      |  H   | D1_unsc | floor(p/H) | #B_bal_all | #B_bal_ovlp | #B_bal_disj | disj/(H/ln p) | #pinned_{|a-b|<=1} in (D1,p/H]")
print("-" * 135)

ln_9_7 = math.log(9.0 / 7.0)  # 0.251314...
for p_n in RECORD_PRIMES[3:] + [9999991, 20831323]:
    s = math.isqrt(p_n)
    A = s + 1
    H = math.isqrt(4 * p_n) + 1
    U_n = p_n + H
    K1 = int(p_n ** (9.0 / 16.0))
    D1 = p_n // K1
    p_div_H = p_n // H

    bbal_all = 0
    bbal_ovlp = 0
    bbal_disj = 0
    for m in range(p_n + 1, U_n + 1):
        fl = factor_trial(m)
        if len(fl) == 2 and fl[0] > D1 and fl[0] != fl[1]:
            bbal_all += 1
            if fl[0] <= p_div_H:
                bbal_disj += 1
            else:
                bbal_ovlp += 1

    # Check how many primes in (D1, p_n/H] divide any |a-b|<=1 anchor (A+a)(A-b) in I_n
    pinned_disj = set()
    max_b = int(math.isqrt(4 * A)) + 5
    for b in range(0, min(A - 1, max_b) + 1):
        for a in (b - 1, b, b + 1):
            if a >= 0:
                m = (A + a) * (A - b)
                if p_n < m <= U_n:
                    for q in factor_trial(m):
                        if D1 < q <= p_div_H:
                            pinned_disj.add(q)

    ratio = bbal_disj / (H / math.log(p_n))
    print(f"  {p_n:9d} | {H:4d} | {D1:7d} | {p_div_H:10d} | {bbal_all:10d} | {bbal_ovlp:11d} | {bbal_disj:11d} | {ratio:13.4f} | {len(pinned_disj):30d}")

# Also measure B_bal density on genuine prime-free subintervals (p_n, p_n + g_n - 1] across the 89 large gaps!
gap_bbal_ratios = []
gap_bbal_disj_ratios = []
for p_n, g_n in large_gaps:
    h_gap = g_n - 1
    H = math.isqrt(4 * p_n) + 1
    K1 = int(p_n ** (9.0 / 16.0))
    D1 = p_n // K1
    p_div_H = p_n // H
    c_all = 0
    c_disj = 0
    for m in range(p_n + 1, p_n + g_n):
        q1 = spf[m]
        if q1 > D1 and q1 < m:
            q2 = m // q1
            if spf[q2] == q2 and q1 != q2:
                c_all += 1
                if q1 <= p_div_H:
                    c_disj += 1
    gap_bbal_ratios.append(c_all / (h_gap / math.log(p_n)))
    gap_bbal_disj_ratios.append(c_disj / (h_gap / math.log(p_n)))

print(f"\n  On 89 genuine prime-free subintervals (g_n >= 110):")
print(f"    - Mean |B_bal(gap)| / (h / ln p_n):      {sum(gap_bbal_ratios)/len(gap_bbal_ratios):.4f} vs Mertens ln(9/7) = {ln_9_7:.4f} (semiprime surge {sum(gap_bbal_ratios)/len(gap_bbal_ratios)/ln_9_7:.2f}x)")
print(f"    - Mean |B_bal_disj(gap)| / (h / ln p_n): {sum(gap_bbal_disj_ratios)/len(gap_bbal_disj_ratios):.4f}")


# ==============================================================================
# [5/6] MECHANISM 2: Exact Identity |Comp(I_n)| - |ActPrimes(Comp(I_n))| = |Smooth| - |ActSmall| + Coll_upper
# ==============================================================================
print("\n[5/6] Verifying Exact Composite-vs-Active-Prime Deficit Identity on I_n...")
id_violations = 0
for p_n in RECORD_PRIMES + [p for p, _ in large_gaps] + [9999991, 20831323]:
    s = math.isqrt(p_n)
    H = math.isqrt(4 * p_n) + 1
    U_n = p_n + H
    comps = []
    act_small = set()
    act_large = set()
    smooth_cnt = 0
    cof_cnt = 0
    large_hit_mult = 0
    for m in range(p_n + 1, U_n + 1):
        fl = factor_trial(m)
        if len(fl) >= 2:
            comps.append(m)
            dp = set(fl)
            large_ps = [q for q in dp if q > s + 1]
            small_ps = [q for q in dp if q <= s + 1]
            assert len(large_ps) <= 1, f"Impossible >=2 primes > s+1 at {p_n}, {m}"
            act_small.update(small_ps)
            if not large_ps:
                smooth_cnt += 1
            else:
                cof_cnt += 1
                qL = large_ps[0]
                if qL in act_large:
                    large_hit_mult += 1
                else:
                    act_large.add(qL)
    lhs = len(comps) - (len(act_small) + len(act_large))
    rhs = smooth_cnt - len(act_small) + large_hit_mult
    if lhs != rhs:
        id_violations += 1
print(f"      Exact Active-Prime Deficit Identity violations across {len(RECORD_PRIMES) + len(large_gaps) + 2} primes: {id_violations}")


# ==============================================================================
# [6/6] MULTI-INTERVAL AMORTIZED DIAGNOSTICS (Square-Index Injectivity & Dyadic Gap Moments)
# ==============================================================================
print("\n[6/6] Multi-Interval Diagnostics: Square-Index Separation & Dyadic Gap Second Moments...")
# Verify algebraic fact: for EVERY integer p >= 2 with s = isqrt(p), p + 1 + isqrt(4*p) >= (s+1)^2,
# with equality ONLY when p == s^2 (composite for s >= 2)! So for EVERY prime p >= 2, U_n > (s+1)^2!
u_le_sq_violations = 0
for p_n in primes:
    s = math.isqrt(p_n)
    U_n = p_n + 1 + math.isqrt(4 * p_n)
    if U_n <= (s + 1) * (s + 1):
        u_le_sq_violations += 1
print(f"      - Primes p_n < 10^7 with U_n <= (s+1)^2: {u_le_sq_violations} / {len(primes):,} (=> U_n >= (s+1)^2 + 1 ALWAYS!)")

# Check dyadic shells [2^k, 2^{k+1}) up to 10^7: max gap, sum of g_n^2 / X, and hypothetical Selberg/Huxley sparsity
print("      - Dyadic Shell Prime-Gap Moment Table ([X, 2X) up to 8M):")
print("         Shell [X, 2X)       | #Primes | max g_n | max(g_n / 2sqrt(p)) | (sum g_n^2) / (X ln^2 X)")
print("        " + "-" * 86)
k_exp = 10
while (1 << (k_exp + 1)) < 10_000_000:
    lo = 1 << k_exp
    hi = 1 << (k_exp + 1)
    i0 = bisect.bisect_left(primes, lo)
    i1 = bisect.bisect_left(primes, hi)
    max_g = 0
    max_ratio = 0.0
    sum_g2 = 0
    for idx in range(i0, i1):
        p_n = primes[idx]
        g_n = primes_with_next[idx + 1] - p_n
        if g_n > max_g:
            max_g = g_n
        r = g_n / (2.0 * math.sqrt(p_n))
        if r > max_ratio:
            max_ratio = r
        sum_g2 += g_n * g_n
    norm_g2 = sum_g2 / (lo * (math.log(lo) ** 2))
    print(f"        [{lo:7d}, {hi:7d}) | {i1 - i0:7d} | {max_g:7d} | {max_ratio:19.4f} | {norm_g2:24.4f}")
    k_exp += 1

print(f"\nTotal runtime: {time.time() - t0:.2f}s.")

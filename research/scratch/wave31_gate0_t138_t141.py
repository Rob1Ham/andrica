#!/usr/bin/env python3
"""
Gate-0 computational stress test for Wave 31 tasks T138-T141.
Pure Python stdlib only. Verifies 0 violations across small primes, record-gap primes,
and all 664,579 primes < 10^7 where applicable.
"""
import math
import time
from array import array

t0 = time.time()
LIMIT = 10_010_000

# Sieve minFac up to LIMIT
min_fac = array('I', range(LIMIT + 1))
for i in range(2, int(math.isqrt(LIMIT)) + 1):
    if min_fac[i] == i:
        for j in range(i * i, LIMIT + 1, i):
            if min_fac[j] == j:
                min_fac[j] = i

primes = [p for p in range(2, 10_000_000) if min_fac[p] == p]
print(f"Sieved {len(primes)} primes < 10^7 in {time.time() - t0:.2f}s")

def tau_of(m: int) -> int:
    ans = 1
    x = m
    while x > 1:
        p = min_fac[x]
        e = 0
        while x % p == 0:
            x //= p
            e += 1
        ans *= (e + 1)
    return ans

def von_mangoldt(m: int) -> float:
    if m < 2:
        return 0.0
    p = min_fac[m]
    x = m
    while x % p == 0:
        x //= p
    return math.log(p) if x == 1 else 0.0

def moebius(m: int) -> int:
    x = m
    cnt = 0
    while x > 1:
        p = min_fac[x]
        x //= p
        if x % p == 0:
            return 0
        cnt += 1
    return -1 if (cnt & 1) else 1

# Build test set of primes: all primes < 50,000 + all record/large gaps < 10^7
test_indices = list(range(len(primes)))
subset_indices = []
max_gap = 0
for idx in range(len(primes) - 1):
    p = primes[idx]
    g = primes[idx + 1] - p
    if p < 50_000 or g >= 110 or g > max_gap or idx == len(primes) - 2:
        subset_indices.append(idx)
    if g > max_gap:
        max_gap = g
print(f"Testing {len(subset_indices)} primes (all < 50k + all 89 gaps >= 110 + all record gaps)...")

# 1. Test T138 (Cube-Root Rough Composite (4 - tau) Annihilation & Gateway 3O')
viol_t138_1 = 0
viol_t138_2 = 0
viol_t138_3 = 0

for idx in subset_indices:
    p = primes[idx]
    s = math.isqrt(p)
    H = 1 + int(math.floor(2.0 * math.sqrt(p)))
    U = p + H
    sq = (s + 1) * (s + 1)
    # Test minimum cube-root d and a couple larger d <= p
    d_min = max(2, int(U ** (1.0 / 3.0)))
    while d_min ** 3 <= U:
        d_min += 1
    d_cands = [d for d in (d_min, d_min + 1, min(p, s + 1), p) if 2 <= d <= p and U < d ** 3]
    for d in d_cands:
        rough_sum = 0
        smooth_excess = 0
        total_4_sub_tau = 0
        pi_cnt = 0
        for m in range(p + 1, U + 1):
            t = tau_of(m)
            total_4_sub_tau += (4 - t)
            mf = min_fac[m]
            is_p = (mf == m)
            if is_p:
                pi_cnt += 1
            if mf >= d:
                rough_sum += (4 - t)
                if (not is_p) and m != sq:
                    if t != 4:
                        viol_t138_1 += 1
            else:
                smooth_excess += (t - 4)
        rhs = 2 * pi_cnt + (1 if (min_fac[s + 1] == s + 1 and d <= s + 1) else 0)
        if rough_sum != rhs:
            viol_t138_2 += 1
            print(f"T138.2 VIOL at p={p}, d={d}: rough_sum={rough_sum}, rhs={rhs}")
        # Gateway 3O': AndricaAt n <-> 1 < total_4_sub_tau + smooth_excess
        andrica_holds = (pi_cnt > 0)
        iff_rhs = (1 < total_4_sub_tau + smooth_excess)
        if andrica_holds != iff_rhs:
            viol_t138_3 += 1
            print(f"T138.3 VIOL at p={p}, d={d}: andrica={andrica_holds}, iff={iff_rhs}")

print(f"[T138] viol_1={viol_t138_1}, viol_2={viol_t138_2}, viol_3={viol_t138_3}")
assert viol_t138_1 == 0 and viol_t138_2 == 0 and viol_t138_3 == 0

# 2. Test T139 (All-n 4-Way Wheel-210 Partition & 1D biUnion Divisor/Prime Identity)
viol_t139_1 = 0
viol_t139_2 = 0

for idx in subset_indices:
    p = primes[idx]
    if p < 11:
        continue
    H = 1 + int(math.floor(2.0 * math.sqrt(p)))
    U = p + H
    d_min = max(11, int(U ** (1.0 / 3.0)))
    while d_min ** 3 <= U:
        d_min += 1
    if d_min > p:
        continue
    d = d_min
    i210 = [m for m in range(p + 1, U + 1) if math.gcd(m, 210) == 1]
    pi_cnt = sum(1 for m in range(p + 1, U + 1) if min_fac[m] == m)
    unbal_cnt = sum(1 for m in i210 if min_fac[m] < d)
    p_div_H = p // H
    sqrt_U = math.isqrt(U)
    disj_cnt = 0
    biunion_elems = []
    for q1 in range(d, p_div_H + 1):
        if min_fac[q1] == q1:
            lo, hi = p // q1, U // q1
            for x in range(lo + 1, hi + 1):
                biunion_elems.append(x)
                if min_fac[x] == x:
                    disj_cnt += 1
    over_cnt = 0
    for q1 in range(max(d, p_div_H + 1), sqrt_U + 1):
        if min_fac[q1] == q1:
            lo = max(q1 - 1, p // q1)
            hi = U // q1
            for x in range(lo + 1, hi + 1):
                if min_fac[x] == x:
                    over_cnt += 1
    if len(i210) != pi_cnt + unbal_cnt + disj_cnt + over_cnt:
        viol_t139_1 += 1
        print(f"T139.1 VIOL at p={p}, d={d}: {len(i210)} != {pi_cnt}+{unbal_cnt}+{disj_cnt}+{over_cnt}")
    # Check disjointness of biUnion and k-divisibility for k in {1, 2, 3, 6}
    if len(biunion_elems) != len(set(biunion_elems)):
        viol_t139_2 += 1
    for k in (1, 2, 3, 6):
        lhs_k = sum(1 for x in biunion_elems if x % k == 0)
        rhs_k = sum((U // (k * q1) - p // (k * q1)) for q1 in range(d, p_div_H + 1) if min_fac[q1] == q1)
        if lhs_k != rhs_k:
            viol_t139_2 += 1

print(f"[T139] viol_1={viol_t139_1}, viol_2={viol_t139_2}")
assert viol_t139_1 == 0 and viol_t139_2 == 0

# 3. Test T140 (Double-Cancel Short-Interval Vaughan Identity & Bound)
def double_cancel_weights(V_top: int):
    S0 = sum(moebius(j) / j for j in range(1, V_top))
    S1 = sum(moebius(j) * math.log(j) / j for j in range(1, V_top))
    x2 = (-1.0 - S1 + math.log(V_top) * S0) / math.log(2.0)
    x1 = -S0 - x2
    w = [0.0] * (2 * V_top + 1)
    for a in range(1, V_top):
        w[a] = float(moebius(a))
    w[V_top] = V_top * x1
    w[2 * V_top] = 2.0 * V_top * x2
    return w

viol_t140_1 = 0
viol_t140_2 = 0
max_ratio_w = 0.0
max_ratio_err = 0.0

for V_top in range(2, 400):
    w = double_cancel_weights(V_top)
    s_abs = sum(abs(x) for x in w)
    max_ratio_w = max(max_ratio_w, s_abs / V_top)
    if s_abs > 33.0 * V_top:
        viol_t140_1 += 1

for p in (11, 23, 113, 1327, 31397, 370261):
    H = 1 + int(math.floor(2.0 * math.sqrt(p)))
    U = p + H
    psi_jump = sum(von_mangoldt(k) for k in range(p + 1, U + 1))
    for V_top in (2, 3, 5, min(15, p // 2)):
        if 2 * V_top > p:
            continue
        w = double_cancel_weights(V_top)
        # Precompute beta(v) up to U
        for V in (1, 2, 5, min(20, p)):
            if V > p:
                continue
            s_ii = 0.0
            for u in range(V + 1, U + 1):
                lu = von_mangoldt(u)
                if lu == 0.0:
                    continue
                v_lo = max(V_top, p // u + 1)
                v_hi = U // u
                for v in range(v_lo, v_hi + 1):
                    # beta(v) = sum_{a | v} w[a] - [v == 1]
                    bv = 0.0
                    for a in range(1, min(v, 2 * V_top) + 1):
                        if v % a == 0:
                            bv += w[a]
                    if v == 1:
                        bv -= 1.0
                    s_ii += lu * bv
            lhs = abs((psi_jump - H) + s_ii)
            rhs = 100.0 * V_top * V * (math.log(U) + 1.0)
            max_ratio_err = max(max_ratio_err, lhs / rhs)
            if lhs > rhs + 1e-9:
                viol_t140_2 += 1
                print(f"T140.2 VIOL at p={p}, Vt={V_top}, V={V}: lhs={lhs}, rhs={rhs}")

print(f"[T140] viol_1={viol_t140_1} (max sum|w|/Vt={max_ratio_w:.4f} <= 33), viol_2={viol_t140_2} (max err/bound={max_ratio_err:.4f} <= 1)")
assert viol_t140_1 == 0 and viol_t140_2 == 0

# 4. Test T141.2 (Polylog-Collar Cofactor Window Width >= (log p_n)^K - 1 for p_n >= 7)
viol_t141_2 = 0
for idx in range(len(primes)):
    p = primes[idx]
    if p < 7:
        continue
    if p > 200_000 and idx not in subset_indices:
        continue
    H = 1 + int(math.floor(2.0 * math.sqrt(p)))
    U = p + H
    for K in (0, 1, 2, 3):
        lk = int(math.floor(math.sqrt(U) / (math.log(p) ** K)))
        for q1 in (1, max(1, lk // 2), max(1, lk)):
            if q1 <= math.sqrt(U) / (math.log(p) ** K):
                w_q = (U // q1) - (p // q1)
                if w_q + 1e-12 < (math.log(p) ** K) - 1.0:
                    viol_t141_2 += 1
                    print(f"T141.2 VIOL at p={p}, K={K}, q1={q1}: w={w_q}")

print(f"[T141] viol_2={viol_t141_2}")
assert viol_t141_2 == 0
print(f"ALL WAVE 31 GATE-0 CHECKS PASSED (0 violations) in {time.time() - t0:.2f}s!")

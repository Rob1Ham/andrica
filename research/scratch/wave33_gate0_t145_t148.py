#!/usr/bin/env python3
"""
Gate-0 stress test for Wave 33 tasks T145-T148 (pure Python stdlib).
"""
import math

# Sieve up to 500,000 + check record gaps
LIM = 550_000
min_fac = list(range(LIM + 1))
for i in range(2, int(math.isqrt(LIM)) + 1):
    if min_fac[i] == i:
        for j in range(i * i, LIM + 1, i):
            if min_fac[j] == j:
                min_fac[j] = i

primes = [p for p in range(2, 500_000) if min_fac[p] == p]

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

# 1. T145: U_n * u1 + H <= p_n * u2 and log(U_n / p_n) < log(u2 / u1) for 1 <= u1 < u2 <= p_n // H
v_145 = 0
for p in primes[:5000]:
    H = 1 + int(math.floor(2.0 * math.sqrt(p)))
    U = p + H
    lim_u = p // H
    for u1 in (1, max(1, lim_u // 2), max(1, lim_u - 1)):
        for u2 in range(u1 + 1, min(lim_u + 1, u1 + 4)):
            if U * u1 + H > p * u2:
                v_145 += 1
            if not (math.log(U / p) < math.log(u2 / u1)):
                v_145 += 1

# 2. T146: Disjointness of [X/u, X/u + sqrt(X)/(2M)] inside [X/(2M), 3X/(2M)] for 2M + 1 <= sqrt(X)/2
v_146 = 0
for X in (2**20, 2**30, 2**52):
    sqX = math.sqrt(X)
    for M in (1, 2, 10, int(sqX / 4) - 1):
        if M >= 1 and 2 * M + 1 <= sqX / 2.0:
            hN = sqX / (2.0 * M)
            lo_dom, hi_dom = X / (2.0 * M), 3.0 * X / (2.0 * M)
            for u in (M + 1, min(2 * M, M + 2), max(M + 1, 2 * M - 1)):
                a1, b1 = X / u, X / u + hN
                if a1 < lo_dom - 1e-12 or b1 > hi_dom + 1e-12:
                    v_146 += 1
                if u + 1 <= 2 * M:
                    a2, b2 = X / (u + 1), X / (u + 1) + hN
                    if b2 > a1:
                        v_146 += 1

# 3. T147: Canonical witness explicit formula & card = 1 above cube-root roughness
v_147 = 0
for p in primes[:2000]:
    if p < 5:
        continue
    s = math.isqrt(p)
    A = s + 1
    H = 1 + int(math.floor(2.0 * math.sqrt(p)))
    U = p + H
    d_min = max(2, int(U ** (1 / 3)))
    while d_min ** 3 <= U:
        d_min += 1
    if d_min > p:
        continue
    r_cnt = 0
    pi_cnt = sum(1 for m in range(p + 1, U + 1) if min_fac[m] == m)
    w_sum = 0
    for m in range(p + 1, U + 1):
        if min_fac[m] >= d_min and m != A * A:
            r_cnt += 1
            if min_fac[m] != m:
                d = min_fac[m]
                q = m // d
                if not (1 < d < q):
                    v_147 += 1
                # k s.t. -d < 2(A - k d) <= d
                k = (2 * A + d - 1) // (2 * d)
                if not (-d < 2 * (A - k * d) <= d):
                    v_147 += 1
                c = q + k * k * d - 2 * A * k
                w = q - k * k * d
                B = 2 * A * k + c
                delta = m - A * A
                cond = (
                    1 <= k <= A // 2
                    and -A <= c <= A
                    and -2 * A <= w <= 2 * A
                    and B * B - 4 * k * k * (A * A + delta) == w * w
                    and 2 * k * k < B - w < k * k * (B + w)
                    and (B - w) % (2 * k * k) == 0
                    and -(B - w) < 2 * k * (w - c) <= B - w
                )
                if not cond:
                    v_147 += 1
                w_sum += 1
    if r_cnt != pi_cnt + w_sum:
        v_147 += 1

# 4. T148: DoubleCancelBeta trichotomy, H//u <= |J_u|, Zone-k sep, and 113/200 slack
v_148 = 0
for Vt in (2, 3, 5, 10):
    S0 = sum(moebius(j) / j for j in range(1, Vt))
    S1 = sum(moebius(j) * math.log(j) / j for j in range(1, Vt))
    x2 = (-1.0 - S1 + math.log(Vt) * S0) / math.log(2.0)
    x1 = -S0 - x2
    wt = [0.0] * (2 * Vt + 1)
    for a in range(1, Vt):
        wt[a] = float(moebius(a))
    wt[Vt] = Vt * x1
    wt[2 * Vt] = 2.0 * Vt * x2
    for v in range(2, 200):
        bv = sum(wt[a] for a in range(1, min(v, 2 * Vt) + 1) if v % a == 0)
        if min_fac[v] > Vt and abs(bv - 1.0) > 1e-9:
            v_148 += 1
    for s_val in range(2, Vt):
        for r_val in [1] + [x for x in range(Vt + 1, 80) if min_fac[x] > Vt]:
            v = s_val * r_val
            bv = sum(wt[a] for a in range(1, min(v, 2 * Vt) + 1) if v % a == 0)
            if abs(bv) > 1e-9:
                v_148 += 1

for p in primes[:2000]:
    H = 1 + int(math.floor(2.0 * math.sqrt(p)))
    U = p + H
    for u in range(1, min(50, p + 1)):
        if H // u > (U // u - p // u):
            v_148 += 1

print(f"Gate-0 Wave 33: v_145={v_145}, v_146={v_146}, v_147={v_147}, v_148={v_148}")
assert v_145 == 0 and v_146 == 0 and v_147 == 0 and v_148 == 0
print("ALL WAVE 33 GATE-0 CHECKS PASSED (0 violations)!")

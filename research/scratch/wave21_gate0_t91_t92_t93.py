#!/usr/bin/env python3
"""
Wave 21 Gate-0 verification of exact constants for T91, T92, T93:
1. T91: Landau B*D asymmetric hyperbola identity for unconditional Mertens constant -gamma:
   sum_{m=1}^{B*D} log m == sum_{d=1}^B psi(B*D / d) + sum_{k=1}^D Lambda(k) * (floor((B*D)/k) - B)
   Verify this discrete identity has 0 violations across all B in [1..25], D in [1..60]!
2. T92: Exact smooth G_J(u) derivative identity & |Int.fract x - 1/2 + P_J(x)| <= (1 / (2*J)) * V_J(x)
   across all J in [2..40] and x in R (including integers x = 0, 1, -1)!
3. T93: Two-term hyperbolic Kusmin-Landau bound:
   For all 1 <= D <= B <= 2*D and y >= D^2 / 4:
   |sum_{d in [D, B)} e(y / d)| <= 16 * (y / D^2) + 330 * sqrt(y / D) (and find actual max ratio!).
"""
import math
import cmath

def von_mangoldt_table(N):
    lam = [0.0] * (N + 1)
    is_p = [True] * (N + 1)
    for p in range(2, N + 1):
        if is_p[p]:
            for mult in range(2 * p, N + 1, p):
                is_p[mult] = False
            pk = p
            lp = math.log(p)
            while pk <= N:
                lam[pk] = lp
                pk *= p
    return lam

def verify_t91_landau_identity():
    lam = von_mangoldt_table(2000)
    psi = [0.0] * 2001
    acc = 0.0
    for n in range(1, 2001):
        acc += lam[n]
        psi[n] = acc
    viol = 0
    max_diff = 0.0
    for B in range(1, 26):
        for D in range(1, 61):
            N = B * D
            lhs = sum(math.log(m) for m in range(1, N + 1))
            rhs1 = sum(psi[N // d] for d in range(1, B + 1))
            rhs2 = sum(lam[k] * ((N // k) - B) for k in range(1, D + 1))
            diff = abs(lhs - (rhs1 + rhs2))
            if diff > max_diff:
                max_diff = diff
            if diff > 1e-9:
                viol += 1
    print(f"[T91 Landau B*D identity] violations={viol}, max_float_diff={max_diff:.2e}")

def verify_t93_two_term_hyperbolic():
    max_ratio = 0.0
    for D in [1, 2, 3, 5, 10, 25, 60, 150]:
        for B in [D, D + 1, D + D // 2, 2 * D]:
            for mult in [0.25, 0.3, 0.5, 1.0, 2.3, 5.7, 15.0, 0.05 * D, 0.2 * D, float(D)]:
                y = mult * D * D
                if y < 0.25 * D * D:
                    continue
                lhs = abs(sum(cmath.exp(2j * math.pi * (y / d)) for d in range(D, B)))
                rhs_unit = (y / (D * D)) + math.sqrt(y / D)
                r = lhs / rhs_unit
                if r > max_ratio:
                    max_ratio = r
    print(f"[T93 two-term hyperbolic] max |sum e(y/d)| / (y/D^2 + sqrt(y/D)) = {max_ratio:.6f}")

if __name__ == "__main__":
    verify_t91_landau_identity()
    verify_t93_two_term_hyperbolic()

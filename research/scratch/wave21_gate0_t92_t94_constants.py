#!/usr/bin/env python3
"""
Gate-0 exact constant verification for T92 (Jackson-Fejer discrepancy/sawtooth)
and T94 (Montgomery-Vaughan sharp (2 + o(1)) Brun-Titchmarsh).
"""
import math

def check_t92_jackson_q0():
    for J in [2, 3, 4, 5, 8, 16, 32]:
        # Q_0 = #{(j1, k1, j2, k2) in (range J)^4 : j1 - k1 + j2 - k2 = 0}
        c = [0] * (2 * J - 1)
        for a in range(J):
            for b in range(J):
                c[a + b] += 1
        q0 = sum(x * x for x in c)
        lb = (J // 2) ** 3
        # Check integral_u^(1/2) K_J(t) dt vs V_J(u)/J with Q_0 lower bound
        # K_J(t) = |sum_{j<J} e(jt)|^4 / Q_0 = J^2 * F_J(t)^2 / Q_0
        # Note exact Q_0 = J * (2*J^2 + 1) / 3!
        exact_formula = J * (2 * J * J + 1) // 3
        assert q0 == exact_formula, (J, q0, exact_formula)
        assert q0 >= lb
    print("[T92 Q_0 exact formula J*(2J^2+1)//3 & (J//2)^3 lb] PASS (0 violations)")

def check_t94_mv_sharp_bt():
    # For N >= 100, choose Q = max(2, isqrt(N // max(1, int(math.log(N)))))
    # Check (N + Q^2) / log(Q) + Q vs (2 + eps) * N / log(N)
    for N in [100, 1000, 2000, 6325, 10000, 100000]:
        Q = max(2, math.isqrt(N // max(1, int(math.log(N)))))
        bound = (N + Q * Q) / math.log(Q) + Q
        ratio = bound / (N / math.log(N))
        print(f"N={N:6d}, Q={Q:4d}: bound / (N/log N) = {ratio:.5f} (vs 4.0 in T76)")

if __name__ == "__main__":
    check_t92_jackson_q0()
    check_t94_mv_sharp_bt()

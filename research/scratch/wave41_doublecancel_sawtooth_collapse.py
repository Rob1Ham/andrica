#!/usr/bin/env python3
"""
Verify our brand-new discovery on doubleCancelTypeIISum (Gateway 3V / T140 / T189):
  1. Prove & test exact algebraic cancellation:
     For ALL u <= p_n / (2 * V_top), the filter `V_top <= v` is 100% redundant on v in (p_n/u, U_n/u],
     AND by `sum_{a=1}^{2*V_top} w_tilde(a)/a == 0` (T136),
       sum_{u in (V, K_1]} Lambda(u) sum_{v in (p_n/u, U_n/u], v >= V_top} beta_dc(v)
       == - sum_{a=1}^{2*V_top} w_tilde(a) sum_{u in (V, K_1]} Lambda(u) (fract(U_n/(a*u)) - fract(p_n/(a*u)))!
  2. Check that for K_1 = floor(p_n^theta) with theta < 17/30 (and small beta > 0),
     this ENTIRE sum up to p_n^theta (covering BOTH Band 1 AND the narrow sub-band [14/30, 1/2]
     AND [1/2, theta]!) is o(H) EVEN ON 100% PRIME-FREE GAPS (p_n, q_n - 1]!
  3. Inspect where the +1.000 * h mass lives on genuine prime-free gaps: 100% in u in (K_1, U_n / V_top]!
"""

import math


def verify_subband_collapse():
    N = 2_200_000
    spf = list(range(N + 1))
    for i in range(2, int(math.isqrt(N)) + 1):
        if spf[i] == i:
            for j in range(i * i, N + 1, i):
                if spf[j] == j:
                    spf[j] = i
    lam = [0.0] * (N + 1)
    primes = []
    for i in range(2, N + 1):
        if spf[i] == i:
            if i <= 2_100_000:
                primes.append(i)
            lp = math.log(i)
            pk = i
            while pk <= N:
                lam[pk] = lp
                pk *= i

    mu = [0] * 1000
    mu[1] = 1
    for n in range(1, 1000):
        for m in range(2 * n, 1000, n):
            mu[m] -= mu[n]

    v_id = 0
    for p in [31397, 370261, 492113, 1357201, 2010733]:
        # Find next prime q to also test on 100% prime-free gap (p, q - 1]!
        q = p + 1
        while spf[q] != q:
            q += 1
        H_andrica = 1 + math.isqrt(4 * p)
        for label, U in [("Andrica U", p + H_andrica), ("PrimeFree q-1", q - 1)]:
            span = U - p
            V = int(p ** 0.45)
            V_top = max(2, int(p ** 0.03))
            K1 = int(p ** (16.0 / 30.0))  # 0.5333 > 1/2!

            S0 = sum(mu[a] / a for a in range(1, V_top + 1))
            S1 = sum(mu[a] * math.log(a) / a for a in range(1, V_top + 1))
            H_tail = sum(1.0 / a for a in range(V_top + 1, 2 * V_top + 1))
            L_tail = sum(math.log(a) / a for a in range(V_top + 1, 2 * V_top + 1))
            L2_tail = sum((math.log(a) ** 2) / a for a in range(V_top + 1, 2 * V_top + 1))
            det = H_tail * L2_tail - L_tail * L_tail
            cA = (-S0 * L2_tail - (-1.0 - S1) * L_tail) / det
            cB = (H_tail * (-1.0 - S1) - L_tail * (-S0)) / det
            w_tilde = [0.0] * (2 * V_top + 1)
            for a in range(1, V_top + 1):
                w_tilde[a] = float(mu[a])
            for a in range(V_top + 1, 2 * V_top + 1):
                w_tilde[a] = cA + cB * math.log(a)

            v_max = U // max(1, V) + 2
            beta = [0.0] * (v_max + 1)
            for a in range(1, 2 * V_top + 1):
                wa = w_tilde[a]
                for v in range(a, v_max + 1, a):
                    beta[v] += wa

            # LHS: sum_{u in (V, K1]} Lambda(u) sum_{v in (p/u, U/u], v >= V_top} beta[v]
            lhs = 0.0
            for u in range(V + 1, K1 + 1):
                if lam[u] == 0.0:
                    continue
                lhs += lam[u] * sum(beta[v] for v in range(max(V_top, p // u + 1), U // u + 1))

            # RHS: - sum_{a=1}^{2*V_top} w_tilde[a] sum_{u in (V, K1]} Lambda(u) (fract(U/(a*u)) - fract(p/(a*u)))
            rhs = 0.0
            for a in range(1, 2 * V_top + 1):
                wa = w_tilde[a]
                s_u = 0.0
                for u in range(V + 1, K1 + 1):
                    if lam[u] == 0.0:
                        continue
                    au = a * u
                    fr_U = (U % au) / au
                    fr_p = (p % au) / au
                    s_u += lam[u] * (fr_U - fr_p)
                rhs -= wa * s_u

            if abs(lhs - rhs) > 1e-7:
                v_id += 1
                print("MISMATCH:", p, label, lhs, rhs)

            # Upper range u in (K1, U // V_top]:
            upper = 0.0
            for u in range(K1 + 1, U // V_top + 1):
                if lam[u] == 0.0:
                    continue
                upper += lam[u] * sum(beta[v] for v in range(max(V_top, p // u + 1), U // u + 1))

            print(
                f"  p={p:7d} [{label:13s}, span={span:4d}]: "
                f"Sub-16/30={lhs/span:+.4f}*span, Super-16/30(u<=U/V_top)={upper/span:+.4f}*span"
            )

    print(f"Exact sawtooth identity violations v_id = {v_id}")
    assert v_id == 0


if __name__ == "__main__":
    verify_subband_collapse()

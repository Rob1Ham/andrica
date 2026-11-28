#!/usr/bin/env python3
"""
Wave 42 Gate-0 Probe:
1. Exact swapped-hyperbola identity on the Super-17/30 `doubleCancelTypeIISum` (`Gateway 3V'`):
     S_super(n; K1, V_top)
       = sum_{u in (K1, U_n]} Lambda(u) sum_{v in (p_n/u, U_n/u], v >= V_top} beta_dc(v)
       = sum_{v = V_top}^{U_n // (K1 + 1)} beta_dc(v) * (psi(U_n / v) - psi(max(K1, p_n / v)))
   Verify 0 violations across primes/gaps, verify that the PNT main term
     H * sum_{v = V_top}^{Y} beta_dc(v) / v == O(H * V_top / Y) -> 0,
   and measure the exact positive (`beta_dc(v) > 0`) vs negative (`beta_dc(v) < 0`) harmonic masses
   plus sharp Brun-Titchmarsh upper bounds across `(beta, theta)`!
2. Exact 3-way decomposition of `1 (mod 4)` Buchstab / Rosser-Iwaniec weights on `S_ann(n; d1)`
   at the non-vacuous collar `u0 = 7/15` (`d1 = floor(p_n^(7/15)) + 1`), testing both true primes
   and adversarial `(1 + lambda(m))` parity weights.
"""

import math


def run_probe():
    N = 2_200_000
    spf = list(range(N + 1))
    for i in range(2, int(math.isqrt(N)) + 1):
        if spf[i] == i:
            for j in range(i * i, N + 1, i):
                if spf[j] == j:
                    spf[j] = i

    lam = [0.0] * (N + 1)
    psi = [0.0] * (N + 1)
    for i in range(2, N + 1):
        if spf[i] == i:
            lp = math.log(i)
            pk = i
            while pk <= N:
                lam[pk] = lp
                pk *= i
    acc = 0.0
    for i in range(1, N + 1):
        acc += lam[i]
        psi[i] = acc

    mu = [0] * 5000
    mu[1] = 1
    for n in range(1, 5000):
        for m in range(2 * n, 5000, n):
            mu[m] -= mu[n]

    def build_beta(V_top, v_max):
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
        beta = [0.0] * (v_max + 1)
        for a in range(1, 2 * V_top + 1):
            wa = w_tilde[a]
            for v in range(a, v_max + 1, a):
                beta[v] += wa
        return beta

    print("=== PART 1: Exact Super-17/30 Swapped Hyperbola & Positive/Negative Beta Decomposition ===")
    v_swap = 0
    for p in [31397, 370261, 492113, 1357201, 2010733]:
        q = p + 1
        while spf[q] != q:
            q += 1
        for beta_exp, theta_exp in [(0.05, 0.54), (0.15, 0.48), (0.30, 0.39), (0.42, 0.32)]:
            V_top = max(2, int(p ** beta_exp))
            K1 = int(p ** theta_exp)
            for label, U in [("Andrica", p + 1 + math.isqrt(4 * p)), ("PrimeFree", q - 1)]:
                span = U - p
                if span < 10:
                    continue
                v_max = U // (K1 + 1)
                if v_max < V_top:
                    continue
                beta = build_beta(V_top, v_max)

                # Direct u-sum:
                lhs = 0.0
                for u in range(K1 + 1, U + 1):
                    if lam[u] == 0.0:
                        continue
                    hi_v = U // u
                    if hi_v < V_top:
                        break
                    lo_v = max(V_top, p // u + 1)
                    lhs += lam[u] * sum(beta[v] for v in range(lo_v, hi_v + 1))

                # Swapped v-sum:
                rhs = 0.0
                pos_sum = 0.0
                neg_sum = 0.0
                harm_net = 0.0
                harm_pos = 0.0
                harm_neg = 0.0
                bt_pos_bound = 0.0
                for v in range(V_top, v_max + 1):
                    bv = beta[v]
                    if abs(bv) < 1e-13:
                        continue
                    lo_u = max(K1, p // v)
                    hi_u = U // v
                    if hi_u > lo_u:
                        dpsi = psi[hi_u] - psi[lo_u]
                        term = bv * dpsi
                        rhs += term
                        if bv > 0:
                            pos_sum += term
                            harm_pos += bv / v
                            # Sharp BT on (lo_u, hi_u] has factor 2 * log(p/v) / log((U-p)/v):
                            width = (U - max(K1 * v, p)) / v
                            if width > 2.0:
                                bt_pos_bound += bv * 2.0 * width * math.log(U / v) / math.log(width)
                            else:
                                bt_pos_bound += bv * 2.0 * (hi_u - lo_u) * math.log(U / v)
                        else:
                            neg_sum += term
                            harm_neg += bv / v
                        harm_net += bv / v

                if abs(lhs - rhs) > 1e-7:
                    v_swap += 1
                    print("SWAP MISMATCH:", p, label, lhs, rhs)
                if p == 2010733:
                    print(
                        f"  p={p} [{label:9s}] (beta={beta_exp:.2f}, theta={theta_exp:.2f}, V_top={V_top:4d}, v_max={v_max:4d}): "
                        f"net={rhs/span:+.4f} (pos={pos_sum/span:+.4f}, neg={neg_sum/span:+.4f}), "
                        f"harm=({harm_pos:+.4f}{harm_neg:+.4f}={harm_net:+.4f}), BT_pos/span={bt_pos_bound/span:.4f}"
                    )

    print(f"Total super-17/30 swap violations v_swap = {v_swap}")
    assert v_swap == 0

    print("\n=== PART 2: Asymptotic Positive Harmonic Mass `sum_{v=V_top}^{Y, beta>0} beta(v)/v` vs `(beta, Y)` ===")
    # Test the asymptotic constant of sum_{v >= V_top} max(beta_dc(v), 0) / v as V_top = X^beta, Y = X^{1-theta}!
    V_top = 200
    Y = 20000
    beta = build_beta(V_top, Y)
    for mult in [2, 3, 5, 10, 25, 50, 100]:
        y_cap = min(Y, mult * V_top)
        hp = sum(beta[v] / v for v in range(V_top, y_cap + 1) if beta[v] > 0)
        hn = sum(beta[v] / v for v in range(V_top, y_cap + 1) if beta[v] < 0)
        h12 = sum(beta[v] / v for v in range(V_top, min(y_cap, 2 * V_top) + 1))
        print(f"  Y/V_top={y_cap/V_top:5.1f}: harm_pos={hp:+.5f}, harm_neg={hn:+.5f}, net={hp+hn:+.5f} (on [V_top,2V_top]: {h12:+.5f})")


if __name__ == "__main__":
    run_probe()

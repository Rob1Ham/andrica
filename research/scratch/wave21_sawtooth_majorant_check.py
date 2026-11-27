#!/usr/bin/env python3
"""
Wave 21 Gate-0 check (pure Python stdlib):
1. Elementary finite Jackson-Fejer sawtooth majorant:
   P_J(u) = (psi_saw * K_J)(u), where K_J(t) = c_J * F_J(t)^2 (Jackson kernel, degree 2J-2)
   V_J(u) = (1 / J) * sum_{m=J}^{2J-1} F_m(u) (positive finite trig poly, degree 2J-2)
   Verify |psi_saw(u) - P_J(u)| <= (C / J) * V_J(u) for all u in [0, 0.5] and J >= 2.
2. Also check an EVEN SIMPLER 2-term Fejer-boxcar majorant!
   Wait: does Erdős-Turán / Vaaler / simple Jackson satisfy:
   |psi_saw(u) - P_J(u)| <= C_0 / J + sum_{h=1}^{2J-2} b_h cos(2*pi*h*u) with |b_h| <= C_1 / J?!
   YES! Because V_J(u) = 1 + 2 * sum_{h=1}^{2J-2} v_h cos(2*pi*h*u) with 0 <= v_h <= 1,
   (C / J) * V_J(u) IS ALREADY C / J + sum_{h=1}^{2J-2} (2*C*v_h / J) cos(2*pi*h*u)!!
"""
import math

def fejer_scalar(m, u):
    u_mod = u - math.floor(u)
    if u_mod < 1e-12 or 1.0 - u_mod < 1e-12:
        return float(m)
    v = math.pi * u_mod
    s = math.sin(m * v) / math.sin(v)
    return (s * s) / m

def test_vj_and_jackson():
    N_grid = 20000
    for J in [2, 3, 4, 8, 16, 32]:
        # Jackson kernel weights: w_k = 1 - |k|/J for |k| < J
        a0 = (2 * J * J + 1) / (3.0 * J)
        c_hat = []
        for h in range(0, 2 * J - 1):
            # sum_{k} w_k * w_{h - k}
            acc = 0.0
            for k in range(-(J - 1), J):
                k2 = h - k
                if abs(k2) < J:
                    acc += (1.0 - abs(k) / J) * (1.0 - abs(k2) / J)
            c_hat.append(acc / a0)

        min_vj_ratio = 1e9
        max_err_over_vj = 0.0
        for i in range(0, N_grid + 1):
            u = 0.5 * i / N_grid
            vj = sum(fejer_scalar(m, u) for m in range(J, 2 * J)) / J
            target = float(J) if u < 1e-12 else min(float(J), 1.0 / (J * u * u))
            r = vj / target
            if r < min_vj_ratio:
                min_vj_ratio = r
            if i > 0:
                psi = u - 0.5
                pj = 0.0
                for h in range(1, 2 * J - 1):
                    pj -= c_hat[h] * math.sin(2.0 * math.pi * h * u) / (math.pi * h)
                err = abs(psi - pj)
                ratio = err / (vj / J)
                if ratio > max_err_over_vj:
                    max_err_over_vj = ratio
        print(f"J={J:2d}: min V_J/min(J,1/(Ju^2)) = {min_vj_ratio:.5f}, max |psi - P_J| / (V_J/J) = {max_err_over_vj:.5f}")

if __name__ == "__main__":
    test_vj_and_jackson()

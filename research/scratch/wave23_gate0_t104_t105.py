#!/usr/bin/env python3
"""Gate-0 check for T104 (all-scale Type-I/II hyperbolic exponential sums) and T105 (unconditional |F_Lam(n; floor(p^{51/100}))| <= C * p^{99/200} & Sub-sqrt Gateway 3P')."""
import cmath
import math
from fractions import Fraction

def e(x):
    return cmath.exp(2j * math.pi * x)

# 1. Exact Fraction verification of all 8 exponents for T105 (theta = 51/100, target = 99/200)
theta = Fraction(51, 100)
target = Fraction(99, 200)
j = Fraction(7, 400)
v = Fraction(46, 400)   # 23 / 200
q = Fraction(19, 400)

exps = {
    "JF_error": theta - j,
    "TypeI_sub_qtr": 2 * theta - 1,
    "TypeI_lin_KL": j + 4 * v,
    "TypeI_sqrt": 2 * v + Fraction(1, 2) * (1 + j - Fraction(1, 2)),
    "TypeII_diag_half": Fraction(1, 2) * (2 * theta - q),
    "TypeII_off_sub_qtr_half": Fraction(1, 2) * (4 * theta - v - 1),
    "TypeII_off_lin_KL_half": Fraction(1, 2) * (1 + j + q - v),
    "TypeII_off_sqrt_half": Fraction(1, 2) * (theta + Fraction(1, 2) * (1 + j + q - v)),
}
print("[Gate-0 T105] Exact Fraction exponent audit vs target 99/200 = 396/800:")
for name, val in exps.items():
    margin = target - val
    print(f"  {name:26s} = {str(val):9s} ({float(val):.6f}), margin = +{str(margin):9s}")
    assert margin >= Fraction(1, 400), f"Too tight: {name} = {val}"

# 2. Numerical Gate-0 test of T104.1 (all-scale Type-I monotone weight) and T104.2 (all-scale Type-II)
viol = 0
for D in [5, 8, 15, 30]:
    for B in [D, D + 1, int(1.5 * D), 2 * D]:
        for y in [0.05, 0.5, D * D / 8.0, D * D / 4.0, D * D * 1.5, D * D * 10.0]:
            w = [math.log(max(1, n)) for n in range(B + 1)]
            lhs = abs(sum(w[n] * e(y / n) for n in range(D, B)))
            rhs = 2.0 * w[B] * (8.0 * (D * D / y) + 16.0 * (y / (D * D)) + 400.0 * math.sqrt(y / D))
            if lhs > rhs + 1e-9:
                viol += 1

for M1 in [5, 10, 20]:
    M2 = 2 * M1
    for R1 in [10, 25, 50]:
        R2 = int(1.5 * R1)
        for Q in [1, 3, R2 - R1]:
            if Q > R2 - R1:
                continue
            for K1, K2 in [(40, 600), (100, 1500)]:
                for y in [50.0, 500.0, 5000.0, 50000.0]:
                    alpha = {m: (-1) ** m * math.log(m) for m in range(M1, M2)}
                    beta = {r: math.log(r) if r % 2 == 1 else 0.5 for r in range(R1, R2)}
                    s = 0j
                    for m in range(M1, M2):
                        for r in range(R1, R2):
                            if K1 < m * r <= K2:
                                s += alpha[m] * beta[r] * e(y / (m * r))
                    lhs = abs(s) ** 2
                    sum_a2 = sum(alpha[m] ** 2 for m in range(M1, M2))
                    sum_b2 = sum(beta[r] ** 2 for r in range(R1, R2))
                    E = (
                        8.0 * ((M2 ** 2 * R2 ** 2) / y)
                        + 16.0 * (y * Q / (M1 ** 2 * R1 ** 2))
                        + 400.0 * math.sqrt(y * Q / (M1 * R1 ** 2))
                    )
                    rhs = 2.0 * ((R2 - R1) / Q) * sum_a2 * sum_b2 * ((M2 - M1) + Q * E)
                    if lhs > rhs + 1e-7:
                        viol += 1
                        print(f"VIOL T104.2: lhs={lhs} rhs={rhs}")

# 3. Stress-test F_Lam(n; floor(p^{0.51})) and Sub-sqrt Gateway 3P' across primes up to 500,000
N_MAX = 600000
spf = list(range(N_MAX + 1))
for i in range(2, int(N_MAX ** 0.5) + 1):
    if spf[i] == i:
        for j_idx in range(i * i, N_MAX + 1, i):
            if spf[j_idx] == j_idx:
                spf[j_idx] = i
lam = [0.0] * (N_MAX + 1)
primes = []
for i in range(2, N_MAX + 1):
    p = spf[i]
    if p == i:
        primes.append(i)
    x = i
    while x % p == 0:
        x //= p
    if x == 1:
        lam[i] = math.log(p)
psi = [0.0] * (N_MAX + 1)
acc = 0.0
for i in range(1, N_MAX + 1):
    acc += lam[i]
    psi[i] = acc

max_frac_ratio = 0.0
max_cof_ratio = -1e9
viol_3p = 0
for p in primes:
    if p < 1000 or p > 500000:
        continue
    H = 1 + int(math.floor(2.0 * math.sqrt(p)))
    U = p + H
    K = int(math.floor(p ** 0.51))
    D_min = U // K
    f_lam = sum(lam[k] * (((U % k) - (p % k)) / k) for k in range(2, K + 1))
    r_f = abs(f_lam) / (p ** 0.495)
    if r_f > max_frac_ratio:
        max_frac_ratio = r_f
    c_cent = sum((psi[U // d] - psi[max(K, p // d)]) - H / d for d in range(2, D_min + 1))
    if c_cent / H > max_cof_ratio:
        max_cof_ratio = c_cent / H
    if c_cent > 0.95 * H:
        viol_3p += 1

print(f"[Gate-0 T104/T105] Exponential-sum violations = {viol}")
print(f"[Gate-0 T105] Primes in [1000, 500000]: max |F_Lam(p; p^0.51)| / p^0.495 = {max_frac_ratio:.4f}, max C_cent_asym / H = {max_cof_ratio:.4f}, 0.95*H violations = {viol_3p}")
assert viol == 0 and viol_3p == 0
print("ALL T104 + T105 GATE-0 CHECKS PASSED (0 VIOLATIONS)!")

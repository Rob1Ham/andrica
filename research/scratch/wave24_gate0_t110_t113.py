#!/usr/bin/env python3
"""Gate-0 verification for Wave 24 Tasks T110, T111, T112, T113."""
import cmath
from fractions import Fraction
import math

# 1. T110: Exact polynomial bound sum_{d in Ioc D1 (5*D1//4)} ((5*D1 - 4*d)/D1)/d <= 1/8 for ALL D1 >= 1
viol_t110 = 0
max_t110 = 0.0
for D1 in range(1, 5000):
    D2 = (5 * D1) // 4
    pen = sum(((5 * D1 - 4 * d) / D1) / d for d in range(D1 + 1, D2 + 1))
    max_t110 = max(max_t110, pen)
    if pen > 0.125 + 1e-15:
        viol_t110 += 1
print(f"[T110] Linear taper harmonic bound <= 1/8 = 0.125 across D1=1..4999: viol={viol_t110}, max={max_t110:.6f}")
assert viol_t110 == 0

# 2. T111: Partial fraction & step lower bound for Delta_q(m) = Y_q / ((m-1)(m+q-1)) - Y_q / (m(m+q))
#    plus empirical norm check of |sum_{b in [D, B)} e(y / b)| <= 8 * D^2 / y + C0 * y^(1/6) * D^(1/3)
viol_pf = 0
viol_step = 0
for D in [5, 6, 10, 25, 60]:
    for q in range(1, D):
        for m in range(D, 2 * D + 1):
            lhs = Fraction(1, (m - 1) * (m + q - 1)) - Fraction(1, m * (m + q))
            rhs = Fraction(1, (m - 1) * (m + q - 1) * (m + q)) + Fraction(1, (m - 1) * m * (m + q))
            if lhs != rhs:
                viol_pf += 1
            if lhs > Fraction(5, 2 * D**3) or lhs < Fraction(2, 81 * D**3):
                viol_pf += 1
            if m >= D + 1:
                # Compare Delta at (m - 1) vs m (as j increases, m decreases from m to m - 1):
                d_hi = Fraction(1, (m - 2) * (m + q - 2)) - Fraction(1, (m - 1) * (m + q - 1))
                d_lo = lhs
                if d_hi - d_lo < Fraction(1, 81 * D**4):
                    viol_step += 1

max_ratio_t111 = 0.0
for D in [5, 8, 13, 25, 50, 100, 200]:
    for B in [D + 1, (3 * D) // 2, 2 * D]:
        for exp_y in [0.5, 1.5, 2.0, 2.3, 2.6, 3.0, 3.5, 3.9, 4.2, 5.0]:
            y = D ** exp_y
            s = abs(sum(cmath.exp(2j * math.pi * y / b) for b in range(D, B)))
            rem = max(0.0, s - 8.0 * (D * D / y))
            r = rem / ((y ** (1.0 / 6.0)) * (D ** (1.0 / 3.0)))
            max_ratio_t111 = max(max_ratio_t111, r)
print(f"[T111] Partial fraction & 1/(81 D^4) step viol={viol_pf + viol_step}, max empirical C0={max_ratio_t111:.4f}")
assert viol_pf == 0 and viol_step == 0

# 3. T112: Exact Fraction verification of EVERY exponent in (theta=53/100, target=999/2000, j=63/2000, v=639/4000, q=123/2000)
#    Checking BOTH Type I_1 (M <= V = X^v) AND Type I_2 (M <= V^2 = X^{2v}) when using 1-step Weyl:
#    Wait: in Type I_2, for each m in [1, V^2], D_m ~ K_lo / m >= X^{1/2} / m and Y_m = y / m <= X^{1+j} / m!
#    With norm_sum_typeI_weyl_one_sixth_all_pos_le:
#      Term A (sub-qtr): D_hi^2 / Y_m = (K_hi / m)^2 / (y / m) = K_hi^2 / (m * y) <= K_hi^2 / y <= X^{2*theta - 1};
#        summed over m <= V^2 (even WITHOUT 1/m!): V^2 * X^{2*theta - 1} = X^{2v + 2*theta - 1}!
#      Term B (Weyl 1/6, 2/3): Y_m^{1/6} * D_hi^{1/3} !!
#        HOLD ON!! CHECK D_hi^{1/3} vs D_lo^{1/3}!!
#        In dyadic decomposition over D' in [K_lo / m, K_hi / m]: D' GROWS UP TO K_hi / m = X^theta / m!!
#        SO Y_m^{1/6} * (D')^{1/3} AT THE TOP DYADIC BLOCK D' = X^theta / m IS:
#          (X^{1+j} / m)^{1/6} * (X^theta / m)^{1/3} = X^{(1 + j + 2*theta) / 6} * m^{-1/2}!!
#        Summed over m <= V^2 (sum_{m <= V^2} m^{-1/2} <= 2 * V = 2 * X^v):
#          EXPONENT IS (1 + j + 2*theta) / 6 + v, NOT (2 + j)/6 + v (which used D = X^{1/2}/m instead of X^theta/m)!!
theta = Fraction(53, 100)
target = Fraction(999, 2000)
j = Fraction(63, 2000)
v = Fraction(639, 4000)
q = Fraction(123, 2000)

e_I_top = (Fraction(1, 1) + j + 2 * theta) / 6 + v
print(f"[T112 CRITICAL CHECK] At D' = X^theta / m (top of band!), e_I_top = {e_I_top} ({float(e_I_top):.6f}) vs target = {float(target):.6f}!")

# Search exact LP for TRUE top-of-band exponent e_I_top = (1 + j + 2*theta)/6 + v!
# Constraints for < 1/2:
#   j > theta - 1/2
#   q > 2*theta - 1
#   (1 + j + 2*theta)/6 + v < 1/2  =>  v < 1/3 - theta/3 - j/6
#   theta/2 - v/4 + (1 + j + q)/4 < 1/2  =>  2*theta - v + 1 + j + q < 2
# Substitute j -> theta - 1/2, q -> 2*theta - 1, v -> 1/3 - theta/3 - (theta - 1/2)/6 = 5/12 - theta/2:
#   2*theta - (5/12 - theta/2) + 1 + (theta - 1/2) + (2*theta - 1) < 2
#   (2 + 1/2 + 1 + 2)*theta + (-5/12 + 1 - 1/2 - 1) < 2
#   (11/2)*theta - 11/12 < 2  <=>  (11/2)*theta < 35/12  <=>  theta < 35 / 66 = 0.53030303...!!
th_true_l1 = Fraction(35, 66)
print(f"  => TRUE L1 supremum (accounting for D' = X^theta / m at top of band!) is 35/66 = {float(th_true_l1):.6f}!")

# Check theta = 53/100 = 0.530000 < 35/66 = 0.530303...!! IT STILL WORKS AT 53/100!! Let's find exact Fraction certificate!
best_slack = Fraction(-1, 1)
best_params = None
# Midpoint of optimal LP at theta = 53/100:
# Need delta > 0 with:
#   j >= 53/100 - (1/2 - d) = 3/100 + d + s
#   q >= 2*(53/100 - (1/2 - d)) = 6/100 + 2d + 2s
#   v <= (1/2 - d - s) - (1 + j + 106/100)/6
#   (53/100)/2 - v/4 + (1 + j + q)/4 <= 1/2 - d - s
d_test = Fraction(1, 20000)
j_opt = Fraction(3, 100) + Fraction(2, 20000)          # 602 / 20000 = 301 / 10000
q_opt = Fraction(6, 100) + Fraction(4, 20000)          # 1204 / 20000 = 301 / 5000
tar_opt = Fraction(1, 2) - d_test                      # 9999 / 20000
# Upper bound for v from e_I_top <= tar_opt - s:
v_ub = tar_opt - (Fraction(1, 1) + j_opt + 2 * theta) / 6
# Lower bound for v from e_II_sqrt <= tar_opt - s:
v_lb = 2 * theta + Fraction(1, 1) + j_opt + q_opt - 4 * tar_opt
v_opt = (v_ub + v_lb) / 2
terms_53 = {
    "JF_err": theta - j_opt,
    "I_subqtr_no_inv_m": 2 * v_opt + 2 * theta - Fraction(1, 1),
    "I_weyl_top": (Fraction(1, 1) + j_opt + 2 * theta) / 6 + v_opt,
    "II_diag": theta - q_opt / 2,
    "II_subqtr": (4 * theta - v_opt - Fraction(1, 1)) / 2,
    "II_lin": (Fraction(1, 1) + j_opt + q_opt - v_opt) / 2,
    "II_sqrt": theta / 2 - v_opt / 4 + (Fraction(1, 1) + j_opt + q_opt) / 4,
}
slack_53 = tar_opt - max(terms_53.values())
print(f"  [EXACT Cert @ theta=53/100] tar={tar_opt}, j={j_opt}, v={v_opt}, q={q_opt}: min_slack = +{slack_53} ({float(slack_53):+.7f})")
for k, val in terms_53.items():
    print(f"    {k:20s}: {str(val):>14s} ({float(val):.6f}) < {float(tar_opt):.6f}")
assert slack_53 > 0

# Also check theta = 13/25 = 52/100 = 0.52 (huge slack, super small denominators!):
th_52 = Fraction(13, 25)
tar_52 = Fraction(199, 400)
j_52 = Fraction(11, 400)
q_52 = Fraction(11, 200)
v_52 = Fraction(59, 400)
terms_52 = {
    "JF_err": th_52 - j_52,
    "I_subqtr_no_inv_m": 2 * v_52 + 2 * th_52 - Fraction(1, 1),
    "I_weyl_top": (Fraction(1, 1) + j_52 + 2 * th_52) / 6 + v_52,
    "II_diag": th_52 - q_52 / 2,
    "II_subqtr": (4 * th_52 - v_52 - Fraction(1, 1)) / 2,
    "II_lin": (Fraction(1, 1) + j_52 + q_52 - v_52) / 2,
    "II_sqrt": th_52 / 2 - v_52 / 4 + (Fraction(1, 1) + j_52 + q_52) / 4,
}
slack_52 = tar_52 - max(terms_52.values())
print(f"  [Compare theta=52/100] min_slack = +{slack_52} ({float(slack_52):+.6f})")

# 4. T113: Verify canonicalDiscriminantWitnessSet root bound |w| <= A + A//4 + 2, c % (2k) == w % (2k),
#    and global (k, w) -> (r, c) injectivity across r in [1, 2*A]!
viol_t113 = 0
tot_wit = 0
for A in range(8, 95):
    seen_kw = {}
    for r in range(1, 2 * A + 1):
        m = A * A + r
        if math.gcd(m, 210) != 1:
            continue
        # Enumerate canonical witnesses directly from definition in T109!
        for k in range(1, A // 7 + 1):
            for c in range(1, A // 4 + 3):
                B = 2 * A * k + c
                D = B * B - 4 * k * k * m
                if D < 0:
                    continue
                sD = math.isqrt(D)
                if sD * sD != D:
                    continue
                cand_ws = [sD] if sD == 0 else [-sD, sD]
                for w in cand_ws:
                    Bw = B - w
                    if not (0 < Bw <= 2 * k * k * A and Bw % (2 * k * k) == 0):
                        continue
                    mid = 2 * k * (w - c)
                    if not (-Bw < mid <= Bw):
                        continue
                    tot_wit += 1
                    if abs(w) > A + (A // 4 + 2):
                        viol_t113 += 1
                    if (c - w) % (2 * k) != 0:
                        viol_t113 += 1
                    key = (k, w)
                    if key in seen_kw and seen_kw[key] != (r, c):
                        viol_t113 += 1
                    seen_kw[key] = (r, c)
print(f"[T113] Canonical witness |w| <= A + A//4 + 2, c == w (mod 2k), & (k, w) injectivity: {tot_wit:,} witnesses, viol={viol_t113}")
assert viol_t113 == 0

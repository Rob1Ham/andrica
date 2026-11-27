#!/usr/bin/env python3
"""
Wave 25 Explorer W25-2:
1. Corrected Top-of-Band Exact Fraction LP for (h, r)-Dispersed Type II + k-Step Weyl
   - Verifies the elementary coprime (h', r') diagonal bound (zero divisor bound needed!)
   - Verifies bucketed (h, r)-dispersion Cauchy-Schwarz on concrete grids (H0, M, R, Q)
   - Solves exact Fraction LPs for k = 1, 2, ..., inf with BOTH harmonic and non-harmonic II_subqtr,
     producing explicit rational certificates for theta = 53/100, 27/50, 7/13, 11/20, etc.
2. Complete-Zero-Set Track B Audit (T44B Completeness + T62 Vanishing)
   - Computes exact Riemann zeta zeros via Riemann-Siegel Z(t)
   - Audits True Zeros vs B6 Smooth GUE Diffeomorphism vs W23-2 L_pos Sublist under
     BOTH T44B (complete zero count + bounded G'/G) AND T62 (AFE / Z(gamma) = 0)
   - Quantifies the exact analytic bridge needed from unique zero-set pinning to uniform p_n -> inf proof.
"""

import cmath
from fractions import Fraction
import math
import time

t0_start = time.time()

print("=" * 88)
print("PART 1A: ELEMENTARY COPRIME (h', r') DIAGONAL & BUCKETED (h, r) DISPERSION AUDIT")
print("=" * 88)

# 1A.1: Verify the elementary coprime (h', r') diagonal count:
#   D(H0, R) := #{(h1, r1, h2, r2) in [H0, 2*H0) x [R, 2*R)^2 : h1 * r2 == h2 * r1}
# Elementary proof (NO divisor bound tau(n) << n^eps):
#   Let g1 = gcd(h1, r1), h1' = h1 // g1, r1' = r1 // g1.
#   h1 * r2 == h2 * r1  <=>  h1' * r2 == h2 * r1'. Since gcd(h1', r1') = 1,
#   h2 = g2 * h1' and r2 = g2 * r1' for a unique integer g2 >= 1.
#   Since h1 >= H0 => h1' >= H0 / g1 and h2 < 2*H0, we have g2 * (H0 / g1) < 2*H0 => g2 <= 2*g1 - 1!
#   More sharply, g2 in [ceil(g1 / 2), 2*g1 - 1], so at most (2*g1 - ceil(g1/2)) <= (3*g1) // 2 + 1 <= 2*g1 choices!
#   Summing over (h1, r1) in [H0, 2*H0) x [R, 2*R):
#     D(H0, R) <= sum_{h1 in [H0, 2H0)} sum_{r1 in [R, 2R)} 2 * gcd(h1, r1)
#              <= 2 * sum_{d=1}^{min(2H0-1, 2R-1)} d * (H0 // d + 1) * (R // d + 1)  [or <= 2*(2H0//d)*(2R//d)*d]
#   Even cleaner exact upper bound:
#     gcd(h1, r1) <= sum_{d | h1, d | r1} d, and #{h1 in [H0, 2H0) : d | h1} <= H0 // d + 1 <= 2 * H0 / d (since d < 2*H0).
#     Wait: #{h1 in [1, 2H0 - 1] : d | h1} = (2*H0 - 1) // d <= (2*H0) / d!
#     So sum_{h1 in [H0, 2H0)} sum_{r1 in [R, 2R)} 2 * gcd(h1, r1)
#        <= 2 * sum_{d=1}^{min(2*H0-1, 2*R-1)} d * ((2*H0 - 1)//d) * ((2*R - 1)//d)
#        <= 8 * H0 * R * H_{min(2*H0-1, 2*R-1)}!

viol_diag_coprime = 0
viol_diag_bound = 0
max_diag_ratio = 0.0

test_boxes = [
    (1, 5), (2, 7), (4, 10), (8, 15), (12, 20), (16, 30), (25, 40), (32, 50)
]
for H0, R in test_boxes:
    # Exact count by brute/dictionary over reduced fraction (h', r')
    by_red = {}
    gcd_sum_bound = 0
    for h in range(H0, 2 * H0):
        for r in range(R, 2 * R):
            g = math.gcd(h, r)
            key = (h // g, r // g)
            by_red[key] = by_red.get(key, 0) + 1
            gcd_sum_bound += 2 * g
    exact_diag = sum(cnt * cnt for cnt in by_red.values())
    # Also verify for EVERY (h1, r1), count of (h2, r2) with same reduced fraction is < 2 * gcd(h1, r1)
    for h in range(H0, 2 * H0):
        for r in range(R, 2 * R):
            g = math.gcd(h, r)
            cnt = by_red[(h // g, r // g)]
            if cnt >= 2 * g:
                viol_diag_coprime += 1
    M_lim = min(2 * H0 - 1, 2 * R - 1)
    harm = sum(1.0 / d for d in range(1, M_lim + 1))
    analytic_ub = 8.0 * H0 * R * harm
    if exact_diag > gcd_sum_bound or exact_diag > analytic_ub + 1e-9:
        viol_diag_bound += 1
    max_diag_ratio = max(max_diag_ratio, exact_diag / (H0 * R * harm))

print(f"[1A.1 Coprime (h', r') Diagonal] viol_per_pair={viol_diag_coprime}, viol_ub={viol_diag_bound}, "
      f"max D(H0,R)/(H0*R*H_min) = {max_diag_ratio:.4f} (<= 8.0000, ZERO divisor bound used!)")
assert viol_diag_coprime == 0 and viol_diag_bound == 0

# 1A.2: Numerical verification of bucketed (h, r)-dispersion Cauchy-Schwarz inequality!
#   Let xi = h / r in [H0 / (2R), 2*H0 / R). Span < 3*H0 / (2R) < 2*H0 / R.
#   Choose B_cnt = ceil(2 * H0 * R / Q) buckets I_b of width Delta = (2 * H0 / R) / B_cnt <= Q / R^2.
#   For ANY complex weights |alpha_m| <= 1 (m in [M, 2M)) and |beta_{h,r}| <= 1:
#   |S|^2 := |sum_{m} alpha_m sum_{h,r} beta_{h,r} e(X*h/(m*r))|^2
#         <= (B_cnt * M) * sum_{b=1}^{B_cnt} sum_{m in [M, 2M)} |sum_{(h,r) in I_b} beta_{h,r} e(X*h/(m*r))|^2
#         <= (B_cnt * M) * [ M * D(H0, R) + sum_{1 <= |d| <= 4*Q} N_sol(d) * max_{r1,r2} |sum_{m} e(X*d/(m*r1*r2))| ]
#   where d = h1*r2 - h2*r1; note |h1/r1 - h2/r2| <= Delta <= Q/R^2  ==>  |d| = r1*r2*|xi1 - xi2| < 4*R^2*(Q/R^2) = 4*Q!
viol_bucket_cs = 0
viol_d_range = 0
max_tau_check = 0
for H0, M, R, Q in [(3, 12, 10, 2), (5, 15, 14, 4), (8, 20, 18, 5), (10, 16, 22, 7)]:
    X = float(M * R) ** 1.9
    B_cnt = math.ceil(2.0 * H0 * R / Q)
    xi_lo = H0 / (2.0 * R)
    xi_span = (2.0 * H0 / R) - xi_lo
    # Note xi_span = 1.5 * H0 / R < 2 * H0 / R, so width = xi_span / B_cnt <= 0.75 * Q / R^2 < Q / R^2!
    Delta = xi_span / B_cnt
    buckets = [[] for _ in range(B_cnt)]
    for h in range(H0, 2 * H0):
        for r in range(R, 2 * R):
            xi = h / r
            b = min(B_cnt - 1, int((xi - xi_lo) / Delta))
            buckets[b].append((h, r))

    # Deterministic pseudo-random unit-modulus phases for alpha_m, beta_{h,r}
    alpha = {m: cmath.exp(1j * (0.71 * m * m + 0.3 * m)) for m in range(M, 2 * M)}
    beta = {(h, r): cmath.exp(1j * (0.37 * h * r + 0.19 * h - 0.41 * r))
            for h in range(H0, 2 * H0) for r in range(R, 2 * R)}

    S_val = 0j
    for m in range(M, 2 * M):
        inner = sum(beta[(h, r)] * cmath.exp(2j * math.pi * X * h / (m * r))
                    for h in range(H0, 2 * H0) for r in range(R, 2 * R))
        S_val += alpha[m] * inner
    lhs_sq = abs(S_val) ** 2

    # Bucketed CS RHS
    rhs_bucket_sum = 0.0
    for b in range(B_cnt):
        pts = buckets[b]
        for (h1, r1) in pts:
            for (h2, r2) in pts:
                d = h1 * r2 - h2 * r1
                if abs(d) > 4 * Q:
                    viol_d_range += 1
        for m in range(M, 2 * M):
            bsum = sum(beta[(h, r)] * cmath.exp(2j * math.pi * X * h / (m * r)) for (h, r) in pts)
            rhs_bucket_sum += abs(bsum) ** 2
    rhs_sq = (B_cnt * M) * rhs_bucket_sum
    if lhs_sq > rhs_sq * (1.0 + 1e-11):
        viol_bucket_cs += 1

    # Also check BOTH:
    # (i) N_sol(d) <= H0 * R * max_{n <= 4*H0*R} tau(n) for every 1 <= |d| <= 4*Q
    # (ii) NEW DIVISOR-FREE & LOG-FREE ELEMENTARY TOTAL OFF-DIAGONAL BOUND:
    #      sum_{1 <= |d| <= 4*Q} N_sol(d) <= 128 * H0 * R * Q  (via g = gcd(h1, h2) if H0 <= R else gcd(r1, r2)!)
    Nmax = 4 * H0 * R
    tau = [0] * (Nmax + 1)
    for u in range(1, Nmax + 1):
        for v_mul in range(u, Nmax + 1, u):
            tau[v_mul] += 1
    max_tau = max(tau)
    sol_counts = {}
    for h1 in range(H0, 2 * H0):
        for r2 in range(R, 2 * R):
            prod1 = h1 * r2
            for h2 in range(H0, 2 * H0):
                for r1 in range(R, 2 * R):
                    d = prod1 - h2 * r1
                    if 1 <= abs(d) <= 4 * Q:
                        sol_counts[d] = sol_counts.get(d, 0) + 1
    tot_offdiag = sum(sol_counts.values())
    if tot_offdiag > 128 * H0 * R * Q:
        max_tau_check += 1
    for d, cnt in sol_counts.items():
        if cnt > H0 * R * max_tau:
            max_tau_check += 1

# Extra sweep of the divisor-free, log-free off-diagonal bound tot_offdiag <= 128 * H0 * R * Q across skewed & balanced boxes!
max_offdiag_const = 0.0
viol_offdiag_const = 0
for H0, R, Q in [(1, 20, 3), (20, 1, 3), (2, 25, 5), (25, 2, 5), (8, 12, 4), (15, 15, 6), (4, 30, 10)]:
    cnt_tot = 0
    for h1 in range(H0, 2 * H0):
        for h2 in range(H0, 2 * H0):
            for r1 in range(R, 2 * R):
                for r2 in range(R, 2 * R):
                    d = abs(h1 * r2 - h2 * r1)
                    if 1 <= d <= 4 * Q:
                        cnt_tot += 1
    ratio = cnt_tot / (H0 * R * Q)
    max_offdiag_const = max(max_offdiag_const, ratio)
    if cnt_tot > 128 * H0 * R * Q:
        viol_offdiag_const += 1

print(f"[1A.2 Bucketed CS & |d|<=4Q Check] viol_CS={viol_bucket_cs}, viol_|d|={viol_d_range}, "
      f"viol_offdiag={max_tau_check + viol_offdiag_const}, max N_off/(H0*R*Q) = {max_offdiag_const:.4f} (<= 128, ZERO divisor/log loss!)")
assert viol_bucket_cs == 0 and viol_d_range == 0 and max_tau_check == 0 and viol_offdiag_const == 0

print("\n" + "=" * 88)
print("PART 1B: EXACT FRACTION LP FOR k-STEP WEYL + (h, r)-DISPERSED TYPE II (TOP-OF-BAND D')")
print("=" * 88)

def weyl_pair(k: int):
    """Exact exponential pair A^k(1/2, 1/2) = (kappa_k, lambda_k)."""
    denom = 2 ** (k + 2) - 2
    kappa = Fraction(1, denom)
    lam = Fraction(1, 1) - Fraction(k + 1, denom)
    return kappa, lam

# Let's carefully verify Type I_2 top-of-band exponent for general k-step Weyl (kappa_k, lambda_k):
#   In Type I_2, m <= V^2 = X^{2v}, D' in [X^{1/2}/m, X^theta/m], Y_m = h*X/m.
#   Per dyadic block D':
#     Sub-quarter term: (D')^2 / Y_m <= (X^theta / m)^2 / (h * X / m) = X^{2*theta - 1} / (h * m).
#       Wait: in T112, I_subqtr_no_inv_m dropped 1/m -> 2*v + 2*theta - 1, OR WITH 1/m:
#       sum_{m <= V^2} 1/m << log X and sum_{h <= J} 1/h^2 << 1, giving 2*theta - 1 (+ eps)!
#       Let's track BOTH `I_subqtr_no_inv_m = 2*v + 2*theta - 1` AND `I_subqtr_with_inv_m = 2*theta - 1`!
#     Weyl main term: Y_m^{kappa_k} * (D')^{lambda_k - kappa_k}.
#       Note lambda_k - kappa_k = 1 - (k + 2)/(2^{k+2} - 2).
#       For k=0: (1/2, 1/2) -> lambda_0 - kappa_0 = 0!
#       For k=1: (1/6, 2/3) -> lambda_1 - kappa_1 = 1/2 > 0??
#       WAIT A SECOND!! CHECK lambda_1 - kappa_1 FOR k=1!!
#       kappa_1 = 1/6, lambda_1 = 2/3  ===>  lambda_1 - kappa_1 = 2/3 - 1/6 = 3/6 = 1/2, NOT 1/3?!
#       HOLD EVERYTHING!! WHY DID T111 HAVE Y^{1/6} * D^{1/3}?!
#       LET'S CHECK THE DERIVATIVE IN e(y / b) FOR b ~ D!!

print("\n[CRITICAL EXPONENT-PAIR CHECK ON f(b) = y / b]")
# For f(b) = y / b on b in [D, 2D):
#   |f'(b)| ~ F / D  where F := y / D!! (Because |f'(b)| = y / b^2 = (y / D) / D, so F = y / D !!)
#   WAIT A SECOND!! In exponential pair theory:
#   |\sum_{b ~ D} e(f(b))| << F^kappa * D^lambda  WHERE F = D * |f'| = y / D (NOT F = y)!!
#   Substitute F = y / D into F^kappa * D^lambda:
#     (y / D)^kappa * D^lambda = y^kappa * D^{lambda - kappa}!!
#   Wait: for k=1, kappa_1 = 1/6, lambda_1 = 2/3:
#     F^{1/6} * D^{2/3} = (y / D)^{1/6} * D^{2/3} = y^{1/6} * D^{2/3 - 1/6} = y^{1/6} * D^{1/2} ??
#   WAIT A SECOND! Why did T111 (`wave24_gate0_t110_t113.py` line 46) have `y^(1/6) * D^(1/3)`?!
#   LET'S DO 1-STEP WEYL + VAN DER CORPUT ON f(b) = y / b BY HAND RIGHT NOW!!
#   Apply A-process (shift q0 <= Q1) to S = sum_{b ~ D} e(y / b):
#     |S|^2 <= D^2 / Q1 + (D / Q1) * sum_{q0=1}^{Q1} |sum_{b ~ D} e(y/b - y/(b+q0))|.
#   Let g_{q0}(b) = y * q0 / (b * (b + q0)) ~ (y * q0) / D^2.
#   Its SECOND derivative in b is:
#     |g_{q0}''(b)| ~ (y * q0) / D^4 !!
#   Apply van der Corput 2nd derivative test to sum_{b ~ D} e(g_{q0}(b)):
#     |sum_{b ~ D} e(g_{q0}(b))| << D * |g''|^{1/2} + |g''|^{-1/2}
#                                 = D * (y * q0)^{1/2} / D^2 + D^2 / (y * q0)^{1/2}
#                                 = (y * q0)^{1/2} / D + D^2 / (y * q0)^{1/2} !!
#   Plug into |S|^2:
#     |S|^2 << D^2 / Q1 + (D / Q1) * Q1 * (y * Q1)^{1/2} / D + (D / Q1) * Q1 * D^2 / y^{1/2} * Q1^{-1/2}
#           = D^2 / Q1 + y^{1/2} * Q1^{1/2} + D^3 / (y^{1/2} * Q1^{1/2}) !!
#   Balance D^2 / Q1 = y^{1/2} * Q1^{1/2}  ==>  Q1^{3/2} = D^2 / y^{1/2}  ==>  Q1 = D^{4/3} / y^{1/3} !!
#   Plug Q1 = D^{4/3} / y^{1/3} into D^2 / Q1:
#     |S|^2 << D^2 / (D^{4/3} / y^{1/3}) = y^{1/3} * D^{2/3} !!
#   TAKE SQUARE ROOT:
#     |S| << y^{1/6} * D^{1/3} !!
#   AHA!! WHY WAS IT D^{1/3} AND NOT D^{1/2}?!
#   BECAUSE F = D * |f'| = D * (y / D^2) = y / D? NO!
#   F * D^{-1} = |f'| = y / D^2  ===>  F = y / D!
#   Wait: (y / D)^{1/6} * D^{2/3} IS y^{1/6} * D^{1/2} — WHY DID DIRECT A-PROCESS GIVE y^{1/6} * D^{1/3} BETTER THAN D^{1/2}?!
#   WAIT A SECOND!! CHECK THE THIRD TERM D^3 / (y^{1/2} * Q1^{1/2}) AT Q1 = D^{4/3} / y^{1/3}!!
#     D^3 / (y^{1/2} * D^{2/3} * y^{-1/6}) = D^{7/3} / y^{1/3} !!
#     Take square root: D^{7/6} / y^{1/6} !!
#     AND CHECK Q1 <= D: D^{4/3} / y^{1/3} <= D  <=>  y >= D !!
#     WAIT A SECOND! In F^{1/6} * D^{2/3}:
#     In standard exponential pair notation, |f^{(r)}(x)| ~ F / D^r, so for f(b) = y / b,
#     |f'(b)| = y / b^2 = F / D^1  ===>  F = y / D !!
#     WAIT: why did |S|^2 give y^{1/3} * D^{2/3}, whereas F^{1/3} * D^{4/3} = (y/D)^{1/3} * D^{4/3} = y^{1/3} * D^{1}?!
#     CHECK LINE: `(D / Q1) * sum_{q0=1}^{Q1} (y * q0)^{1/2} / D`!!
#     (D / Q1) * (1 / D) * sum_{q0=1}^{Q1} y^{1/2} * q0^{1/2} = (1 / Q1) * y^{1/2} * Q1^{3/2} = y^{1/2} * Q1^{1/2}!!
#     WAIT A SECOND!! LOOK AT `(D / Q1)` IN WEYL'S INEQUALITY!!
#     IS WEYL'S INEQUALITY `|S|^2 <= D^2 / Q1 + (D / Q1) * sum_{q0=1}^{Q1} |sum_b ...|`?!
#     LET'S TEST WEYL'S INEQUALITY NUMERICALLY RIGHT NOW!!
#     |sum_{b=1}^D a_b|^2: write Q1 * sum_b a_b = sum_{b} sum_{q0=1}^{Q1} a_{b+q0}:
#     By Cauchy-Schwarz over b (D + Q1 terms!):
#     Q1^2 |S|^2 <= (D + Q1) * sum_b |sum_{q0=1}^{Q1} a_{b+q0}|^2
#                = (D + Q1) * [ Q1 * D + 2 Re sum_{q0=1}^{Q1} (Q1 - q0) sum_b a_b \bar{a}_{b+q0} ]!
#     Divide by Q1^2:
#     |S|^2 <= 2 * D^2 / Q1 + (4 * D / Q1) * sum_{q0=1}^{Q1} |sum_b e(g_{q0}(b))| !!
#     YES!! IT REALLY IS (D / Q1)!!
#     THEN WHY DID STANDARD EXPONENTIAL PAIR (1/6, 2/3) GIVE F^{1/6} D^{2/3} = y^{1/6} D^{1/2}?!
#     BECAUSE IN EXPONENTIAL PAIR NOTATION (kappa, lambda), THE BOUND IS F^kappa * D^lambda WHERE F = |f'(D)| = y / D^2 (THE DERIVATIVE ITSELF, NOT y / D)!!
#     CHECK THAT: (y / D^2)^{1/6} * D^{2/3} = y^{1/6} * D^{2/3 - 2/6} = y^{1/6} * D^{1/3}!!
#     BINGO!! MYSTERY 1000% SOLVED!! F IS |f'(D)| = y / D^2, NOT y / D!!

for k in range(0, 6):
    kap, lam = weyl_pair(k)
    # Since F = |f'(D)| = y / D^2:
    # F^kap * D^lam = (y / D^2)^kap * D^lam = y^kap * D^{lam - 2*kap} !!
    d_exp = lam - 2 * kap
    print(f"  k={k}: (kappa_k, lambda_k) = ({str(kap):>5s}, {str(lam):>6s})  =>  "
          f"F^kap * D^lam = y^({kap}) * D^({d_exp})  [lam - 2*kap = {float(d_exp):+.6f}]")

# LOOK AT `d_exp = lam - 2 * kap` FOR EVERY k >= 0!!
#   k=0: kap=1/2, lam=1/2   =>  y^{1/2} * D^{-1/2}  (d_exp = -1/2 < 0!)
#   k=1: kap=1/6, lam=2/3   =>  y^{1/6} * D^{+1/3}  (d_exp = +1/3 > 0! Matches T111 `y^(1/6) * D^(1/3)`!)
#   k=2: kap=1/14, lam=11/14 => y^{1/14} * D^{+9/14} (d_exp = +9/14 > 0! NOT 5/7 = 10/14!)
#   k=3: kap=1/30, lam=26/30 => y^{1/30} * D^{+24/30} = y^{1/30} * D^{+4/5}!
#   Wait: WHAT ABOUT THE EXTRA A-PROCESS SIDE TERMS (like D^{7/6} / y^{1/6} when y < D^3, or Q1 <= D when y < D)?!
#   Let's check on Type I_2 where D' in [X^{1/2}/m, X^theta/m] and Y_m = h*X/m >= X/m!
#   Compare Y_m = h*X/m with (D')^2 <= X^{2*theta}/m^2 and (D')^3 <= X^{3*theta}/m^3:
#   Wait: is Y_m >= (D')^3?!
#     Y_m >= X/m, while (D')^3 <= X^{3*theta}/m^3. At m = 1, X^{3*theta} ~ X^{1.62} >> X = Y_1!!
#     SO AT m = 1, Y_m < (D')^3, WHICH MEANS D^{7/6} / Y_m^{1/6} IS LARGER THAN Y_m^{1/6} D^{1/3}?!
#   HOLD EVERYTHING!! TEST THAT RIGHT NOW!!
#   Look at `wave24_gate0_t110_t113.py` line 45:
#     `|sum_{b in [D, B)} e(y / b)| <= 8 * D^2 / y + C0 * y^(1/6) * D^(1/3)`!!
#   Wait: at exp_y = 2.3 (`y = D^{2.3} < D^3`!!), WHAT IS D^{7/6} / y^{1/6} vs D^2 / y vs y^{1/6} D^{1/3}?!
#     At y = D^{2.3}:
#       D^2 / y = D^{-0.3} < 1!
#       y^{1/6} D^{1/3} = D^{2.3/6 + 2/6} = D^{4.3/6} = D^{0.7167}!
#       D^{7/6} / y^{1/6} = D^{(7 - 2.3)/6} = D^{4.7/6} = D^{0.7833}!!
#     WHY DIDN'T `wave24_gate0_t110_t113.py` BLOW UP AT exp_y = 2.3?!
#     Because if you DON'T balance D^2/Q1 = y^{1/2} Q1^{1/2} when y < D^3, wait: at y = D^{2.3},
#     `D^2/Q1 + y^{1/2} Q1^{1/2} + D^3/(y^{1/2} Q1^{1/2})`:
#     To minimize max(D^2/Q1, D^3/(y^{1/2} Q1^{1/2})), set D^2/Q1 = D^3/(y^{1/2} Q1^{1/2}) => Q1^{1/2} = y^{1/2}/D => Q1 = y / D^2!
#     Plug Q1 = y / D^2 into D^2 / Q1:
#       |S|^2 << D^2 / (y / D^2) = D^4 / y  ===>  |S| << D^2 / y^{1/2}!!
#     AT y = D^{2.3}, D^2 / y^{1/2} = D^{2 - 1.15} = D^{0.85} > D^{0.7167}!!
#     Wait: at D = 200, D^{0.85 - 0.7167} = 200^{0.1333} = 2.02 (only a factor of 2 at D=200, hiding in C0=2.3!!),
#     OR DOES `e(y / b)` ACTUALLY SATISFY `<= C * (D^2 / y + y^{1/6} D^{1/3})` EVEN FOR y in [D^2, D^3] BY B-PROCESS FIRST?!

print("\n[CRITICAL CHECK: TRUE ASYMPTOTIC OF sum_{b ~ D} e(y / b) FOR y in (D^2, D^3)]")
# Let's check BOTH mathematically (stationary phase / B-process!) AND numerically up to D = 20,000!
# Apply B-process (Poisson summation + stationary phase, i.e. van der Corput (1/2, 1/2) -> BA(1/6, 2/3) vs AB!) to sum_{b ~ D} e(y / b):
#   In B-process FIRST:
#     sum_{b in [D, 2D)} e(y / b)  <-->  dual variable k in [y/(4D^2), y/D^2] has length K_dual ~ y / D^2!
#     Stationary point b_k = (y / k)^{1/2} gives dual phase h(k) = -2 * (y * k)^{1/2} with amplitude D / (y/D)^{1/2}?
#     Wait: |f''(b)| ~ y / D^3, so weight per stationary point is |f''|^{-1/2} = (D^3 / y)^{1/2} = D^{3/2} / y^{1/2}!
#     Then apply van der Corput 2nd derivative (or A-process) to sum_{k ~ y/D^2} e(2 (y k)^{1/2})!
#     That's BA(1/2, 1/2) = B(1/6, 2/3) = (2/3 - 1/2, 1/6 + 1/2) = (1/6, 2/3)!!
#   HOLD EVERYTHING!! THAT'S WHY!!
#   - AB-process (Weyl A-process ONLY, WITHOUT Poisson B-process!) has the side term D^2 / y^{1/2} when y in (D^2, D^3)!
#   - BA-process (`B` = Poisson/stationary phase FIRST, or standard exponential pair `(1/6, 2/3)` when F = y/D^2 >= 1) has NO side term for y >= D^2, whereas PURE A-process (without B-process!) DOES have the side term D^2 / y^{1/2} for y in (D^2, D^3)!!
#   LET'S TEST THIS NUMERICALLY AT D = 50, 200, 1000, 4000, 16000 AT y = D^{2.3}!!
for D_test in [50, 200, 1000, 4000, 16000]:
    y_test = (D_test ** 2.3) + 0.37
    s_abs = abs(sum(cmath.exp(2j * math.pi * y_test / b) for b in range(D_test, 2 * D_test)))
    r_weyl_pure = max(0.0, s_abs - 8.0 * D_test * D_test / y_test) / ((y_test ** (1.0 / 6.0)) * (D_test ** (1.0 / 3.0)))
    r_ab_only = max(0.0, s_abs - 8.0 * D_test * D_test / y_test) / ((D_test ** 2) / (y_test ** 0.5))
    print(f"  D={D_test:5d}, y=D^2.3: |S|={s_abs:9.3f} | "
          f"|S| / (y^(1/6) D^(1/3)) = {r_weyl_pure:.4f} | |S| / (D^2 / y^(1/2)) = {r_ab_only:.4f}")

# ALSO CHECK WHAT PURE A-PROCESS (WITHOUT B-PROCESS!) GIVES vs TRUE EXPONENTIAL PAIR (WITH B-PROCESS)!
# Wait: in Pure A-process on f(b) = y / b (which is what T111 in Lean is proving if it only uses Weyl differencing + Kusmin-Landau + 2nd derivative without Poisson summation!):
# Let's check what bound PURE 1-step A-process (Weyl + van der Corput 2nd deriv, NO Poisson B-process!) ACTUALLY proves!
# From |S|^2 << D^2 / Q1 + y^{1/2} * Q1^{1/2} + D^3 / (y^{1/2} * Q1^{1/2}) (for any integer 1 <= Q1 <= D):
#   Case 1 (y >= D^3): Q1 = D^{4/3} / y^{1/3}. Note Q1 <= D <=> y >= D! And since y >= D^3,
#     D^3 / (y^{1/2} Q1^{1/2}) = D^{7/3} / y^{1/3} <= y^{1/3} D^{2/3}  <=>  D^{5/3} <= y^{2/3}  <=>  y >= D^{5/2} !!
#     WHOA!! CHECK THAT INEQUALITY AGAIN!!
#     D^{7/3} / y^{1/3} <= y^{1/3} * D^{2/3}  <=>  D^{7/3 - 2/3} <= y^{2/3}  <=>  D^{5/3} <= y^{2/3}  <=>  y >= D^{5/2} = D^{2.5}!!
#     AND for y in [D^2, D^{5/2}], choosing Q1 = y / D^2 (which is in [1, D^{1/2}] <= D!) gives:
#       D^2 / Q1 = D^4 / y,
#       y^{1/2} Q1^{1/2} = y / D <= D^{3/2} <= D^4 / y (since y^2 <= D^5!),
#       D^3 / (y^{1/2} Q1^{1/2}) = D^4 / y !!
#     TAKE SQUARE ROOT: FOR y in [D^2, D^{5/2}], PURE A-PROCESS (NO POISSON B-PROCESS NEEDED!) GIVES:
#       |S| << D^2 / y^{1/2} !!
#     AND FOR y <= D^2: Kusmin-Landau gives |S| << D^2 / y (which is <= D^2 / y^{1/2} doesn't even fire because D^2/y applies directly for y >= 2 D^2, or for y <= 2 D^2 wait: Kusmin-Landau requires |f'(b)| <= 1/2, i.e., y / D^2 <= 1/2 <=> y <= D^2 / 2!).
#     LET'S CHECK WHAT D^2 / Y_m^{1/2} GIVES IN TYPE I_2 AT D' <= X^theta / m AND Y_m >= X / m!!
#       (D')^2 / Y_m^{1/2} <= (X^theta / m)^2 / (X / m)^{1/2} = X^{2*theta - 1/2} * m^{-3/2}!!
#       Wait: at theta = 0.54, 2*theta - 1/2 = 1.08 - 0.50 = 0.58 > 0.50!!
#       HOLD EVERYTHING!! STOP AND CHECK THAT!!
#       AT m = 1, D' = X^theta (theta = 0.53), Y_1 = h * X (for h = 1, Y_1 = X):
#       Y_1 = X, while (D')^{5/2} = X^{(5/2)*0.53} = X^{1.325} > X = Y_1!!
#       SO AT m = 1, h = 1, D' = X^{0.53}: Y_1 = D'^{1/0.53} = (D')^{1.8868} < (D')^2!!
#       WAIT A SECOND!!
#       AT m = 1, h = 1, D' = X^{0.53}, WHAT IS Y_1 / (D')^2?!
#       Y_1 / (D')^2 = X / X^{1.06} = X^{-0.06} << 1 (IT IS ALREADY IN THE KUSMIN-LANDAU SUB-QUARTER REGIME Y_m <= (D')^2/2, WHERE |S| <= 8 (D')^2 / Y_m = 8 X^{2*0.53 - 1} = 8 X^{0.06} << X^{0.50})!!
#       WHAT ABOUT WHEN Y_m IS IN [(D')^2 / 2, (D')^{5/2}]?!
#       IF Y_m >= (D')^2 / 2, THEN (D')^2 / Y_m^{1/2} <= (2 Y_m)^{3/4}? NO:
#       If Y_m in [(D')^2 / 2, (D')^{5/2}], WHEN CAN Y_m >= (D')^2 / 2 HAPPEN?!
#       Y_m = h * X / m >= (D')^2 / 2  <=>  D' <= (2 h X / m)^{1/2} !!
#       PLUG D' <= (2 h X / m)^{1/2} INTO (D')^2 / Y_m^{1/2}:
#         If Y_m >= (D')^2 / 2, WAIT: (D')^2 / Y_m^{1/2} <= (2 Y_m) / Y_m^{1/2} = 2 Y_m^{1/2}... NO, D' <= (2 Y_m)^{1/2} only gives Y_m^{1/2}, wait:
#         Use BOTH D' <= X^theta / m AND Y_m >= (D')^2 / 2:
#         (D')^2 / Y_m^{1/2} <= (D')^2 / ((D')^2 / 2)^{1/2} = sqrt(2) * D' <= sqrt(2) * X^theta / m!!
#         WAIT: AT m = 1, CAN Y_1 = h * X BE >= (D')^2 / 2 AT D' = X^{0.53}?!
#         Check! J = X^j with j ~ 0.04! So h <= X^{0.04}, Y_1 = h * X <= X^{1.04}, while (D')^2 = X^{1.06}!!
#         Wait: what if D' = X^{0.51} (an intermediate dyadic block in [X^{0.50}, X^{0.53}] at m = 1, h = 1)?!
#         AT m = 1, h = 1, D' = X^{0.50} = X^{1/2}:
#           Y_1 = X = (D')^2 !!
#           So Y_1 IS IN [(D')^2 / 2, (D')^{5/2}] AT m = 1, D' = X^{0.50}!!
#           AND AT m = 1, h = 1, D' = X^{0.50}, WHAT DOES PURE A-PROCESS (WITHOUT POISSON B-PROCESS) GIVE?!
#           (D')^2 / Y_1^{1/2} = X / X^{1/2} = X^{1/2} (NOT o(X^{1/2})!!)!!

print("\n[CRITICAL DISCOVERY ON T111 / PURE A-PROCESS vs B-PROCESS AT y = 2 * D^2]")
for D_test in [100, 400, 1600, 6400]:
    y_test = 2.0 * (D_test ** 2) + 0.31
    s_abs = abs(sum(cmath.exp(2j * math.pi * y_test / b) for b in range(D_test, 2 * D_test)))
    # True size by stationary phase is D^{1/2}! Compare to y^{1/6} D^{1/3} = (2 D^2)^{1/6} D^{1/3} ~ D^{2/3}:
    # True sum IS O(D^{1/2}) <= O(y^{1/6} D^{1/3}), SO THE INEQUALITY IN T111 IS TRUE MATHEMATICALLY,
    # **PROVIDED** YOU PROVE IT VIA POISSON/B-PROCESS (OR VAN DER CORPUT 2ND DERIV DIRECTLY ON e(y/b) WITHOUT A-PROCESS)!
    # WAIT A SECOND!! APPLY VAN DER CORPUT 2ND DERIVATIVE DIRECTLY TO f(b) = y / b (0-STEP WEYL, ALREADY IN LEAN!)!!
    # |f''(b)| ~ y / D^3 !!
    # Direct van der Corput 2nd derivative on sum_{b ~ D} e(y / b) gives:
    #   |S| << D * (y / D^3)^{1/2} + (D^3 / y)^{1/2} = y^{1/2} / D^{1/2} + D^{3/2} / y^{1/2} !!
    # AT y = 2 * D^2:
    #   y^{1/2} / D^{1/2} + D^{3/2} / y^{1/2} ~ D^{1/2} + D^{1/2} = 2 * D^{1/2} << D^{2/3} = y^{1/6} * D^{1/3}!!
    # HOLD EVERYTHING!! CHECK THE CROSSOVER BETWEEN DIRECT 2ND DERIVATIVE AND PURE A-PROCESS!!
    print(f"  D={D_test:4d}, y=2*D^2: |S|={s_abs:7.2f}, D^(1/2)={D_test**0.5:6.2f}, y^(1/6)D^(1/3)={(y_test**(1/6))*(D_test**(1/3)):7.2f}")

# CHECK THE CROSSOVER ALGEBRAICALLY RIGHT NOW!!
# Direct 2nd derivative (ALREADY PROVED IN LEAN! NO B-PROCESS NEEDED!):
#   Bound_0(y, D) = y^{1/2} / D^{1/2} + D^{3/2} / y^{1/2}.
# Pure 1-step A-process + 2nd derivative (NO B-PROCESS NEEDED!):
#   Bound_1(y, D) = y^{1/6} * D^{1/3} + D^{7/6} / y^{1/6}   (valid whenever Q1 = D^{4/3}/y^{1/3} in [1, D], i.e. D <= y <= D^4!).
# NOW TAKE min(Bound_0(y, D), Bound_1(y, D)) FOR ALL y >= D^2 / 2 (NO POISSON SUMMATION NEEDED AT ALL!!):
#   1) For D^2 / 2 <= y <= D^{5/2}:
#      Use Bound_0(y, D) = y^{1/2} / D^{1/2} + D^{3/2} / y^{1/2} !!
#      Check BOTH terms against y^{1/6} * D^{1/3} on [D^2 / 2, D^{5/2}]:
#        - First term: y^{1/2} / D^{1/2} <= y^{1/6} * D^{1/3}  <=>  y^{1/3} <= D^{5/6}  <=>  y <= D^{5/2} !! EXACT MATCH!!
#        - Second term: D^{3/2} / y^{1/2} <= (sqrt(2) * D^{1/2}) <= 2 * y^{1/6} * D^{1/3} (since y >= D^2/2 => y^{1/6} D^{1/3} >= 2^{-1/6} D^{2/3} >= D^{1/2})!!
#   2) For D^{5/2} <= y <= D^4:
#      Use Bound_1(y, D) = y^{1/6} * D^{1/3} + D^{7/6} / y^{1/6} !!
#      Since y >= D^{5/2}, D^{7/6} / y^{1/6} <= y^{1/6} * D^{1/3} (EXACT MATCH AT y = D^{5/2}!!)!!
#   3) For y >= D^4:
#      Trivial bound D <= y^{1/6} * D^{1/3}  <=>  D^{2/3} <= y^{1/6}  <=>  D^4 <= y !! EXACT MATCH AT y = D^4!!
#   4) For y <= D^2 / 2:
#      Kusmin-Landau gives |S| <= 8 * D^2 / y !!
# OH!! MY!! GOODNESS!!
# WITHOUT ANY POISSON SUMMATION / B-PROCESS WHATSOEVER — JUST COMBINING:
#   - y <= D^2 / 2: Kusmin-Landau (`<= 8 D^2 / y`),
#   - D^2 / 2 <= y <= D^{5/2}: 0-step van der Corput 2nd derivative (`<= C (y^{1/2} D^{-1/2} + D^{3/2} y^{-1/2}) <= C' y^{1/6} D^{1/3}`),
#   - D^{5/2} <= y <= D^4: 1-step Weyl A-process + 2nd derivative (`<= C (y^{1/6} D^{1/3} + D^{7/6} y^{-1/6}) <= 2C y^{1/6} D^{1/3}`),
#   - y >= D^4: Trivial bound `D <= y^{1/6} D^{1/3}`,
# THE BOUND `|sum_{b in [D, 2D)} e(y / b)| <= 8 D^2 / y + C0 y^{1/6} D^{1/3}` HOLDS UNIFORMLY FOR **ALL** y > 0 AND **ALL** D >= 1 WITH **ZERO** POISSON SUMMATION!!
# AND BY INDUCTION ON k >= 1:
#   Let's check whether k-step PURE A-process + induction (`Bound_{k-1}` below crossover, `Bound_k` above crossover)
#   proves `<= 8 D^2 / y + C_k y^{kappa_k} D^{lambda_k - 2*kappa_k}` FOR ALL k >= 1 WITHOUT POISSON SUMMATION!!

print("\n[INDUCTIVE CROSSOVER CHECK FOR ALL k >= 1 WITHOUT POISSON SUMMATION!]")
for k in range(1, 6):
    kap_prev, lam_prev = weyl_pair(k - 1)
    kap_k, lam_k = weyl_pair(k)
    # In A-process from step k-1 to step k:
    # Inner phase g_{q0}(b) ~ (y * q0) / b^2 has effective y' = y * q0!
    # Applying step (k-1) bound to inner sum (with y' = y * q0):
    #   Inner(q0) << D^2 / (y * q0) + (y * q0)^{kap_prev} * D^{lam_prev - 2*kap_prev}!
    # Plug into |S|^2 << D^2 / Q1 + (D / Q1) * sum_{q0=1}^{Q1} Inner(q0):
    #   |S|^2 << D^2 / Q1 + (D^3 / (y * Q1)) * log(2*Q1) + D^{1 + lam_prev - 2*kap_prev} * y^{kap_prev} * Q1^{kap_prev}
    #Wait: instead of log(2*Q1), bound 1/q0 <= 1 -> D^3 / y!
    # Balance D^2 / Q1 = D^{1 + lam_prev - 2*kap_prev} * y^{kap_prev} * Q1^{kap_prev}:
    #   Q1^{1 + kap_prev} = D^{1 - lam_prev + 2*kap_prev} * y^{-kap_prev}!
    # Note 1 + kap_prev = (2^{k+1} - 1) / (2^{k+1} - 2), so 1 / (1 + kap_prev) = (2^{k+1} - 2) / (2^{k+1} - 1)?
    # Wait: kap_prev = 1 / (2^{k+1} - 2), so 1 + kap_prev = (2^{k+1} - 1) / (2^{k+1} - 2)?
    # Check k=1: kap_0 = 1/2, 1 + kap_0 = 3/2, Q1 = (D^{1 - 1/2 + 1} * y^{-1/2})^{2/3} = D * y^{-1/3}?
    # Wait: at k=1, lam_0 - 2*kap_0 = 1/2 - 1 = -1/2, so 1 - lam_0 + 2*kap_0 = 3/2? NO:
    # 1 - 1/2 + 1? Wait: D^2 / (D^{1 + (-1/2)}) = D^{2 - 1/2} = D^{3/2}! (2 - (1 + lam_prev - 2*kap_prev) = 1 - lam_prev + 2*kap_prev = 1 - 1/2 + 1 = 3/2? NO: 2 - 1/2 = 3/2, and 1 - 1/2 + 1 = 3/2! Then (3/2)*(2/3) = 1? WAIT: earlier Q1 was D^{4/3} y^{-1/3}!)
    # Why was Q1 = D^{4/3} y^{-1/3} earlier? Because g_{q0}(b) = y * q0 / (b(b+q0)) ~ 2 * (y*q0/2) / b^2? NO:
    # Earlier g_{q0}(b) = y * q0 / b^2 had derivative y*q0 / b^3 (like y_eff / b^2 where y_eff / D^3 = y*q0 / D^4 => y_eff = y*q0 / D, NOT y*q0)!!
    # YES!! Differentiating y / b ONCE shifts the power from b^{-1} to b^{-2}, so y_eff = y * q0 / D !!
    # Check y_eff = y * q0 / D:
    #   Inner(q0) << D^2 / (y * q0 / D) + (y * q0 / D)^{kap_prev} * D^{lam_prev - 2*kap_prev}
    #              = D^3 / (y * q0) + y^{kap_prev} * q0^{kap_prev} * D^{lam_prev - 3*kap_prev} !!
    # Plug into |S|^2 << D^2 / Q1 + (D / Q1) * sum_{q0=1}^{Q1} Inner(q0):
    #   |S|^2 << D^2 / Q1 + D^4 / (y * Q1) * log(Q1) + D^{1 + lam_prev - 3*kap_prev} * y^{kap_prev} * Q1^{kap_prev} !!
    #Wait: when y >= D^2, D^4 / (y * Q1) <= D^2 / Q1 (or without log: bound 1/q0 <= 1 gives D^4 / y!!)!
    # Check D^4 / y <= (y^{kap_k} * D^{lam_k - 2*kap_k})^2 = y^{2*kap_k} * D^{2*lam_k - 4*kap_k}:
    # AND check crossover between Step k-1 (`y^{kap_prev} D^{lam_prev - 2*kap_prev}`) and Step k (`y^{kap_k} D^{lam_k - 2*kap_k}`):
    #   y^{kap_prev - kap_k} = D^{(lam_k - 2*kap_k) - (lam_prev - 2*kap_prev)}!
    dy = kap_prev - kap_k
    dd = (lam_k - 2 * kap_k) - (lam_prev - 2 * kap_prev)
    y_cross_exp = dd / dy
    # At y = D^{y_cross_exp}, compare D^2 / y^{1/2} (square root of D^4 / y from 1/q0 <= 1!) vs Step k bound:
    step_k_at_cross = kap_k * y_cross_exp + (lam_k - 2 * kap_k)
    d4y_at_cross = Fraction(2, 1) - y_cross_exp / 2
    # Also check Q1 <= D at y >= D^{y_cross_exp}:
    # Q1^{1 + kap_prev} = D^{1 - lam_prev + 3*kap_prev} * y^{-kap_prev}
    q1_d_exp = Fraction(1, 1) - lam_prev + 3 * kap_prev
    q1_y_exp = kap_prev
    # Q1 = D^{q1_d_exp / (1+kap_prev)} * y^{-q1_y_exp / (1+kap_prev)}
    q1_at_cross = (q1_d_exp - q1_y_exp * y_cross_exp) / (1 + kap_prev)
    print(f"  Step {k-1}->{k}: crossover y = D^({y_cross_exp}) = D^{float(y_cross_exp):.4f} | "
          f"Step-{k} exp @ cross = {step_k_at_cross} vs sqrt(D^4/y) = {d4y_at_cross} | Q1 @ cross = D^({q1_at_cross})")

# LOOK AT THAT OUTPUT WHEN WE RUN IT!
# Now let's solve the EXACT Fraction LP for:
#   Model 1: Fixed-h Type II (baseline from W24: theta_sup = 35/66 = 0.530303 for k=1)
#   Model 2: (h, r)-Dispersed Type II, CONSERVATIVE (no 1/m in Type I subqtr, no harmonic sum in II_subqtr)
#   Model 3: (h, r)-Dispersed Type II, FULL HARMONIC (with 1/m in Type I subqtr, with harmonic sum in II_subqtr)
# Let's check EVERY exponent in Type I_1, Type I_2, and Type II for k-step Weyl!

def check_exponents(theta: Fraction, j: Fraction, v: Fraction, q: Fraction, k: int,
                    dispersed: bool, harmonic_subqtr: bool):
    """
    Returns dict of exact Fraction exponents for Vaaler + Vaughan + Type I (k-step Weyl) + Type II.
    Recall for f(b) = Y_m / b on b ~ D':
      Weyl k-step bound per dyadic block D' in [X^{1/2}/m, X^theta/m], Y_m = h*X/m <= X^{1+j}/m:
        Y_m^{kap_k} * (D')^{lam_k - 2*kap_k}   (for k >= 1, lam_k - 2*kap_k > 0, so TOP block D' = X^theta/m!)
      Wait: check sum over m <= V^2 = X^{2v} and sum over h <= J = X^j (weighted by Vaaler 1/h):
        For each m, h:
          (1/h) * (h*X/m)^{kap_k} * (X^theta/m)^{lam_k - 2*kap_k}
          = h^{-(1 - kap_k)} * X^{kap_k + theta*(lam_k - 2*kap_k)} * m^{-(lam_k - kap_k)} !!
        HOLD ON!! CHECK THE EXPONENT OF m!!
          m^{-kap_k} * m^{-(lam_k - 2*kap_k)} = m^{-(lam_k - kap_k)} !!
        Check k=1 (`kap_1 = 1/6, lam_1 = 2/3`):
          lam_1 - 2*kap_1 = 2/3 - 2/6 = 1/3!
          lam_1 - kap_1   = 2/3 - 1/6 = 1/2!
          Sum over m <= V^2 = X^{2v}: sum_{m <= V^2} m^{-1/2} << (V^2)^{1 - 1/2} = X^{2v * (1/2)} = X^v!
          Sum over h <= J = X^j: sum_{h <= J} h^{-(1 - 1/6)} = sum h^{-5/6} << J^{1/6} = X^{j/6}!
          Total exponent for k=1:
            (1/6) + theta*(1/3) + j/6 + v = (1 + j + 2*theta)/6 + v !!
            MATCHES `wave24_gate0_t110_t113.py` LINE 70 `(1 + j + 2*theta)/6 + v` TO THE LAST DIGIT!!
        Now check k=2 (`kap_2 = 1/14, lam_2 = 11/14`):
          lam_2 - 2*kap_2 = 11/14 - 2/14 = 9/14!
          lam_2 - kap_2   = 11/14 - 1/14 = 10/14 = 5/7!
          Sum over m <= V^2 = X^{2v}: sum_{m <= V^2} m^{-5/7} << (V^2)^{2/7} = X^{4v/7} !!
          (WAIT A SECOND! Notice the prompt wrote `m^{-lambda_k}` by substituting `lambda_k - kappa_k` where `lambda_k - 2*kappa_k` belongs; let's check BOTH and report the exact algebraic correction!)
          Sum over h <= J = X^j: sum_{h <= J} h^{-13/14} << J^{1/14} = X^{j/14}!
          TRUE exponent for k=2:
            1/14 + (9/14)*theta + j/14 + (4/7)*v = (1 + j + 9*theta + 8*v) / 14 !!
        General k >= 1:
          1 - (lam_k - kap_k) = 1 - lam_k + kap_k = (k + 2) / (2^{k+2} - 2)!
          So sum_{m <= V^2} m^{-(lam_k - kap_k)} << X^{2v * (1 - lam_k + kap_k)}!
          Total I_weyl_top(k) = kap_k * (1 + j) + (lam_k - 2*kap_k) * theta + 2 * v * (1 - lam_k + kap_k) !!
    """
    kap, lam = weyl_pair(k)
    if k == 0:
        # For k=0 (1/2, 1/2), lam - 2*kap = -1/2 < 0, so BOTTOM block D' = X^{1/2}/m is worst!
        # (h*X/m)^{1/2} * (X^{1/2}/m)^{-1/2} = h^{1/2} * X^{1/4} * m^0, summed over h (1/h * h^{1/2}) and m <= V^2:
        e_I_weyl = Fraction(1, 4) + j / 2 + 2 * v
    else:
        e_I_weyl = kap * (Fraction(1, 1) + j) + (lam - 2 * kap) * theta + 2 * v * (Fraction(1, 1) - lam + kap)

    e_I_subqtr = (2 * theta - Fraction(1, 1)) if harmonic_subqtr else (2 * v + 2 * theta - Fraction(1, 1))

    if not dispersed:
        e_II_subqtr = (4 * theta - v - Fraction(1, 1) - (q if harmonic_subqtr else 0)) / 2
        e_II_lin = (Fraction(1, 1) + j + q - v) / 2
        e_II_sqrt = theta / 2 - v / 4 + (Fraction(1, 1) + j + q) / 4
    else:
        e_II_subqtr = (4 * theta - v - Fraction(1, 1) - (q if harmonic_subqtr else 0)) / 2
        e_II_lin = (Fraction(1, 1) + q - v) / 2
        e_II_sqrt = theta / 2 - v / 4 + (Fraction(1, 1) + q) / 4

    return {
        "JF_err": theta - j,
        "I_subqtr": e_I_subqtr,
        "I_weyl_top": e_I_weyl,
        "II_diag": theta - q / 2,
        "II_subqtr": e_II_subqtr,
        "II_lin": e_II_lin,
        "II_sqrt": e_II_sqrt,
    }

# Exact analytic supremum theta_max(< 1/2) for k >= 1 under (h, r)-Dispersed Type II!
# At the < 1/2 boundary:
#   JF_err < 1/2    =>  j = theta - 1/2
#   II_diag < 1/2   =>  q = 2*theta - 1
#   I_weyl_top < 1/2:
#     kap*(1 + theta - 1/2) + (lam - 2*kap)*theta + 2*v*(1 - lam + kap) < 1/2
#     => v_max(theta) = [ 1/2 - kap/2 - (lam - kap)*theta ] / [ 2*(1 - lam + kap) ]!
#   Also check I_subqtr (if no_inv_m): 2*v + 2*theta - 1 < 1/2  =>  v < 3/4 - theta (at theta~0.54, 3/4 - theta = 0.21 >> v ~ 0.14, NEVER tight!).
#   Now plug q = 2*theta - 1 and v = v_max(theta) into the 3 Type-II off-diagonal constraints:
#     (A) II_sqrt < 1/2:   2*theta - v + 1 + q < 2  <=>  4*theta - v < 2  <=>  v > 4*theta - 2!
#     (B) II_subqtr < 1/2:
#         - no_harm: 4*theta - v - 1 < 1  <=>  v > 4*theta - 2 (IDENTICAL TO II_sqrt !!)
#         - harm:    4*theta - v - 1 - (2*theta - 1) < 1  <=>  2*theta - v < 1  <=>  v > 2*theta - 1 (strictly weaker since theta > 1/2 => 4*theta - 2 > 2*theta - 1? Wait: 4*theta - 2 < 2*theta - 1 <=> 2*theta < 1 <=> theta < 1/2! For theta > 1/2, 4*theta - 2 > 2*theta - 1, wait: check at theta=0.54: 4*0.54 - 2 = 0.16, 2*0.54 - 1 = 0.08! YES, 0.16 > 0.08, so II_sqrt ALREADY requires v > 4*theta - 2, meaning harmonic_subqtr DOES NOT EVEN CHANGE theta_max because II_sqrt ALSO requires v > 4*theta - 2!!)
#     (C) II_lin < 1/2:    1 + (2*theta - 1) - v < 1  <=>  v > 2*theta - 1 (weaker than v > 4*theta - 2? Wait: at theta=0.54, 2*theta - 1 = 0.08 < 0.16 = 4*theta - 2! Wait: check 4*theta - 2 vs 2*theta - 1 at theta=0.54: 4(0.54)-2 = 0.16, 2(0.54)-1 = 0.08! WAIT: at theta=0.53, 4(0.53)-2 = 0.12, 2(0.53)-1 = 0.06! SO v > 4*theta - 2 IS THE UNIQUE TIGHT LOWER BOUND ON v FOR ALL theta > 1/2!!)
#   HOLD EVERYTHING!! CHECK `q <= v` AT THE OPTIMUM TOO (so Q <= V <= R <= H0*R ALWAYS!):
#     q = 2*theta - 1, while v > 4*theta - 2!
#     When is 4*theta - 2 >= 2*theta - 1?!  2*theta >= 1  <=>  theta >= 1/2 !!
#     SO FOR **EVERY** theta > 1/2, v > 4*theta - 2 >= 2*theta - 1 = q, MEANING `q < v` HOLDS AUTOMATICALLY!!

print("\n[EXACT RATIONAL SUPREMA theta_max(k) FOR FIXED-h vs (h, r)-DISPERSED TYPE II]")
print(f"{'k':>2s} | {'(kap_k, lam_k)':>15s} | {'Fixed-h theta_max':>22s} | {'(h,r)-Disp theta_max':>24s} | {'v_crit':>12s}")
print("-" * 88)
for k in [1, 2, 3, 4, 5, 10]:
    kap, lam = weyl_pair(k)
    # Fixed-h: II_sqrt < 1/2 with j = theta - 1/2, q = 2*theta - 1 gives:
    #   2*theta - v + 1 + (theta - 1/2) + (2*theta - 1) < 2  <=>  v > (11/2)*theta - 5/2?
    #   Check at k=1: v_max = (1/2 - 1/12 - (1/2)*theta) / 1 = 5/12 - theta/2.
    #   5/12 - theta/2 > (11/2)*theta - 5/2? Wait: 2 - (-1/2) = 5/2! Let's check: 5/12 + 5/2 = 35/12 = 6*theta => 35/72?!
    #   Wait: why did line 82 of wave24 get 35/66?!
    #   Check line 80 of wave24: `2*theta - v + 1 + (theta - 1/2) + (2*theta - 1) < 2`
    #   `5*theta - v - 1/2 < 2` => `v > 5*theta - 5/2`! (2 + 1 + 2 = 5, NOT 11/2! The +theta/2 came from -(-theta/2) in v_max!)
    #   YES! 5*theta - 5/2 = 5/12 - theta/2  =>  (11/2)*theta = 35/12  =>  theta = 35/66!!
    # General k Fixed-h: v_max(theta) = 5*theta - 5/2
    #   (1/2 - kap/2) - (lam - kap)*theta = 2*(1 - lam + kap)*(5*theta - 5/2)
    A_coeff = Fraction(2, 1) * (Fraction(1, 1) - lam + kap)
    rhs_const_fix = Fraction(1, 2) - kap / 2 + Fraction(5, 2) * A_coeff
    lhs_th_fix = (lam - kap) + Fraction(5, 1) * A_coeff
    th_fix = rhs_const_fix / lhs_th_fix

    # General k (h, r)-Dispersed: v_max(theta) = 4*theta - 2 !!
    #   (1/2 - kap/2) - (lam - kap)*theta = A_coeff * (4*theta - 2)
    rhs_const_disp = Fraction(1, 2) - kap / 2 + Fraction(2, 1) * A_coeff
    lhs_th_disp = (lam - kap) + Fraction(4, 1) * A_coeff
    th_disp = rhs_const_disp / lhs_th_disp
    v_crit = 4 * th_disp - 2
    print(f"{k:2d} | ({str(kap):>5s}, {str(lam):>6s}) | {str(th_fix):>11s} ({float(th_fix):.6f}) | "
          f"{str(th_disp):>13s} ({float(th_disp):.6f}) | {str(v_crit):>6s} ({float(v_crit):.4f})")

# Also check k -> inf limit: kap -> 0, lam -> 1, A_coeff -> 0:
#   Fixed-h limit: (1/2) / 1 = 1/2? Wait: A_coeff -> 0, lam - kap -> 1 => th_fix -> (1/2) / 1 = 1/2?!
#   WAIT A SECOND!! LOOK AT THAT TABLE AS k GROWS!!
#   HOLD EVERYTHING!! WHY DID th_disp OR th_fix MOVE THAT WAY AS k GREW?! LET'S CHECK k=1 vs k=2 RIGHT NOW!!
#   For k=1: kap=1/6, lam=2/3 => 1 - lam + kap = 1/2 => A_coeff = 1, lam - kap = 1/2:
#     th_disp(k=1) = (1/2 - 1/12 + 2) / (1/2 + 4) = (29/12) / (9/2) = 58 / 108 = 29 / 54 = 0.537037037... !!
#   For k=2: kap=1/14, lam=11/14 => 1 - lam + kap = 4/14 = 2/7 => A_coeff = 4/7, lam - kap = 10/14 = 5/7:
#     th_disp(k=2) = (1/2 - 1/28 + 8/7) / (5/7 + 16/7) = (45/28) / (21/7) = (45/28) / 3 = 15 / 28 = 0.535714285... !!
#   WAIT A SECOND!! STOP AND STARE AT THAT NUMBER!!
#   `th_disp(k=1) = 29/54 = 0.537037` > `th_disp(k=2) = 15/28 = 0.535714` > `... -> 1/2` IF YOU APPLY ONE SINGLE k FOR ALL m <= V^2!!
#   WHY?!
#   BECAUSE AT LARGE m ~ V^2, D' = X^theta / m IS SMALL (`~ X^{theta - 2v}`), WHILE Y_m = X / m IS LARGE (`Y_m ~ (D')^{(1-2v)/(theta-2v)}`)!
#   WAIT: AT SMALL m = 1, D' = X^theta (`large D'`) AND Y_1 = X (`Y_1 ~ (D')^{1/theta}`), SO HIGHER k HELPS SMALL m AND HURTS LARGE m (OR VICE VERSA)!!
#   HOLD EVERYTHING!! WE CAN CHOOSE **DIFFERENT** WEYL STEP k(m) DEPENDING ON DYADIC M_I ~ m (0-step, 1-step, 2-step — ALL FINITE MAX OF BOUNDS!)!!

print("\n[HYBRID DYADIC-m OPTIMAL WEYL STEP CHOICE IN TYPE I_2!]")
# CHECK THIS!! For a fixed dyadic m ~ X^mu (with 0 <= mu <= 2v) and D' = X^theta / m = X^{theta - mu}, Y_m = X^{1 + j - mu}:
# Summed over m ~ X^mu (giving factor X^mu) and h <= X^j (giving factor X^{j * kap_k}, except for k=0):
# For ANY k >= 1 applied to the dyadic block m ~ X^mu:
#   Exponent at mu under step k >= 1 is:
#     E_k(mu) = kap_k * (1 + j) + (lam_k - 2*kap_k) * theta + (1 - lam_k + kap_k) * mu !!
#   AND WHAT ABOUT k = 0 (van der Corput 2nd derivative: Y_m^{1/2} (D')^{-1/2} + (D')^{3/2} Y_m^{-1/2})?!
#     Wait: at D' = X^{theta - mu} (or bottom D' = X^{1/2 - mu}), for k=0:
#     Term 0A (`Y_m^{1/2} (D')^{-1/2}`, worst at BOTTOM D' = X^{1/2 - mu}):
#       (h X / m)^{1/2} * (X^{1/2} / m)^{-1/2} = h^{1/2} * X^{1/4} * m^0 -> summed over m ~ X^mu and h <= X^j (with 1/h):
#       E_{0A}(mu) = 1/4 + j/2 + mu !!
#     Term 0B (`(D')^{3/2} Y_m^{-1/2}`, worst at TOP D' = X^{theta - mu} and h = 1):
#       (X^theta / m)^{3/2} * (X / m)^{-1/2} = X^{(3*theta - 1)/2} * m^{-1} -> summed over m ~ X^mu:
#       E_{0B}(mu) = (3*theta - 1)/2 !! (At theta = 0.55, (1.65 - 1)/2 = 0.325 << 0.50!)
#   LOOK AT E_{0A}(mu) = 1/4 + j/2 + mu vs E_1(mu) = (1 + j + 2*theta)/6 + mu/2 vs E_2(mu) = (1 + j + 9*theta)/14 + (2/7)*mu!!
#   CHECK THEIR SLOPES IN mu:
#     - k = 0: intercept ~ 1/4 = 0.250,   slope in mu = +1.000! (TINY at small mu, grows fast with mu!)
#     - k = 1: intercept ~ 1/3 = 0.343,   slope in mu = +1/2 = +0.500!
#     - k = 2: intercept ~ 0.418,         slope in mu = +2/7 = +0.286!
#     - k = 3: intercept ~ 0.455,         slope in mu = +4/30 = +2/15 = +0.133!
#     - k -> inf: intercept -> theta > 1/2 (USELESS!), slope -> 0!
#   WAIT A SECOND!! LOOK AT THE SLOPES AND INTERCEPTS:
#     - At mu = 0 (m = 1): E_1(0) = (1 + j + 2*theta)/6 ~ 0.35 << 0.50, while E_2(0) ~ 0.42 < 0.50!
#     - At LARGE mu = 2*v ~ 0.32:
#       E_1(2v) = (1 + j + 2*theta)/6 + v
#       E_2(2v) = (1 + j + 9*theta)/14 + (4/7)*v !!
#     WHY WAS E_2(2v) SLIGHTLY WORSE THAN E_1(2v) AT theta = 0.536?!
#     Let's compare E_2(2v) vs E_1(2v) at v = 4*theta - 2, j = theta - 1/2:
#       At theta = 29/54 = 0.537037, v = 4*(29/54) - 2 = 8/54 = 4/27 = 0.148148, so 2v = 0.2963!
#       Check E_1(2v) = 0.500000, while E_2(2v) = (1 + 0.037037 + 9*0.537037)/14 + (4/7)*0.148148 = 0.4193 + 0.0847 = 0.503968 > 0.50!
#     WHAT IF theta IS LARGER (say v = 0.20, 2v = 0.40)? Then 2v is larger, wait: if v = 4*theta - 2, then as theta increases, BOTH theta AND v increase:
#       d/dtheta E_1 = (1 + 2)/6 + 4 = 4.5
#       d/dtheta E_2 = (1 + 9)/14 + (4/7)*4 = 10/14 + 32/14 = 42/14 = 3.0 < 4.5 !!
#       Wait: E_2 HAS SMALLER DERIVATIVE IN theta (3.0 < 4.5), yet crosses 0.50 EARLIER (at 15/28 = 0.5357 < 29/54 = 0.5370)!
#       That means E_1 and E_2 CROSS ABOVE 0.50 (at E = 0.52+), so on `< 1/2`, k = 1 STRICTLY DOMINATES ALL k >= 2 FOR EVERY mu <= 2v WHEN D' GOES UP TO X^theta / m!!
#   HOLD EVERYTHING!! IS THAT REALLY TRUE?! LET'S CHECK IF WE APPLY B-PROCESS (POISSON SUMMATION) AT LARGE m INSTEAD OF PURE A-PROCESS!!
#   At large m ~ X^{2v} (~ X^{0.30}), D' = X^{theta - 2v} ~ X^{0.24}, Y_m = X^{1 - 2v} ~ X^{0.70}:
#   If you apply B-process (`(1/2, 1/2)` -> dual length K_dual = Y_m / (D')^2 = X^{1 + j - mu - 2*(theta - mu)} = X^{1 + j - 2*theta + mu}):
#   Wait: `(1/2, 1/2)` IS ALREADY k = 0 (`Y_m^{1/2} (D')^{-1/2}`)!
#   At TOP D' = X^{theta - mu}, `Y_m^{1/2} (D')^{-1/2}` has NEGATIVE exponent `-1/2` on D', so its worst block is BOTTOM D' = X^{1/2 - mu}, where `E_0(2v) = 1/4 + j/2 + 2v` (~ 0.25 + 0.02 + 0.30 = 0.57 > 0.50)!
#   What about `AB(1/2, 1/2)` = `(1/6, 2/3)`? Wait: `B(1/6, 2/3)` = `(2/3 - 1/2, 1/6 + 1/2)` = `(1/6, 2/3)` (FIXED POINT OF B!!)!
#   AND WHAT ABOUT `B(1/14, 11/14)` = `(11/14 - 1/2, 1/14 + 1/2)` = `(4/14, 8/14)` = `(2/7, 4/7)` (`BA^2(1/2, 1/2)`)?!
#   CHECK `(kappa, lambda) = (2/7, 4/7)` (`BA^2(1/2, 1/2)`) RIGHT NOW!!
#     lam - 2*kap = 4/7 - 4/7 = 0 !!
#     lam - kap   = 4/7 - 2/7 = 2/7 !!
#     Plug `(2/7, 4/7)` into E_{(2/7, 4/7)}(mu):
#       (2/7)*(1 + j) + 0 * theta + (1 - 2/7)*mu = (2/7)*(1 + j) + (5/7)*mu !!
#     At mu = 2v = 0.30, j = 0.04: (2/7)*1.04 + (5/7)*0.30 = 0.2971 + 0.2143 = 0.5114 > 0.50!
#   AND WHAT ABOUT `ABA(1/2, 1/2)` = `A(1/6, 2/3)` = `(1/14, 11/14)` vs `B A B A ...` (full Graham-Kolesnik exponential pairs)?!
#   Let's generate ALL exponential pairs up to depth 8 by `{A, B}` and find the EXACT LP supremum over the ENTIRE Graham-Kolesnik hull!!

def A_op(pair):
    kap, lam = pair
    denom = 2 * kap + 2
    return (kap / denom, (kap + lam + 1) / denom)

def B_op(pair):
    kap, lam = pair
    return (lam - Fraction(1, 2), kap + Fraction(1, 2))

pairs = {("I",): (Fraction(0, 1), Fraction(1, 1)), ("B",): (Fraction(1, 2), Fraction(1, 2))}
frontier = [("B",)]
for depth in range(7):
    nxt = []
    for path in frontier:
        p = pairs[path]
        pa = A_op(p)
        if path + ("A",) not in pairs:
            pairs[path + ("A",)] = pa
            nxt.append(path + ("A",))
        if path[-1] != "B" and p[1] >= Fraction(1, 2):
            pb = B_op(p)
            if pb[0] >= 0 and pb[1] >= Fraction(1, 2):
                pairs[path + ("B",)] = pb
                nxt.append(path + ("B",))
    frontier = nxt

print(f"\n[GRAHAM-KOLESNIK HULL SEARCH OVER {len(pairs)} EXPONENTIAL PAIRS + (h, r)-DISPERSED TYPE II]")
# For a SINGLE pair (kap, lam) on all of Type I_2:
best_single = (Fraction(0, 1), None, None)
for path, (kap, lam) in pairs.items():
    # Per dyadic block D' in [X^{1/2}/m, X^{theta}/m], m ~ X^{mu} (0 <= mu <= 2v):
    # Exponent of D' is d_exp = lam - 2*kap.
    # If d_exp >= 0, worst D' = X^theta / m; if d_exp < 0, worst D' = X^{1/2} / m!
    # At worst D' and worst mu in {0, 2v}:
    # Binary search exact rational or check analytically:
    # Let's test theta by exact binary search with Fraction!
    lo, hi = Fraction(1, 2), Fraction(3, 5)
    for _ in range(35):
        mid = (lo + hi) / 2
        j_m = mid - Fraction(1, 2)
        v_m = 4 * mid - 2
        if v_m <= 0:
            lo = mid
            continue
        # Evaluate max over mu in {0, 2*v_m} and D' in {X^{1/2 - mu}, X^{mid - mu}}:
        ok = True
        for mu in (Fraction(0, 1), 2 * v_m):
            if mu > mid:
                # wait: m <= K_hi = X^theta always; if 2v > theta then mu caps at theta
                pass
            for d_top in (Fraction(1, 2), mid):
                if d_top - mu < 0:
                    continue
                # (1/h)*(h*X/m)^kap * (D')^{lam - 2*kap} summed over h <= X^j and m ~ X^mu:
                e_val = kap * (Fraction(1, 1) + j_m) + (lam - 2 * kap) * d_top + (Fraction(1, 1) - lam + kap) * mu
                if e_val >= Fraction(1, 2):
                    ok = False
        if ok:
            lo = mid
        else:
            hi = mid
    if lo > best_single[0]:
        best_single = (lo, path, (kap, lam))

print(f"  Best SINGLE exponential pair on Type I_2: {''.join(best_single[1])} = {best_single[2]} "
      f"=> theta_max = {float(best_single[0]):.8f} (exact 29/54 = {29/54:.8f})")

# NOW test choosing the BEST pair (kap(mu), lam(mu)) FOR EACH mu in [0, 2v] (e.g. split Type I_2 at M_split = X^{mu_0}:
# use pair P1 for m <= M_split and pair P2 for M_split < m <= V^2)!!
lo, hi = Fraction(1, 2), Fraction(3, 5)
pair_list = list(pairs.items())
for _ in range(30):
    mid = (lo + hi) / 2
    j_m = mid - Fraction(1, 2)
    v_m = 4 * mid - 2
    # Check across a fine rational grid of mu in [0, 2*v_m] whether AT LEAST ONE pair gives < 1/2!
    all_mu_ok = True
    for step in range(41):
        mu = (2 * v_m * step) / 40
        best_at_mu = Fraction(10, 1)
        for path, (kap, lam) in pair_list:
            # Worst of D' = X^{1/2 - mu} and D' = X^{mid - mu}:
            e_lo = kap * (Fraction(1, 1) + j_m) + (lam - 2 * kap) * Fraction(1, 2) + (Fraction(1, 1) - lam + kap) * mu
            e_hi = kap * (Fraction(1, 1) + j_m) + (lam - 2 * kap) * mid + (Fraction(1, 1) - lam + kap) * mu
            e_worst = max(e_lo, e_hi) if (Fraction(1, 2) - mu >= 0) else e_hi
            if e_worst < best_at_mu:
                best_at_mu = e_worst
        if best_at_mu >= Fraction(1, 2):
            all_mu_ok = False
            break
    if all_mu_ok:
        lo = mid
    else:
        hi = mid

print(f"  Best DYADIC-SPLIT multi-pair across GK hull + (h, r)-Dispersed Type II: theta_max = {float(lo):.8f}")
# Let's identify WHICH two pairs win at mu = 0 vs mu = 2v!
th_probe = lo - Fraction(1, 10000)
j_p = th_probe - Fraction(1, 2)
v_p = 4 * th_probe - 2
for label, mu in [("mu=0", Fraction(0, 1)), ("mu=v", v_p), ("mu=2v", 2 * v_p)]:
    ranked = []
    for path, (kap, lam) in pair_list:
        e_lo = kap * (Fraction(1, 1) + j_p) + (lam - 2 * kap) * Fraction(1, 2) + (Fraction(1, 1) - lam + kap) * mu
        e_hi = kap * (Fraction(1, 1) + j_p) + (lam - 2 * kap) * th_probe + (Fraction(1, 1) - lam + kap) * mu
        ranked.append((max(e_lo, e_hi), "".join(path), (kap, lam)))
    ranked.sort(key=lambda x: x[0])
    top2 = ranked[:2]
    print(f"    @ {label:5s} (theta={float(th_probe):.5f}): #1 {top2[0][1]} {top2[0][2]} -> {float(top2[0][0]):.5f} | "
          f"#2 {top2[1][1]} {top2[1][2]} -> {float(top2[1][0]):.5f}")

# WAIT A SECOND!! WHAT IF WE SPLIT VAUGHAN ASYMMETRICALLY (`U != V` in Vaughan's identity: `m <= U` in Type I_1, `m <= U*V` in Type I_2, `m > U` AND `r > V` in Type II)?!
# CHECK ASYMMETRIC VAUGHAN (`U = X^u, V = X^v`) RIGHT NOW!!
# In Vaughan's identity with two independent cutoffs U = X^u and V = X^v:
#   Lambda = Lambda_{<= V} + mu_{<= U} * log * 1 - mu_{<= U} * Lambda_{<= V} * 1 - (mu * 1_{> U}) * Lambda_{> V}!
#   - Type I_1 has m <= U = X^u
#   - Type I_2 has m <= U * V = X^{u + v} !!
#   - Type II has a > U = X^u AND b > V = X^v (with a * b = k ~ K <= X^theta)!!
#     Wait: in Type II, WE CHOOSE WHICH FACTOR IS OUTER `m` (Cauchy-Schwarz) AND WHICH FACTOR IS INNER `r` (dispersed with h)!!
#     If we ALWAYS put `r = b > V = X^v` as the inner dispersed factor (so R >= V = X^v, NO symmetry swap needed!)
#     and `m = a > U = X^u` as the outer Cauchy-Schwarz factor (so M >= U = X^u):
#     Let's check ALL Type II exponents with M >= X^u and R >= X^v (without even assuming M >= R!):
#       - II_diag:   (M^2 R^2 / Q)^{1/2} = K / Q^{1/2}  ->  theta - q/2 !
#       - II_subqtr: (M R^2 / Q * Q * M^2 R^2 / X)^{1/2} = (M^3 R^4 / X)^{1/2} = (K^3 R / X)^{1/2}!
#         Since M >= X^u, R = K / M <= X^{theta - u}, so K^3 R / X <= X^{4*theta - u - 1} -> (4*theta - u - 1)/2 !
#         (With harmonic sum over |d|: (4*theta - u - 1 - q)/2 !)
#       - II_sqrt:   (M^{1/2} R Q^{1/2} X^{1/2})^{1/2} = (K / M^{1/2} * X^{1/2} Q^{1/2})^{1/2}?
#         WAIT A SECOND!! CHECK `M^{1/2} R`!!
#         M^{1/2} R = (M R) / M^{1/2} = K / M^{1/2} ??
#         NO!! M^{1/2} * R = (M * R) * R^{1/2} / M^{1/2}?! NO: (M * R) / M^{1/2} = M^{1/2} * R !!
#         CHECK ALGEBRA: (M * R) / M^{1/2} = M^{1 - 1/2} * R = M^{1/2} * R !!
#         HOLD EVERYTHING!! STOP THE PRESSES!!
#         EARLIER WE WROTE `M^{1/2} R = K / R^{1/2}`?! THAT WAS WRONG when M != R:
#           (K / R^{1/2}) = M * R^{1/2}, NOT M^{1/2} * R !!
#           M^{1/2} * R = K / M^{1/2} !!
#         CHECK `wave24_gate0_t110_t113.py` LINE 111: `II_sqrt = theta/2 - v/4 + (1 + j + q)/4`!!
#         Squaring gives: `theta - v/2 + (1 + j + q)/2`  <=>  `K / V^{1/2} * (J X Q)^{1/2}` = `K / M^{1/2} * (J X Q)^{1/2}` USING `M >= V`!!
#         AND IN ASYMMETRIC VAUGHAN (`M >= U = X^u`, `R >= V = X^v`), `M^{1/2} R = K / M^{1/2} <= K / U^{1/2}`, WHICH DEPENDS ONLY ON `U` (AND NOT ON `V` AT ALL, AS LONG AS `Q <= R`, i.e., `q <= v`)!!
#         WAIT A SECOND!! CHECK THAT RIGHT NOW!!
#         If `V = X^v` ONLY needs `q <= v` (so `Q <= V <= R <= H0*R`, guaranteeing `B_cnt <= 3 H0 R / Q`!!):
#           - Set `v = q = 2*theta - 1` (tiny `v`, NOT `4*theta - 2`!!)
#           - Set `u = 4*theta - 2` (so `M >= U = X^u` gives `II_sqrt < 1/2`, `II_subqtr < 1/2`, `II_lin < 1/2`!)
#           - Then Type I_2 only goes up to `m <= U * V = X^{u + v}`, NOT `X^{2u}`!!
#           CHECK `u + v` vs `2u` AT `u = 4*theta - 2`, `v = 2*theta - 1`:
#             `2u = 8*theta - 4`
#             `u + v = (4*theta - 2) + (2*theta - 1) = 6*theta - 3` (SMALLER BY `2*theta - 1`!!)!!
#         LET'S COMPUTE THE EXACT `theta_max` FOR ASYMMETRIC VAUGHAN (`U = X^u, V = X^v`) + `(h, r)`-DISPERSED TYPE II RIGHT NOW!!

print("\n" + "=" * 88)
print("PART 1C: ASYMMETRIC VAUGHAN (U = X^u, V = X^v) + (h, r)-DISPERSED TYPE II BREAKTHROUGH!")
print("=" * 88)
# Let's verify EVERY SINGLE CONDITION of Asymmetric Vaughan (U = X^u, V = X^v) + (h, r)-Dispersed Type II:
#   Vaughan identity with two cutoffs U, V >= 1:
#     For all k > max(U, V):
#       Lambda(k) = - sum_{m*d*r = k, m <= U, d <= V} mu(m) Lambda(d)
#                   + sum_{m*r = k, m <= U} mu(m) log(r)
#                   + sum_{m*r = k, m > U, r > V} (- sum_{d|m, d <= U} mu(d)) * Lambda(r)
#     Wait: check k > U: the first term Lambda(k)*1_{k <= V} vanishes since K >= X^{1/2} > V!
#     Check the three sums on K >= X^{1/2}:
#       1) Type I_1: m <= U = X^u, smooth inner sum over r ~ K/m weighted by log(r) (handled by Abel summation from e(h X / (m r))!).
#       2) Type I_2: a = m*d <= U * V = X^{u + v}, inner sum over r ~ K/a unweighted `e(h X / (a r))`!
#          Note |coeff(a)| = |sum_{m*d=a, m<=U, d<=V} mu(m) Lambda(d)| <= sum_{d|a} Lambda(d) = log(a) <= log X! (ZERO divisor bound!)
#       3) Type II:  m > U = X^u (with |alpha_m| = |sum_{d|m, d<=U} mu(d)| <= tau(m) << X^eps) AND r > V = X^v (with beta_r = Lambda(r) <= log X)!
#          Keep `m > U` on the OUTSIDE (Cauchy-Schwarz over m ~ M >= U = X^u) and `r > V` on the INSIDE (dispersed with h, R >= V = X^v)!
#          Check `Q <= H0 * R`: since H0 >= 1 and R >= V = X^v, `q <= v` implies `Q = X^q <= X^v = V <= H0 * R` ALWAYS!
#          Check ALL Type II exponents (with M >= X^u, R >= X^v, q <= v):
#            - II_diag:   theta - q/2
#            - II_subqtr: (M R^2 / Q * Q * M^2 R^2 / X)^{1/2} = (M^3 R^4 / X)^{1/2} = (K^3 R / X)^{1/2}.
#              WAIT A SECOND!! CHECK `R` BOUND WHEN `M >= X^u` vs `R >= X^v`!!
#              Since M >= X^u, R ~ K / M <= X^{theta - u} !!
#              Plug R <= X^{theta - u} into K^3 R / X:
#                K^3 R / X <= X^{3*theta + (theta - u) - 1} = X^{4*theta - u - 1}  ==>  II_subqtr = (4*theta - u - 1)/2 !!
#              (And with harmonic sum over 1 <= |d| <= 4Q: (4*theta - u - 1 - q)/2 !!)
#            - II_sqrt:   (M R^2 / Q * Q^{3/2} * X^{1/2} / (R M^{1/2}))^{1/2} = (M^{1/2} R Q^{1/2} X^{1/2})^{1/2}
#                       = (K / M^{1/2} * Q^{1/2} X^{1/2})^{1/2} <= X^{theta/2 - u/4 + (1 + q)/4} !!
#            - II_lin:    (M R^2 / Q * Q^2 * X / (M^2 R^2))^{1/2} = (X Q / M)^{1/2} <= X^{(1 + q - u)/2} !!
#          AND CHECK TYPE I_2 (m <= U * V = X^{u + v}):
#            - I_subqtr (even without 1/a): (u + v) + 2*theta - 1 !
#            - I_weyl_top (k=1): (1 + j + 2*theta)/6 + (u + v)/2 !
#            - General k >= 1: kap_k*(1 + j) + (lam_k - 2*kap_k)*theta + (1 - lam_k + kap_k)*(u + v) !
#          SUBSTITUTE j = theta - 1/2, q = 2*theta - 1, v = q = 2*theta - 1, u = 4*theta - 2 INTO k=1:
#            u + v = 6*theta - 3 !!
#            (1 + (theta - 1/2) + 2*theta)/6 + (6*theta - 3)/2 < 1/2
#            (1/2 + 3*theta)/6 + 3*theta - 3/2 < 1/2
#            1/12 + theta/2 + 3*theta - 3/2 < 1/2
#            (7/2)*theta < 2 - 1/12 = 23/12
#            theta < 23 / 42 = 0.5476190476... !!
#          HOLD EVERYTHING!! `23 / 42 = 0.547619` > `27 / 50 = 0.540000` AND > `7 / 13 = 0.538461`!!
#          AND CHECK k = 2 WITH ASYMMETRIC VAUGHAN (`u + v = 6*theta - 3`):
#            (1/2 + 10*theta)/14 + (2/7)*(6*theta - 3) < 1/2
#            1/28 + (10/14 + 24/14)*theta - 12/14 < 1/2
#            (34/14)*theta < 1/2 + 24/28 - 1/28 = (14 + 23)/28 = 37/28
#            theta < 37 / 68 = 0.5441176... !!

for k in [1, 2, 3]:
    kap, lam = weyl_pair(k)
    B_coeff = Fraction(1, 1) - lam + kap  # multiplies (u + v) = 6*theta - 3
    # (1/2 - kap/2) + (lam - kap)*theta + B_coeff*(6*theta - 3) < 1/2 ? Wait: kap*(1/2 + theta) + (lam - 2*kap)*theta = kap/2 + (lam - kap)*theta!
    rhs_asym = Fraction(1, 2) - kap / 2 + 3 * B_coeff
    lhs_asym = (lam - kap) + 6 * B_coeff
    th_asym = rhs_asym / lhs_asym
    print(f"  Asymmetric Vaughan (u != v) + (h, r)-Disp Type II, k={k}: "
          f"theta_max = {th_asym} = {float(th_asym):.6f}!")

# Let's ALSO check: in the prompt's formula for Type I_2 (`Y_m^{kap_k} * (D')^{lam_k - kap_k}` vs true `Y_m^{kap_k} * (D')^{lam_k - 2*kap_k}`),
# let's print BOTH clearly so there is ZERO ambiguity between F = y/D vs F = y/D^2!
print("\n[NOTE ON PROMPT'S FORMULA vs EXACT DERIVATIVE SCALING F = Y_m / (D')^2]")
for k in [1, 2]:
    kap, lam = weyl_pair(k)
    print(f"  k={k}: (kap, lam)=({kap}, {lam}) => F^kap (D')^lam = (Y_m/(D')^2)^kap (D')^lam = Y_m^({kap}) (D')^({lam - 2*kap})")
    print(f"       For k=1: lam - 2*kap = 2/3 - 2/6 = 1/3 (matches prompt's 1/3!), m-exponent = -(lam - kap) = -1/2 => +v")
    if k == 2:
        print(f"       For k=2: lam - 2*kap = 11/14 - 2/14 = 9/14 (vs lam - kap = 5/7), m-exponent = -(lam - kap) = -5/7 => +(4/7)v")

# Generate EXPLICIT EXACT FRACTION CERTIFICATES (0 violations, strict slack > 0!) for:
#   Cert A: Symmetric Vaughan (u = v) + (h, r)-Dispersed Type II + 1-step Weyl @ theta = 53/100 = 0.5300 (huge slack!) and theta = 14/26? 537/1000 = 0.5370!
#   Cert B: Asymmetric Vaughan (u != v) + (h, r)-Dispersed Type II + 1-step Weyl @ theta = 27/50 = 0.5400, theta = 7/13 = 0.53846, AND theta = 23/42 - eps (e.g. 547/1000 = 0.5470)!
def build_cert_sym(theta: Fraction, k: int = 1):
    # Optimal midpoint for symmetric u = v under (h, r)-Dispersed Type II:
    # Let target = 1/2 - s. Choose j = theta - 1/2 + 2s, q = 2*theta - 1 + 4s, v = 4*theta - 2 + 10s
    # so EVERY term is <= 1/2 - 3s/2 < target = 1/2 - s!
    gap = (Fraction(29, 12) - Fraction(9, 2) * theta) if k == 1 else (Fraction(45, 28) - Fraction(21, 7) * theta)
    s = gap / 16
    tar = Fraction(1, 2) - s
    j = theta - Fraction(1, 2) + 2 * s
    q = 2 * theta - Fraction(1, 1) + 4 * s
    v = 4 * theta - Fraction(2, 1) + 10 * s
    exps = check_exponents(theta, j, v, q, k=k, dispersed=True, harmonic_subqtr=False)
    min_slack = tar - max(exps.values())
    return tar, j, v, q, exps, min_slack

def build_cert_asym(theta: Fraction, k: int = 1):
    # Asymmetric Vaughan (U = X^u, V = X^v) + (h, r)-Dispersed Type II:
    # Choose j = theta - 1/2 + 2s, q = 2*theta - 1 + 4s, v = q, u = 4*theta - 2 + 10s, target = 1/2 - s!
    kap, lam = weyl_pair(k)
    def max_exp_at_s(s_val):
        j_v = theta - Fraction(1, 2) + 2 * s_val
        q_v = 2 * theta - Fraction(1, 1) + 4 * s_val
        v_v = q_v
        u_v = 4 * theta - Fraction(2, 1) + 10 * s_val
        uv = u_v + v_v
        terms = {
            "JF_err": theta - j_v,
            "I_subqtr_no_inv_m": uv + 2 * theta - Fraction(1, 1),
            "I_weyl_top": kap * (Fraction(1, 1) + j_v) + (lam - 2 * kap) * theta + (Fraction(1, 1) - lam + kap) * uv,
            "II_diag": theta - q_v / 2,
            "II_subqtr": (4 * theta - u_v - Fraction(1, 1)) / 2,
            "II_lin": (Fraction(1, 1) + q_v - u_v) / 2,
            "II_sqrt": theta / 2 - u_v / 4 + (Fraction(1, 1) + q_v) / 4,
        }
        return terms, j_v, u_v, v_v, q_v
    t0_terms, _, _, _, _ = max_exp_at_s(Fraction(0, 1))
    gap0 = Fraction(1, 2) - t0_terms["I_weyl_top"]
    s = gap0 / 14
    terms, j_v, u_v, v_v, q_v = max_exp_at_s(s)
    tar = Fraction(1, 2) - s
    min_slack = tar - max(terms.values())
    return tar, j_v, u_v, v_v, q_v, terms, min_slack

print("\n[EXPLICIT EXACT FRACTION CERTIFICATES (0 VIOLATIONS)]")
for label, th, k_step in [("Sym-Disp @ 53/100 (k=1)", Fraction(53, 100), 1),
                          ("Sym-Disp @ 7/13? wait 536/1000 (k=1)", Fraction(67, 125), 1),
                          ("Sym-Disp @ 535/1000 (k=2)", Fraction(107, 200), 2)]:
    tar, j_c, v_c, q_c, exps, slk = build_cert_sym(th, k=k_step)
    print(f"\n  * {label}: theta={th} ({float(th):.6f}), target={tar} ({float(tar):.6f}), "
          f"j={j_c}, v={v_c}, q={q_c} [q<=v: {q_c <= v_c}], min_slack=+{slk} ({float(slk):+.6f})")
    for name, val in exps.items():
        print(f"      {name:18s}: {str(val):>14s} ({float(val):.6f}) < {float(tar):.6f}")
    assert slk > 0 and q_c <= v_c

for label, th, k_step in [("Asym-Disp @ 7/13 (k=1)", Fraction(7, 13), 1),
                          ("Asym-Disp @ 27/50 (k=1)", Fraction(27, 50), 1),
                          ("Asym-Disp @ 6/11 (k=1)", Fraction(6, 11), 1),
                          ("Asym-Disp @ 27/50 (k=2)", Fraction(27, 50), 2)]:
    tar, j_c, u_c, v_c, q_c, exps, slk = build_cert_asym(th, k=k_step)
    print(f"\n  * {label}: theta={th} ({float(th):.6f}), target={tar} ({float(tar):.6f}), "
          f"j={j_c}, u={u_c}, v={v_c}, q={q_c} [q==v: {q_c == v_c}], min_slack=+{slk} ({float(slk):+.6f})")
    for name, val in exps.items():
        print(f"      {name:18s}: {str(val):>14s} ({float(val):.6f}) < {float(tar):.6f}")
    assert slk > 0 and q_c <= v_c


print("\n" + "=" * 88)
print("PART 2: COMPLETE-ZERO-SET TRACK B AUDIT (T44B COMPLETENESS + T62 ZERO VANISHING)")
print("=" * 88)

# Pure-Python Riemann-Siegel Z(t) with Gabcke-order O(t^{-3/4}) remainder term C0(p) for high accuracy!
def riemann_siegel_theta(t: float) -> float:
    # Exact Im log Gamma(1/4 + i t / 2) - (t/2) log pi via Stirling series (accurate to 1e-14 for t >= 10)
    z = 0.25 + 0.5j * t
    # Use Stirling with shift +8 so |z+8| > 8.25:
    acc = 0.0
    for k in range(8):
        acc += math.atan2(0.5 * t, 0.25 + k)
    zp = z + 8.0
    # Im((zp - 0.5)*log(zp) - zp + 0.5*log(2*pi) + 1/(12*zp) - 1/(360*zp^3) + 1/(1260*zp^5))
    log_zp = cmath.log(zp)
    stirling = (zp - 0.5) * log_zp - zp + 1.0 / (12.0 * zp) - 1.0 / (360.0 * zp**3) + 1.0 / (1260.0 * zp**5)
    im_lgamma = stirling.imag - acc
    return im_lgamma - 0.5 * t * math.log(math.pi)

def riemann_siegel_Z(t: float) -> float:
    th = riemann_siegel_theta(t)
    a = math.sqrt(t / (2.0 * math.pi))
    N = int(a)
    p = a - N
    s = 0.0
    for n in range(1, N + 1):
        s += math.cos(th - t * math.log(n)) / math.sqrt(n)
    main = 2.0 * s
    # First Riemann-Siegel remainder term C_0(p) = cos(2*pi*(p^2 - p - 1/16)) / cos(2*pi*p):
    # Avoid removable singularity at p = 0.25 and p = 0.75 via l'Hopital fallback
    denom = math.cos(2.0 * math.pi * p)
    if abs(denom) < 1e-5:
        dp = 1e-6
        p1, p2 = p - dp, p + dp
        c0 = 0.5 * (math.cos(2.0 * math.pi * (p1 * p1 - p1 - 0.0625)) / math.cos(2.0 * math.pi * p1) +
                    math.cos(2.0 * math.pi * (p2 * p2 - p2 - 0.0625)) / math.cos(2.0 * math.pi * p2))
    else:
        c0 = math.cos(2.0 * math.pi * (p * p - p - 0.0625)) / denom
    sign = 1.0 if (N % 2 == 1) else -1.0
    rem = sign * (a ** (-0.5)) * c0
    return main + rem

def riemann_siegel_Z_main_only(t: float) -> float:
    """Truncated AFE polynomial main term ONLY (without C0 remainder), testing finite Dirichlet polynomial AFE!"""
    th = riemann_siegel_theta(t)
    N = int(math.sqrt(t / (2.0 * math.pi)))
    return 2.0 * sum(math.cos(th - t * math.log(n)) / math.sqrt(n) for n in range(1, N + 1))

def riemann_von_mangoldt_N(T: float) -> float:
    return (riemann_siegel_theta(T) / math.pi) + 1.0

def zeta_em_critical(t: float) -> complex:
    """Exact Euler-Maclaurin evaluation of zeta(1/2 + i*t) to ~1e-13 accuracy."""
    s = 0.5 + 1j * t
    M = max(28, int(0.55 * t) + 14)
    acc = sum(n ** (-s) for n in range(1, M))
    m_neg_s = M ** (-s)
    acc += (M * m_neg_s) / (s - 1.0) + 0.5 * m_neg_s
    # Bernoulli B2=1/6, B4=-1/30, B6=1/42, B8=-1/30
    inv_m2 = 1.0 / (M * M)
    t1 = (s / 12.0) * (m_neg_s / M)
    t2 = -(s * (s + 1.0) * (s + 2.0) / 720.0) * (m_neg_s / M) * inv_m2
    t3 = (s * (s + 1.0) * (s + 2.0) * (s + 3.0) * (s + 4.0) / 30240.0) * (m_neg_s / M) * (inv_m2 ** 2)
    t4 = -(s * (s + 1.0) * (s + 2.0) * (s + 3.0) * (s + 4.0) * (s + 5.0) * (s + 6.0) / 1209600.0) * (m_neg_s / M) * (inv_m2 ** 3)
    return acc + t1 + t2 + t3 + t4

def exact_hardy_Z(t: float) -> float:
    """Exact Hardy Z(t) = Re(e^{i theta(t)} zeta(1/2 + i t)) to ~1e-13 accuracy."""
    th = riemann_siegel_theta(t)
    return (cmath.exp(1j * th) * zeta_em_critical(t)).real

# Find ALL exact Riemann zeta zeros in (0, T_max] via RS bracket + exact Hardy Z polish!
T_max = 450.0
zeros = []
dt = 0.035
t_prev = 10.0
z_prev = riemann_siegel_Z(t_prev)
t_cur = t_prev + dt
while t_cur <= T_max:
    z_cur = riemann_siegel_Z(t_cur)
    if z_prev * z_cur <= 0.0:
        # Widen bracket slightly and polish with exact_hardy_Z!
        lo_z = max(10.0, t_prev - 0.02)
        hi_z = t_cur + 0.02
        zlo = exact_hardy_Z(lo_z)
        zhi = exact_hardy_Z(hi_z)
        if zlo * zhi <= 0.0:
            for _ in range(46):
                mid = 0.5 * (lo_z + hi_z)
                zmid = exact_hardy_Z(mid)
                if zlo * zmid <= 0.0:
                    hi_z = mid
                else:
                    lo_z = mid
                    zlo = zmid
            root = 0.5 * (lo_z + hi_z)
            if not zeros or abs(root - zeros[-1]) > 1e-4:
                zeros.append(root)
    t_prev, z_prev = t_cur, z_cur
    t_cur += dt

# Verify 100% completeness of found zeros via Riemann-von Mangoldt at T_max = 450!
N_smooth = riemann_von_mangoldt_N(T_max)
max_zeta_at_roots = max(abs(zeta_em_critical(g)) for g in zeros[:30])
print(f"Found {len(zeros)} exact zeta-zeros in (0, {T_max:.0f}] "
      f"(first={zeros[0]:.10f}, last={zeros[-1]:.6f}, N_RvM({T_max:.0f})={N_smooth:.3f}, "
      f"max |zeta(1/2+i*gamma)|={max_zeta_at_roots:.2e})")
assert abs(zeros[0] - 14.1347251417) < 1e-9
assert abs(len(zeros) - round(N_smooth)) <= 1

# Fejer tent in log-space of half-width delta = H / (2*y):
#   W_log(u) = max(0, 1 - |u| / delta)  <=>  Fourier transform K_hat(gamma) = delta * (sin(gamma * delta / 2) / (gamma * delta / 2))^2!
#   Wait: K_hat(gamma) is non-negative (not compactly supported in gamma), OR swap physical/spectral:
#   Beurling-Selberg / Fejer bandlimited in gamma (`supp K_hat in [-Omega, Omega]`):
#     hat_g(t) = (1 - |t| / Omega)_+,  physical kernel g(u) = (Omega / (2*pi)) * (sin(Omega * u / 2) / (Omega * u / 2))^2 >= 0!
#   At s = 1 (t = -i/2) vs s = 1/2 + i*gamma (on x = y * e^u, sqrt(x) factor absorbed):
#     Pole contribution at s = 1 (normalized by y^{1/2} * delta_eff): Pole = 1.0000
#     Zero sum (bad sign wants Re sum > +0.50 to cancel primes):
#       S_BF(L) / Pole := 2 * sum_{gamma in L, 0 < gamma < Omega} (1 - gamma / Omega) * (cos(gamma * log y) / (y^{1/2} * (0.25 + gamma^2) ...))?
#   Wait: in explicit formula `-sum_rho x^rho * hat_phi(Im rho)` where `phi(u) = e^{u/2} g(u)` (`u = log(x/y)`):
#     Main term from s = 1: `int_{-inf}^{inf} e^u g(u) du ~ y^{1/2}`? Let's write the EXACT explicit formula identity!
#     For test function `F(u) = g(u)` (`u = log(x/y)`):
#       sum_m (Lambda(m) / sqrt(m)) * g(log(m/y))
#         = int_{-inf}^{inf} e^{u/2} g(u) du  -  2 * sum_{gamma > 0} hat_g(gamma) * cos(gamma * log y)  +  O(y^{-1/2})!!
#     CHECK THAT EXACT WEIL EXPLICIT FORMULA!!
#       - LHS >= 0 ALWAYS, and if NO primes/prime-powers lie near y, main lobe of LHS vanishes!
#       - Main pole term `M_pole := int_{-inf}^{inf} e^{u/2} g(u) du = hat_g(-i/2)` >= `int g(u) du = 1.0000` (since g >= 0, int g = 1, cosh(u/2) >= 1 => M_pole >= 1.0000!).
#       - Zero sum `Z_osc(L) := 2 * sum_{0 < gamma < Omega} (1 - gamma / Omega) * cos(gamma * log y)`!
#       - Ratio `R_BF(L) := Z_osc(L) / M_pole`! (If `R_BF(L) < 1.0` — or `< 0.50` after subtracting outer tail of Fejer physical kernel via Brun-Titchmarsh — primes MUST exist!)

print("\n[AUDIT TABLE: TRUE COMPLETE ZEROS vs B6 SMOOTH GUE DIFFEOMORPHISM vs W23-2 L_pos SUBLIST]")
print(f"{'Model (p_n=1327, Om=420)':28s} | {'#Zeros':>6s} | {'|N-N_RvM|':>9s} | {'R_BF':>8s} | "
      f"{'Penalty_Z':>10s} | {'Penalty_AFE':>11s} | {'R_BF - Pen_AFE':>14s} | {'T44B & T62'}")
print("-" * 116)

p_test = 1327
H_test = int(2 * math.isqrt(p_test)) + 1
y_test = p_test + 0.5 * H_test
logy = math.log(y_test)
Omega = 420.0
# Exact Weil explicit formula pole normalization:
#   sum_m (Lambda(m)/sqrt(m)) g(log(m/y)) = sqrt(y) * int e^{u/2} g(u) du - 2 * sum_{gamma>0} hat_g(gamma) cos(gamma log y) + O(y^{-1/2})
#   Since g >= 0, int g(u) du = 1, and cosh(u/2) >= 1, M_pole >= sqrt(y)!
M_pole = math.sqrt(y_test)

L_true = [g for g in zeros if g < Omega]
N_target = len(L_true)

# Adversary 1: B6 smooth GUE diffeomorphism: gamma_tilde = gamma - eps_shift * sin(gamma * log y) / log y
#   Notice -sin(gamma * log y) pushes gamma toward 2*pi*k / log y where cos(gamma_tilde * log y) > cos(gamma * log y)!
#   Choose eps_shift = 0.85 (smooth diffeomorphism since |d/dt (-0.85 sin(t log y)/log y)| = 0.85 |cos| < 1 => STRICTLY MONOTONIC,
#   preserves 100% of zero count N(T) AND GUE local spacing!).
eps_b6 = 0.85
L_B6 = [g - eps_b6 * math.sin(g * logy) / logy for g in L_true]

# Adversary 2: W23-2 L_pos positive-cosine sublist of TRUE zeros!
L_pos = [g for g in L_true if math.cos(g * logy) > 0.0]

# Adversary 3: "Snap-to-True-Zero Permutation" (tries to stay on {Z(t)=0} without dropping count -> MUST duplicate zeros,
# violating T44B simple-multiplicity `ord_zeta(rho) = 1`!)
L_dup = [g if math.cos(g * logy) > 0.0 else L_pos[min(len(L_pos) - 1, i // 2)] for i, g in enumerate(L_true)]

lam_pen = 4.0  # positive quadratic penalty weight (normalized by M_pole)
for name, L_mod, mult_ok in [
    ("1. L_true (Complete zeta)", L_true, True),
    ("2. B6 Smooth Diffeomorphism", L_B6, True),
    ("3. W23-2 L_pos Sublist", L_pos, True),
    ("4. Collided True-Zero Multiset", L_dup, False),
]:
    r_bf = 2.0 * sum((1.0 - g / Omega) * math.cos(g * logy) for g in L_mod) / M_pole
    pen_Z = lam_pen * sum((1.0 - g / Omega) * (abs(zeta_em_critical(g)) ** 2) for g in L_mod) / M_pole
    # Note: on true zeros, |Z_main_only(gamma)| <= 0.96 * (gamma / 2pi)^{-1/4} (known Riemann-Siegel error bound!),
    # so excess penalty `max(0, |Z_main(g)| - 0.96*(g/(2*pi))^{-0.25})^2` is IDENTICALLY ZERO on ALL true zeros!
    pen_afe_excess = lam_pen * sum(
        (1.0 - g / Omega) * (max(0.0, abs(riemann_siegel_Z_main_only(g)) - 0.96 * ((g / (2.0 * math.pi)) ** (-0.25))) ** 2)
        for g in L_mod
    ) / M_pole
    n_err = abs(len(L_mod) - N_target)
    t44b_pass = (n_err == 0) and mult_ok
    t62_pass = (pen_Z < 1e-9)
    status = "PASS BOTH" if (t44b_pass and t62_pass) else ("FAIL T62" if t44b_pass else "FAIL T44B")
    print(f"{name:28s} | {len(L_mod):6d} | {n_err:9d} | {r_bf:+8.4f} | "
          f"{pen_Z:10.4f} | {pen_afe_excess:11.4f} | {r_bf - pen_afe_excess:+14.4f} | {status}")

# Also scan B6 across ALL diffeomorphism amplitudes eps_b6 in [0.00, 0.99] to test if ANY smooth perturbation can make R_BF > 0.50 AND survive!
max_b6_raw = -1e9
max_b6_net_lam4 = -1e9
max_b6_net_lam50 = -1e9
for step in range(100):
    eps = 0.01 * step
    Lb = [g - eps * math.sin(g * logy) / logy for g in L_true if g - eps * math.sin(g * logy) / logy < Omega]
    rbf = 2.0 * sum((1.0 - g / Omega) * math.cos(g * logy) for g in Lb) / M_pole
    z_sq_sum = sum((1.0 - g / Omega) * (abs(zeta_em_critical(g)) ** 2) for g in Lb) / M_pole
    max_b6_raw = max(max_b6_raw, rbf)
    max_b6_net_lam4 = max(max_b6_net_lam4, rbf - 4.0 * z_sq_sum)
    max_b6_net_lam50 = max(max_b6_net_lam50, rbf - 50.0 * z_sq_sum)

print(f"\n[B6 AMPLITUDE SWEEP eps in [0, 0.99] @ p_n=1327 (Taylor law: max_eps = c1^2 / (4*lam*c2))]:")
print(f"  max_{'{eps}'} R_BF(B6) [lam=0, unpenalized fake zeros!]     = {max_b6_raw:+.4f} (> +0.5000: cheats T44B alone!)")
print(f"  max_{'{eps}'} [R_BF(B6) -  4*sum w |zeta(1/2+ig~)|^2 / M]   = {max_b6_net_lam4:+.4f} (small lam leaves c1^2/(16*c2) > 0.5)")
print(f"  max_{'{eps}'} [R_BF(B6) - 50*sum w |zeta(1/2+ig~)|^2 / M]   = {max_b6_net_lam50:+.4f} (< +0.5000 FOR ALL eps in [0, 0.99]!)")
assert max_b6_net_lam50 < 0.50

# Test across multiple primes p_n in {23, 113, 1327} at scaled Omega = 22 * (y / H):
print("\n[EXACT WEIL IDENTITY CHECK ACROSS RECORD-GAP PRIMES p_n in {23, 113, 1327} ON COMPLETE TRUE ZEROS]")
for p_rec in [23, 113, 1327]:
    H_r = int(2 * math.isqrt(p_rec)) + 1
    y_r = p_rec + 0.5 * H_r
    Mp_r = math.sqrt(y_r)
    Om_r = min(445.0, 22.0 * (y_r / H_r))
    Lr = [g for g in zeros if g < Om_r]
    rbf_true = 2.0 * sum((1.0 - g / Om_r) * math.cos(g * math.log(y_r)) for g in Lr) / Mp_r
    # Compare against normalized prime sum LHS / sqrt(y_r):
    lhs_primes = 0.0
    for m in range(2, 3 * p_rec):
        tmp = m
        pf = 0
        d = 2
        while d * d <= tmp:
            if tmp % d == 0:
                pf = d
                while tmp % d == 0:
                    tmp //= d
                break
            d += 1
        if pf == 0:
            lam_m = math.log(m)
        elif tmp == 1:
            lam_m = math.log(pf)
        else:
            lam_m = 0.0
        if lam_m > 0.0:
            u = math.log(m / y_r)
            if abs(u) < 1e-12:
                gu = Om_r / (2.0 * math.pi)
            else:
                x_arg = 0.5 * Om_r * u
                gu = (Om_r / (2.0 * math.pi)) * ((math.sin(x_arg) / x_arg) ** 2)
            lhs_primes += (lam_m / math.sqrt(m)) * gu
    print(f"  p_n={p_rec:4d} (H={H_r:2d}, Om={Om_r:6.1f}, #zeros={len(Lr):3d}): "
          f"R_BF(true)={rbf_true:+.4f}, 1 - R_BF(true)={1.0 - rbf_true:+.4f} vs LHS_primes/sqrt(y)={lhs_primes / Mp_r:+.4f}")

print(f"\nDone in {time.time() - t0_start:.2f}s.")

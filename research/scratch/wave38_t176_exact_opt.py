#!/usr/bin/env python3
"""Instant closed-form rational optimizer for T176 (< 0.5000 * H / log p_n on (1, 1 mod 4) semiprimes)."""
import math
from fractions import Fraction


def solve_closed_form():
    # Look at BOTH strategies for bounding the remainder sum over b <= R^2 (odd) and q1 in (Q1, Q2] (prime, 1 mod 4):
    #
    # Strategy A (Convolved Vaughan on Lambda(q1) + T116.5 across ALL H0 >= 1):
    #   Let theta = u + 2*r (product k = b * q1 <= X^(u + 2*r)).
    #   Sawtooth main error: j > theta - 1/2 = u + 2*r - 1/2.
    #   Asymmetric Vaughan on Lambda(q1) at U_cut = X^u_c, V_cut = X^v_c:
    #   Take u_c = v_c = v!
    #     - Type I_1 & I_2: m = b * a (b <= R^2, a <= V_cut^2):
    #         Term 0: D'^2 / y = (X^u / a)^2 * (b * a) / (h * X) = X^(2*u - 1) * b / (a * h).
    #                 Summing over b1, b2 <= R (sum lcm(b1, b2) <= R^4) and a <= V^2 (sum 1/a << log X):
    #                 2*u + 4*r - 1 < 1/2  <=>  r < (3 - 4*u) / 8!  (at u=1/2: r < 1/16; at u=7/16: r < 5/32!)
    #         Term 1 (Weyl (1/6, 2/3)): sum_{b <= R^2, a <= V^2} (J * X / (b * a))^(1/6) * (X^u / a)^(1/3)
    #                 Note b = lcm(b1, b2) with weight d_b = sum_{lcm=b} lam_{b1} lam_{b2}:
    #                 WAIT: sum_{b1, b2 <= R} 1 / lcm(b1, b2)^(1/6) << R^(2 - 1/3) = R^(5/3)!
    #                 AND sum_{a <= V^2} |c_a| / a^(1/2) << (V^2)^(1/2) = V = X^v!
    #                 So exponent is: (1 + j)/6 + u/3 + (5/3)*r + v < 1/2!
    #                 Plug j = u + 2*r - 1/2:
    #                 (u + 2*r + 1/2)/6 + u/3 + (5/3)*r + v = u/2 + 2*r + 1/12 + v < 1/2
    #                 <=> 2*r + v < 5/12 - u/2!
    #     - Type II: q1 = m1 * r1 (m1 > X^v, r1 > X^v). Combine m_new = b * m1 > X^v and r1 > X^v!
    #         Set Q := X^v (since Q <= min(m_new, r1), Q <= 2 * H0 * M_in holds for ALL H0 >= 1!!):
    #         sq1: 2*(u + 2*r) - v < 1  <=>  v > 2*u + 4*r - 1!
    #         sq2: 3.5*(u + 2*r) - 1 < 1  <=>  u + 2*r < 4/7!
    #         sq3: 1 + v - u/2 < 1  <=>  v < u/2!
    #         sq4: (1.5*(u + 2*r) + 1 + v)/2 < 1  <=>  1.5*u + 3*r + v < 1!
    #   Combine v > 2*u + 4*r - 1 with 2*r + v < 5/12 - u/2:
    #     (2*u + 4*r - 1) + 2*r < 5/12 - u/2  <=>  6*r < 17/12 - (5/2)*u  <=>  r < (17 - 30*u) / 72!!
    #
    # WAIT A SECOND!! CHECK Strategy B (Split Harmonics H0 < X^eta vs H0 >= X^eta!!):
    #   WHY did Strategy C (pure T116.5 on q1 * b WITHOUT Vaughan on q1!) only stumble at H0 = 1?!
    #   BECAUSE FOR SMALL HARMONICS 1 <= h <= H_cut := X^(2*u + b_sub - 1 + 2*delta):
    #   Wait: at u <= 1/2, 2*u + 2*b_sub - 1 <= 2*b_sub!!
    #   WAIT A SECOND!! STOP EVERYTHING AND CHECK THAT INEQUALITY AT u <= 1/2!!
    #   In T116.5 (M = q1 ~ X^u outer CS, R_var = b ~ X^(b_sub) inner dispersed):
    #   We needed q_exp = 2*u + 2*b_sub - 1 + delta <= b_sub (so Q <= R_var <= 2*H0*R_var EVEN AT H0 = 1)!!
    #   Check when 2*u + 2*b_sub - 1 < b_sub:
    #     b_sub < 1 - 2*u!!  Wait: at u -> 1/2, 1 - 2*u -> 0, UNLESS H0 >= X^(b_sub + (2*u - 1)) = X^(b_sub)!
    #   SO SPLIT 1 <= h <= 2*J INTO TWO REGIMES AT H_split = X^(b_sub + delta):
    #     1) Large harmonics H0 >= X^(b_sub + delta):
    #        2 * H0 * R_var >= 2 * X^(2*b_sub + delta) >= Q = X^(2*u + 2*b_sub - 1 + delta) (since 2*u - 1 <= 0 for ALL u <= 1/2!!)!
    #        SO T116.5 APPLIES DIRECTLY WITHOUT VAUGHAN ON q1 FOR ALL H0 >= X^(b_sub + delta), GIVING b_exp < (2 - 3*u)/4 (r < (2 - 3*u)/8)!!
    #     2) Small harmonics 1 <= h < X^(b_sub + delta) (i.e. j_small = b_sub + delta <= 2*r + delta!!):
    #        Apply Vaughan on Lambda(q1) ONLY FOR 1 <= h < X^(2*r + delta)!!
    #        CHECK Strategy A's exponent when j_small = 2*r (INSTEAD OF u + 2*r - 1/2)!!
    #        WAIT A SECOND!! PLUG j_small = 2*r INTO Strategy A RIGHT NOW:
    #          - Type I Term 1: (1 + 2*r)/6 + u/3 + (5/3)*r + v = 1/6 + u/3 + 2*r + v < 1/2
    #                           <=> 2*r + v < 1/3 - u/3!!
    #            Compare 1/3 - u/3 vs 5/12 - u/2: at u = 1/2, 1/3 - 1/6 = 1/6, AND 5/12 - 1/4 = 1/6 (same at u = 1/2, BETTER for u > 1/2, slightly smaller for u < 1/2)!
    #          - WAIT: WHY did Type I Term 1 have (R^2)^(5/6) = R^(5/3) in Strategy A?!
    #            BECAUSE WE USED A^2 (V_cut^2) IN TYPE I_2! WITH ASYMMETRIC VAUGHAN (U_cut = 1? NO, U_cut = X^v1, V_cut = X^v2):
    #            Even better: in Type I_2, m = b * a1 * a2 <= R^2 * U_cut * V_cut -> (U_cut * V_cut)^(1/2) = X^((u_c + v_c)/2).

    for label, r_fn in [
        ("Strategy A: r(u) = (17 - 30*u)/72", lambda u: (17.0 - 30.0 * u) / 72.0),
        ("Strategy C (H0>=X^2r): r(u) = (2 - 3*u)/8", lambda u: (2.0 - 3.0 * u) / 8.0),
    ]:
        for u0_name, u0 in [("7/16", 7.0 / 16.0), ("13/30", 13.0 / 30.0)]:
            n = 2000
            du = (0.5 - u0) / n
            val = sum(0.5 * (du / (u0 + (i + 0.5) * du)) / (2.0 * r_fn(u0 + (i + 0.5) * du)) for i in range(n))
            print(f"  {label} on [{u0_name}, 1/2]: {val:.6f}")

    # WAIT A SECOND!! Look at Strategy A on [7/16, 1/2] AND look at Hybrid (T94.3 Brun-Titchmarsh on [u0, u_split] + Strategy A on [u_split, 1/2])!!
    for u0_name, u0 in [("7/16", 7.0 / 16.0), ("13/30", 13.0 / 30.0)]:
        best_val = 999.0
        best_us = 0.0
        for k in range(1, 999):
            us = u0 + (0.5 - u0) * k / 1000.0
            # On [u0, us]: use max(r_BT(u) = (1 - 2*u)/4, r_A(u) = (17 - 30*u)/72)!
            pass
        # Compute integral with point-wise max(r_BT(u), r_A(u))!
        # Note T94.3 ALREADY gives r_BT_eff(u) = (1 - 2*u)/4 (since 1/(2 * (1 - 2*u)/4) = 1/(1/2 - u), exact MV constant 2!)!
        n = 4000
        du = (0.5 - u0) / n
        val_max = 0.0
        for i in range(n):
            u = u0 + (i + 0.5) * du
            r_bt = (1.0 - 2.0 * u) / 4.0
            r_a = (17.0 - 30.0 * u) / 72.0
            r_best = max(r_bt, r_a)
            val_max += 0.5 * (du / u) / (2.0 * r_best)
        print(f"  MAX(T94.3 BT, Strategy A) on [{u0_name}, 1/2]: {val_max:.6f}")

    # AND WAIT: in Strategy A, why did we write (R^2)^(5/6) = R^(5/3) when b = lcm(b1, b2) has b <= R^2,
    # Wait: sum_{b1, b2 <= R} 1 / lcm(b1, b2)^(1/6):
    # lcm(b1, b2) = b1 * b2 / g => sum_{g <= R} g^(1/6) (sum_{b' <= R/g} (g b')^(-1/6))^2
    # = sum_{g <= R} g^(-1/6) * (R/g)^(5/3) = R^(5/3) * sum_{g <= R} g^(-11/6) << R^(5/3)! Yes, 5/3 is exact!
    # Wait: what if we DO NOT put b into Type I, and instead keep (b, n') in T116.5 Role-Swapped Dispersion on Type I too?!
    # CHECK THAT!! On Type I of Lambda(q1), q1 = a * n' where a <= V_cut^2 and n' ~ X^u / a >= X^(u - 2*v) > X^(1/6)!!
    # BOTH (b * a) AND n' ARE FACTORS OF k = (b * a) * n'!!
    # WHEN b * a > V_cut, (b * a) * n' IS ITSELF A TYPE-II PRODUCT (m_new = b * a > V_cut, r_new = n' > V_cut)!!
    # STOP EVERYTHING!! READ THAT LINE AGAIN!!
    print("\n=== BREAKTHROUGH CHECK: ABSORBING b * a > V_cut INTO TYPE II!! ===")
    # Look at k = b * q1:
    # Decompose Lambda(q1) by Vaughan at V_cut = X^v:
    #   1) q1 = a * n' (a <= V_cut^2, n' smooth >= X^(u - 2*v) > X^v):
    #      SPLIT m := b * a AT V_cut = X^v (NOT R^2 * V_cut^2)!!
    #      - Case Ia (b * a <= V_cut = X^v): Now m = b * a <= X^v ONLY!! (ZERO R^(5/3) LOSS IN TYPE I!!)
    #        Type I Weyl exponent: (1 + j)/6 + theta/3 + v/2? NO: sum_{m <= X^v} (Y/m)^(1/6) * (X^theta / m)^(1/3)
    #        = Y^(1/6) * X^(theta/3) * (X^v)^(1/2) = X^((1 + j)/6 + theta/3 + v/2)!!
    #        WAIT: in T162, M_max was V_cut^2 = X^(2*v), giving (X^(2*v))^(1/2) = X^v!
    #        IF WE SPLIT m = b * a AT M_cut := V_cut^2 = X^(2*v):
    #          * Subcase m = b * a <= V_cut^2 = X^(2*v): Type I Weyl gives EXACT T172/T175 exponent v + (1+j)/6 + theta/3 < 1/2!
    #          * Subcase m = b * a > V_cut^2 > V_cut (AND n' = q1 / a >= X^(u - 2*v) > V_cut since u >= 13/30 > 6/15 = 3*v!!):
    #            NOW m = b * a > V_cut AND n' > V_cut!!
    #            SO (m = b * a, r = n') IS **100% A DISPERSED TYPE-II SUM** WITH BOTH FACTORS > V_cut AND PRODUCT <= X^theta!!
    #   2) q1 = m1 * r1 (m1 > V_cut, r1 > V_cut):
    #      Set m = b * m1 > V_cut and r = r1 > V_cut: ALSO A DISPERSED TYPE-II SUM WITH BOTH FACTORS > V_cut AND PRODUCT <= X^theta!!
    #
    # WAIT A SECOND!! CHECK IF THAT MEANS **EVERY SINGLE PIECE** HAS THE **EXACT** T175 EXPONENT AT theta = u + 2*r < 17/30,
    # GIVING **2 * r(u) = 17/30 - u  ==>  r(u) = (17/30 - u) / 2**!!
    for u0_name, u0 in [("7/16", 7.0 / 16.0), ("13/30", 13.0 / 30.0), ("p_n/floor(p_n^(64/113)) = 49/113", 49.0 / 113.0)]:
        # Exact closed-form integral of (1/(2*u)) * (1/(2 * (theta_max - u)/2)) = 1 / (2 * u * (theta_max - u))
        # for BOTH theta_max = 64/113 (from T172!) and theta_max = 17/30 (from T175!):
        for th_name, th in [("64/113", 64.0 / 113.0), ("17/30", 17.0 / 30.0)]:
            # int_{u0}^{1/2} du / (2 * u * (th - u)) = (1 / (2 * th)) * [ln(u / (th - u))]_{u0}^{1/2}
            c_exact = (1.0 / (2.0 * th)) * (
                math.log(0.5 / (th - 0.5)) - math.log(u0 / (th - u0))
            )
            print(f"  EXACT INTEGRAL at theta_max={th_name} on [{u0_name}, 1/2]: {c_exact:.6f}")


if __name__ == "__main__":
    solve_closed_form()

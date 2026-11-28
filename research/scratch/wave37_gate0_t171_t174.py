#!/usr/bin/env python3
"""
Wave 37 Gate-0 Stress-Test for T171-T174 (pure Python stdlib, 0 violations required):
- T171: Shifted-denominator e(y / (b + alpha)) Weyl (1/6, 2/3) bound across all 4 regimes
        and chiFourReal-twisted Type-I hyperbolic sum bound.
- T172: Exact rational parameter verification for self-contained single-band (39/83 -> 47/83)
        chi_{-4}-twisted von Mangoldt sawtooth bound & unconditional split gateways.
- T173: Exact Jacobi J(m) unramified 3(mod 4) vanishing, odd Buchstab decomposition,
        and cube-rough 2*pi_{1mod4} + 4*|Semiprimes_(1,1)| formula.
- T174: Universal m % 4 == 3 -> J(m) == 0, Even(M) -> J(M - j)*J(M + j) == 0 & J(M^2 - j^2) == 0
        on coprime pairs, and gcd(M^2 - j1^2, M^2 - j2^2) prime factors <= 2D - 3.
"""

import cmath
from fractions import Fraction
import math
import time


def chi4(n: int) -> int:
    if (n & 1) == 0:
        return 0
    return 1 if (n & 3) == 1 else -1


def jacobi_J(m: int) -> int:
    if m == 0:
        return 0
    s = 0
    d = 1
    while d * d <= m:
        if m % d == 0:
            s += chi4(d)
            if d * d != m:
                s += chi4(m // d)
        d += 1
    return s


def test_t171():
    v = 0
    # Check norm_sum_e_div_add_shift_dyadic_weyl_one_sixth_all_pos_le for D in [5, 6, 12, 30], alpha in [0, 0.25, 0.5, 0.75, 1.0]
    for D in (5, 6, 12, 30):
        for B in (D, D + 1, int(1.5 * D), 2 * D):
            for alpha in (0.0, 0.25, 0.5, 0.75, 1.0):
                for y in (0.1, D * D / 8.0, D * D / 4.0, D ** 2.2, D ** 3.0, D ** 4.2):
                    tot = sum(cmath.exp(2j * math.pi * y / (b + alpha)) for b in range(D, B))
                    rhs = 18.0 * (D * D / y) + 8000.0 * (y ** (1.0 / 6.0)) * (D ** (1.0 / 3.0))
                    if abs(tot) > rhs + 1e-9:
                        v += 1
    # Also check partial fraction bounds for m in [D, 2*D] (since m = (B'-1-j) + alpha with D <= B'-1-j <= 2D-1, alpha in [0, 1] -> m in [D, 2D]!)
    for D in (5, 6, 10, 25):
        for q in range(1, D):
            for alpha in (Fraction(0), Fraction(1, 4), Fraction(3, 4), Fraction(1)):
                for b in range(D, 2 * D):
                    m = Fraction(b) + alpha  # in [D, 2*D]
                    delta = Fraction(1, (m - 1) * (m + q - 1)) - Fraction(1, m * (m + q))
                    # Note m <= 2*D, m + q < 3*D, m - 1 >= (4/5)*D:
                    if not (Fraction(2, 81 * D ** 3) <= delta <= Fraction(5, 2 * D ** 3)):
                        v += 1
                    if b >= D + 1:
                        delta_next = Fraction(1, (m - 2) * (m + q - 2)) - Fraction(1, (m - 1) * (m + q - 1))
                        if not (delta_next - delta >= Fraction(1, 81 * D ** 4)):
                            v += 1
    return v


def test_t172_exponents():
    v = 0
    # Self-contained single-band parameters for theta = 47 / 83:
    theta = Fraction(47, 83)
    k_lo_exp = Fraction(39, 83)   # < 1/2: 39/83 = 0.46988 <= 2499/5000!
    j_exp = Fraction(1103, 16600)
    v_exp = Fraction(553, 4150)   # = 1106 / 8300; 2 * v_exp = 553 / 2075
    eps_div = theta * Fraction(1, 2000)  # = 47 / 166000 (since m <= X^theta)
    target_band = Fraction(3319, 6640)   # = 1/2 - 1/6640 = 82975 / 166000

    # Check 24 <= (K_lo / m + 1) requires K_lo / V_cut^2 -> 39/83 - 553/2075:
    if not (k_lo_exp - 2 * v_exp > 0):
        v += 1
    # 39/83 - 553/2075 = (975 - 553)/2075 = 422 / 2075 > 0.203!
    assert k_lo_exp - 2 * v_exp == Fraction(422, 2075)

    # 1. Prefix [2, K_lo]:
    if not (k_lo_exp <= target_band):
        v += 1
    # 2. Sawtooth main error: theta - j_exp:
    saw = theta - j_exp  # 47/83 - 1103/16600 = (9400 - 1103)/16600 = 8297/16600
    assert saw == Fraction(8297, 16600) and saw <= target_band
    # 3. Type I (D_hi <= K_hi / m, y_a = h * (X/4) / m, h <= 2 * J <= 2 * X^j_exp):
    #    Term 0: m <= V_cut^2 = X^(2*v_exp), sum_m (K_hi/m)^2 / (X/m) = K_hi^2 / X * sum_m 1/m -> 2*theta - 1 (even without V_cut^2!)
    #    Or with V_cut^2: 2*v_exp + 2*theta - 1? Wait: (K_hi/m)^2 / (X/m) = K_hi^2 / (X * m), summed over m <= M_max gives O(log X * K_hi^2 / X)!
    #    Check T162's coarse bound: M_max * K_hi^2 / X -> 2*v_exp + 2*theta - 1:
    t_I0 = 2 * v_exp + 2 * theta - 1  # 553/2075 + 11/83 = 828/2075 = 0.3990 <= target_band!
    assert t_I0 == Fraction(828, 2075) and t_I0 <= target_band
    #    Term 1: y <= 2 * J * X = X^(1 + j_exp), sum_m w(m) / sqrt(m) <= sqrt(M_max) = X^v_exp (for I2; X^(v_exp/2) for I1):
    t_I1 = v_exp + (1 + j_exp) * Fraction(1, 6) + theta * Fraction(1, 3)
    # 553/4150 + 17703/99600 + 47/249 = (13272 + 17703 + 18800)/99600 = 49775/99600 = 1991/3984!
    assert t_I1 == Fraction(1991, 3984) and t_I1 <= target_band
    # 4. Type II squared (Q = V_cut = X^v_exp, M_in <= X^(theta/2), M_out >= X^(k_lo_exp/2)/3):
    target_sq = 2 * target_band  # 3319 / 3320 = 165950 / 166000
    t2_1 = 2 * theta - v_exp + 2 * eps_div  # wait: B_max^2 contributes 2 * (theta/2 * 1/2000)? Let's check T162!
    # In T162: B_max = 2 * C0 * M_in^(1/2000) <= X^(theta / 4000), so B_max^2 <= X^(theta / 2000), PLUS tau <= X^(theta/2000)?
    # Wait: in T162 lines 29-30: B_max = 2*C0*X^(16/565000) (since 32/113 * 1/2000 = 16/565000), and eps = 4 * (16/565000) = 64/565000?
    # Let's check 64 / 226000 in T162: 64 / 113 * 1 / 2000 = 64 / 226000! Yes, eps = theta / 2000!
    eps_t162 = theta * Fraction(1, 2000)  # 47 / 166000
    sq1 = 2 * theta - v_exp + eps_t162
    sq2 = 3 * theta + theta / 2 - 1 + eps_t162
    sq3 = 1 + v_exp - k_lo_exp / 2 + eps_t162
    sq4 = (theta + theta / 2 + 1 + v_exp) / 2 + eps_t162
    for sq in (sq1, sq2, sq3, sq4):
        if not (sq <= target_sq):
            print("Failed sq:", sq, target_sq)
            v += 1
    # Final log absorption: target_band + 6 / 565000 <= 2499 / 5000 (= 0.4998 < 1/2)!
    out_exp = target_band + Fraction(6, 565000)
    assert out_exp < Fraction(24999, 50000)
    return v


def test_t173_t174():
    t0 = time.time()
    LIM = 300_000
    spf = list(range(LIM + 1))
    for i in range(2, int(math.isqrt(LIM)) + 1):
        if spf[i] == i:
            for j in range(i * i, LIM + 1, i):
                if spf[j] == i or spf[j] == j:
                    if spf[j] == j:
                        spf[j] = i
    primes = [p for p in range(2, 280_000) if spf[p] == p]
    J = [jacobi_J(m) for m in range(LIM + 1)]

    v = 0
    # T174a: EVERY m with m % 4 == 3 has J(m) == 0 (even non-squarefree)!
    for m in range(3, LIM + 1, 4):
        if J[m] != 0:
            v += 1

    # T173a: EVERY m >= 2 with spf[m] % 4 == 3 and spf[m]^2 not dividing m has J[m] == 0!
    for m in range(2, LIM + 1):
        q = spf[m]
        if (q & 3) == 3 and (m // q) % q != 0:
            if J[m] != 0:
                v += 1

    # T173b & T173c + T174b & T174c across primes!
    for idx in range(1, len(primes) - 1):
        p = primes[idx]
        if p > 250_000:
            break
        q_next = primes[idx + 1]
        M = (p + q_next) // 2
        D = (q_next - p) // 2
        if idx < 1500 or D >= 20 or idx % 50 == 0:
            # T174: Even(M) -> for all odd (M - j), J(M - j) * J(M + j) == 0, and if gcd(j, M)==1 then J(M^2 - j^2) == 0!
            if (M & 1) == 0:
                for j in range(1, D):
                    if ((M - j) & 1) == 1:
                        if J[M - j] * J[M + j] != 0:
                            v += 1
                        if math.gcd(j, M) == 1:
                            if jacobi_J(M * M - j * j) != 0:
                                v += 1
            # T174: gcd(M^2 - j1^2, M^2 - j2^2) has all prime factors <= 2*D - 3 for 1 <= j1 < j2 < D!
            if D <= 40:
                for j1 in range(1, D):
                    for j2 in range(j1 + 1, D):
                        g = math.gcd(M * M - j1 * j1, M * M - j2 * j2)
                        x = g
                        while x > 1:
                            pr = spf[x]
                            if pr > 2 * D - 3:
                                v += 1
                            while x % pr == 0:
                                x //= pr
            # T173b & T173c:
            H = 1 + int(math.isqrt(4 * p))
            U = p + H
            s = math.isqrt(p)
            sq = (s + 1) * (s + 1)
            d = max(3, int(U ** (1.0 / 3.0)) + 1)
            while d ** 3 <= U:
                d += 1
            if d <= p + 1:
                odd_I = [m for m in range(p + 1, U + 1) if (m & 1) == 1]
                tot = sum(J[m] for m in odd_I)
                p1 = sum(J[m] for m in odd_I if spf[m] >= d)
                p2 = sum(J[m] for m in odd_I if spf[m] < d and (spf[m] & 3) == 1)
                p3 = sum(J[m] for m in odd_I if spf[m] < d and (spf[m] & 3) == 3 and m % (spf[m] * spf[m]) == 0)
                if tot != p1 + p2 + p3:
                    v += 1
                r_odd = [m for m in odd_I if spf[m] >= d and m != sq]
                lhs_r = sum(J[m] for m in r_odd)
                pi_1 = sum(1 for m in range(p + 1, U + 1) if spf[m] == m and (m & 3) == 1)
                semi_11 = sum(
                    1 for m in r_odd
                    if spf[m] != m and (m & 3) == 1 and (spf[m] & 3) == 1 and ((m // spf[m]) & 3) == 1
                )
                if lhs_r != 2 * pi_1 + 4 * semi_11:
                    v += 1
    print(f"  Checked T173 & T174 up to {LIM:,} in {time.time() - t0:.2f}s: v={v}")
    return v


if __name__ == "__main__":
    v171 = test_t171()
    v172 = test_t172_exponents()
    v173_174 = test_t173_t174()
    print(f"Wave 37 Gate-0: v171={v171}, v172={v172}, v173_174={v173_174}")
    assert v171 == 0 and v172 == 0 and v173_174 == 0
    print("ALL WAVE 37 GATE-0 CHECKS PASSED (0 violations)!")

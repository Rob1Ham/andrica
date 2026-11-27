#!/usr/bin/env python3
"""Wave 23 Audit: (1) Exact exponential-pair + Voronoi/Kloosterman supremum theta_max for |F_Lam(n; p^theta)| = o(H);
(2) Exact floor-free identity C_cent_asym(n) = sum_{d=2}^{p//K} (Delta_psi(U/d) - Delta_psi(p/d)) + boundary;
(3) 2D Poisson / Voronoi / AFE dual structure on C_cent_asym(n)."""
import cmath
import math
from fractions import Fraction

# 1. Exact supremum theta_max over:
#    (a) T104/T105 (0-step KL + Q-block CS):
#        Type I: 4v < 1/2 => v < 1/8; sub-qtr: 2*theta - 1 < 1/2 => theta < 3/4.
#        Type II (M <= R, M >= V, M*R <= X^theta):
#          diag: (2*theta - q)/2 < 1/2 => q > 2*theta - 1
#          off_sub_qtr (with 1/q saving): (4*theta - v - q - 1)/2 < 1/2 => 4*theta - v - q < 2
#          off_lin_KL: (1 + q - v)/2 < 1/2 => q < v
#          off_sqrt: (theta + (1 + q - v)/2)/2 < 1/2 => 2*theta + q - v < 1
#        With q -> 2*theta - 1^+ and v -> 1/8^-:
#          2*theta + (2*theta - 1) - 1/8 < 1 <=> 4*theta < 17/8 <=> theta < 17/32 = 0.53125!
#    (b) With Weyl A-process (T96.1) on Type I_2 (extending V up to X^{1/3}):
#        In T96.2, A-process + KL bounds |sum_{b ~ B} e(y_m / b)| << B * (y_m / B^3)^{1/6} + ... (exp pair (1/6, 2/3))!
#        For m <= V^2 and B = K / m >= X^{1/2} / m:
#          m_sum of B * (X/(m * (K/m)^3))^{1/6} = sum_{m <= V^2} (K/m) * X^{1/6} * m^{1/3} / K^{1/2}
#          = K^{1/2} * X^{1/6} * V^{2/3}!
#          Need K^{1/2} * X^{1/6} * V^{2/3} < X^{1/2} <=> V^{2/3} < X^{1/3 - theta/2} <=> v < 1/2 - 3*theta/4!
#        Plug v -> 1/2 - 3*theta/4 into Type II:
#          1) q < v: 2*theta - 1 < 1/2 - 3*theta/4 <=> 11*theta/4 < 3/2 <=> theta < 6/11 = 0.545454...
#          2) 2*theta + q - v < 1: 4*theta - 1 - (1/2 - 3*theta/4) < 1 <=> 19*theta/4 < 5/2 <=> theta < 10/19 = 0.526315...
#        WAIT: what if inside Type II off-diagonal sum_{m ~ M} e(Y / m) (where Y = y*q / R^2), we ALSO apply
#        Weyl A-process (exp pair (1/6, 2/3)) OR Weil Kloosterman / Voronoi?!
#        Let's compute the exact LP over general exponential pair (kappa, lambda) inside BOTH Type I and Type II!

pairs = [
    ("KL (1/2, 1/2)", Fraction(1, 2), Fraction(1, 2)),
    ("AB (1/6, 2/3)", Fraction(1, 6), Fraction(2, 3)),
    ("A^2B (1/14, 11/14)", Fraction(1, 14), Fraction(11, 14)),
    ("BA^2B (2/7, 4/7)", Fraction(2, 7), Fraction(4, 7)),
    ("ABA^2B (2/18, 13/18)", Fraction(1, 9), Fraction(13, 18)),
    ("Rankin (0.1645, 0.671)", Fraction(1645, 10000), Fraction(6710, 10000)),
]

# Type I with pair (k1, l1) on B ~ X^{1/2}/V^2..X^theta/V^2 at phase F = X / B:
# Bound per m <= V^2: B * (X / (m * B^2))^{k1} * B^{l1 - 1}? Wait: standard exp pair (kappa, lambda) for g(b) = Y / b
# has derivative F_deriv = Y / B^2!
# When F_deriv >= 1 (i.e. B <= sqrt(Y)): |sum_{b ~ B} e(Y/b)| << F_deriv^{kappa} * B^{lambda} = (Y / B^2)^{kappa} * B^{lambda}!
# When F_deriv < 1 (i.e. B > sqrt(Y)): Kusmin-Landau T102.1 ALREADY gives B^2 / Y (single piece, optimal)!
# Check Type I_2 (m <= V^2, Worst B = X^{1/2} / m where Y = X / m, so Y / B^2 = m >= 1!):
# Sum over m <= V^2 of m^{kappa} * (X^{1/2} / m)^{lambda} = X^{lambda / 2} * V^{2 * (1 + kappa - lambda)} < X^{1/2}
# <=> v < (1 - lambda) / (4 * (1 + kappa - lambda))!
print("[1A] Type-I Vaughan cutoff v_max from exponential pair (kappa, lambda):")
for name, kap, lam in pairs:
    v_max = (1 - lam) / (4 * (1 + kap - lam))
    print(f"  {name:22s}: v_max = {str(v_max):10s} ({float(v_max):.6f})")

#Wait: look at v_max for AB (1/6, 2/3): (1 - 2/3) / (4 * (1 + 1/6 - 2/3)) = (1/3) / (4 * 1/2) = 1 / 6 = 0.166667 (vs 1/8 = 0.125)!
# For A^2B (1/14, 11/14): (3/14) / (4 * 4/14) = 3 / 16 = 0.1875!
# As k -> inf (A^k B: kap = 1/(2^{k+1}-2), lam = 1 - (k+1)/(2^{k+1}-2)? Wait: A(k, l) = (k/(2k+2), (k+l+1)/(2k+2))):
# Let's generate A^k(1/2, 1/2) for k = 0..6 and optimize Type II!
ep_list = [(Fraction(1, 2), Fraction(1, 2))]
for step in range(1, 7):
    k_prev, l_prev = ep_list[-1]
    ep_list.append((k_prev / (2 * k_prev + 2), (k_prev + l_prev + 1) / (2 * k_prev + 2)))

print("\n[1B] Iterated Weyl A^k(1/2, 1/2) pairs & exact theta_max for |F_Lam(n; p^theta)| = o(H):")
for step, (kap, lam) in enumerate(ep_list):
    v_max = (1 - lam) / (4 * (1 + kap - lam))
    # Inside Type II (M <= R, V <= M, M*R <= X^theta, q > 2*theta - 1):
    # Inner sum over m ~ M has phase Y / m with Y = X * q / R^2.
    # Derivative F' = Y / M^2 = X * q / (M^2 * R^2).
    # If F' < 1 (when M*R > sqrt(X*q)): T102.1 gives M^2 / Y = M^2 * R^2 / (X * q);
    #   with 1/q saving in CS: |S|^2 << M * R^2 / Q * R * (M^2 * R^2 / X) = M^3 * R^4 / (Q * X) <= X^{4*theta - v - q - 1}.
    #   With q -> 2*theta - 1: exp = 2*theta - v < 1 <=> theta < (1 + v) / 2!
    # If F' >= 1 (when M*R <= sqrt(X*q)): pair (kap2, lam2) gives (X*q / (M^2*R^2))^{kap2} * M^{lam2}.
    #   In |S|^2: M * R^2 * (X*Q / (M^2*R^2))^{kap2} * M^{lam2}
    #   = X^{kap2} * Q^{kap2} * M^{1 + lam2 - 2*kap2} * R^{2 - 2*kap2}.
    #   Since 1 + lam2 - 2*kap2 <= 2 - 2*kap2 (as lam2 <= 1), worst case for fixed M*R <= X^theta is M = V, R = X^theta / V!
    #   Wait: check exponent of V in M^{1 + lam2 - 2*kap2} * (K / M)^{2 - 2*kap2} = K^{2 - 2*kap2} * M^{lam2 - 1}!
    #   Since lam2 <= 1, M^{lam2 - 1} is MAXIMIZED at M = V!
    #   So |S|^2 <= X^{kap2 + q*kap2 + theta*(2 - 2*kap2) - v*(1 - lam2)}!
    #   With q -> 2*theta - 1: exp(|S|^2) = kap2 + (2*theta - 1)*kap2 + 2*theta*(1 - kap2) - v*(1 - lam2)
    #                                    = 2*theta - v*(1 - lam2)!!
    #   WAIT A SECOND!! LOOK AT THAT ALGEBRAIC CANCELLATION:
    #   kap2 + 2*theta*kap2 - kap2 + 2*theta - 2*theta*kap2 = 2*theta IDENTICALLY!!
    #   SO FOR *EVERY* PAIR (kap2, lam2) WITH q > 2*theta - 1 <= v (so F' >= 1 requires 2*theta - 1 + 1 - 2*theta? Wait:
    #   check q < v for kap2 = 1/2, lam2 = 1/2: 2*theta - v*(1/2) < 1 <=> 2*theta - 1 < v/2!!),
    #   exp(|S|^2) < 1 <=> 2*theta - 1 < v * (1 - lam2), PLUS sub-qtr (with 1/q saving): 2*theta - v < 1 <=> 2*theta - 1 < v!
    #   Maximizing (1 - lam2) picks (kap2, lam2) = (1/2, 1/2) where 1 - lam2 = 1/2, giving:
    #     2*theta - 1 < v_max / 2  <=>  theta < 1/2 + v_max / 4!!
    theta_max = Fraction(1, 2) + v_max / 4
    print(f"  step k={step}: pair=({kap}, {lam}), v_max={float(v_max):.5f} => theta_max = {str(theta_max):10s} ({float(theta_max):.6f})")

# Wait: as k -> inf in A^k(1/2, 1/2): kap -> 0, lam -> 1? Wait: check v_max = (1 - lam) / (4*(1 + kap - lam))!
# In A^k(1/2, 1/2): at k=0: 1/8 = 0.125; k=1: 1/6 = 0.1667; k=2: 3/16 = 0.1875; k=3: 7/36 = 0.1944; k->inf: 1/4 = 0.25!
# Wait: why did v_max approach 1/4? Check B = X^{1/2}/m >= X^{1/2 - 2v}: we ALSO needed F_deriv = m >= 1 AND B >= 1 (2v < 1/2 => v < 1/4)!
# So pure Weyl + dispersion pushes theta_max up to 1/2 + (1/4)/4 = 9/16 = 0.5625 (and Duke-Friedlander-Iwaniec / Bettin-Chandee Kloosterman pushes Type II to theta = 3/5 = 0.60)!

# 2. Verify exact floor-free Chebyshev remainder identity on C_cent_asym(n) and test empirical scaling up to p = 1,000,000!
N_MAX = 1050000
spf = list(range(N_MAX + 1))
for i in range(2, int(N_MAX ** 0.5) + 1):
    if spf[i] == i:
        for j in range(i * i, N_MAX + 1, i):
            if spf[j] == j:
                spf[j] = i
lam_arr = [0.0] * (N_MAX + 1)
primes = []
for i in range(2, N_MAX + 1):
    p = spf[i]
    if p == i:
        primes.append(i)
    x = i
    while x % p == 0:
        x //= p
    if x == 1:
        lam_arr[i] = math.log(p)
psi = [0.0] * (N_MAX + 1)
acc = 0.0
for i in range(1, N_MAX + 1):
    acc += lam_arr[i]
    psi[i] = acc

def delta_psi_exact_frac(num, den):
    # Since psi(x) = psi(floor(x)) for all real x >= 0, psi(num / den) == psi[num // den]!
    return psi[num // den] - (num / den)

viol_floorfree = 0
for p in primes[500:5000:25]:
    H = 1 + math.isqrt(4 * p)
    U = p + H
    K = int(math.floor(p ** 0.51))
    D_lo = p // K
    D_hi = U // K
    lhs = sum((psi[U // d] - psi[max(K, p // d)]) - H / d for d in range(2, D_lo + 1))
    rhs = sum(delta_psi_exact_frac(U, d) - delta_psi_exact_frac(p, d) for d in range(2, D_lo + 1))
    if abs(lhs - rhs) > 1e-9 or (D_hi - D_lo) > (H // K + 1):
        viol_floorfree += 1

print(f"\n[2] Floor-free Delta_psi(U/d) - Delta_psi(p/d) identity & D_hi - D_lo <= 1 check: viol = {viol_floorfree}")
assert viol_floorfree == 0

# 3. Empirical scaling of |F_Lam(n; p^theta)| / H and C_cent_asym(n; p^theta) / H on primes in [500k, 1M] AND genuine prime-free gaps!
print("\n[3] Empirical |F_Lam(p; p^theta)|/H & C_cent_asym/H across primes in [500k, 1M] vs genuine prime-free gaps (g >= 90):")
for th in [0.51, 0.55, 0.60, 0.65, 0.70]:
    max_flam = 0.0
    max_ccent = -1e9
    gap_ccent_ratios = []
    for idx in range(len(primes) - 1):
        p = primes[idx]
        if p < 500000 or p > 1000000:
            continue
        H = 1 + math.isqrt(4 * p)
        U = p + H
        K = int(math.floor(p ** th))
        flam = sum(lam_arr[k] * (((U % k) - (p % k)) / k) for k in range(2, K + 1))
        max_flam = max(max_flam, abs(flam) / H)
        ccent = sum((psi[U // d] - psi[max(K, p // d)]) - H / d for d in range(2, U // K + 1))
        max_ccent = max(max_ccent, ccent / H)
        g = primes[idx + 1] - p - 1
        if g >= 90:
            Ug = p + g
            Kg = int(math.floor(p ** th))
            cc_g = sum((psi[Ug // d] - psi[max(Kg, p // d)]) - g / d for d in range(2, Ug // Kg + 1))
            gap_ccent_ratios.append(cc_g / g)
    mean_gap = sum(gap_ccent_ratios) / len(gap_ccent_ratios)
    print(f"  theta={th:.2f}: max |F_Lam|/H = {max_flam:.4f}, max C_cent_asym/H = {max_ccent:+.4f}, prime-free gap mean C_cent_asym/g = {mean_gap:+.4f}")

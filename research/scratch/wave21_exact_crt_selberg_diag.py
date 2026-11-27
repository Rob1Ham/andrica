#!/usr/bin/env python3
"""
Exact 15-digit Selberg diagonalization evaluation of M_CRT(R) / M_1(R) (including ALL r = 0..inf!)
up to R = 8,000 (corresponding to p_n = R^2 = 64,000,000)!
Formula:
  xi_m = mu(m) * phi(m) * sum_{m | d <= R} lambda_d / d   (squarefree m <= R)
  M_1(R) = sum_{n <= R, sqf} xi_n^2 / phi(n)
  For each d_0 <= R (with r_0 = rad(d_0)):
    E[1_{d_0 | m} W_R(m)] = (1 / d_0) * sum_{n <= R, sqf, (n, r_0)=1} (1 / phi(n)) * (sum_{a | r_0, a*n <= R} (mu(a)*a/phi(a)) * xi_{a*n})^2
Wait: notice S(r_0) := d_0 * E[1_{d_0 | m} W_R(m)] depends ONLY on r_0 = rad(d_0)!
And by Mobius-like subset convolution / SOS, let's check:
For each n <= R (sqf), define for squarefree r_0 <= R:
Wait: if we instead swap the sum over d_0 and n:
For fixed n <= R (sqf), let B = R // n! Notice a | r_0 AND a <= B depends ONLY on g = gcd(r_0, prod_{p <= B} p)?
Wait: even simpler, for R <= 4000, let's compute S(r_0) directly or check R = 100, 300, 1000, 3000!
"""
import math

def exact_crt_ratio(R: int, k_list):
    mu = [0] * (R + 1)
    phi = list(range(R + 1))
    rad = [1] * (R + 1)
    mu[1] = 1
    primes = []
    comp = [False] * (R + 1)
    for i in range(2, R + 1):
        if not comp[i]:
            primes.append(i)
            mu[i] = -1
            phi[i] = i - 1
            rad[i] = i
        for p in primes:
            ip = i * p
            if ip > R:
                break
            comp[ip] = True
            if i % p == 0:
                mu[ip] = 0
                phi[ip] = phi[i] * p
                rad[ip] = rad[i]
                break
            else:
                mu[ip] = -mu[i]
                phi[ip] = phi[i] * (p - 1)
                rad[ip] = rad[i] * p

    # Group d_0 <= R by r_0 = rad(d_0): H_rad[r_0] = sum_{d_0 <= R : rad(d_0) = r_0} (1 / d_0)
    H_rad = [0.0] * (R + 1)
    for d0 in range(1, R + 1):
        H_rad[rad[d0]] += 1.0 / d0

    sqf = [m for m in range(1, R + 1) if mu[m] != 0]
    # Prime factors of each squarefree r0 <= R
    pf = [[] for _ in range(R + 1)]
    for p in primes:
        for mult in range(p, R + 1, p):
            if mu[mult] != 0:
                pf[mult].append(p)

    lR = math.log(R + 1.0)
    print(f"\n=== EXACT CRT Diagonalization at R = {R} (p ~ {R*R:,}) ===")
    for k in k_list:
        lam_div_d = [0.0] * (R + 1)
        for d in sqf:
            lam_div_d[d] = mu[d] * ((math.log((R + 1.0) / d) / lR) ** k) / d
        xi = [0.0] * (R + 1)
        for m in sqf:
            s = 0.0
            for d in range(m, R + 1, m):
                if lam_div_d[d] != 0.0:
                    s += lam_div_d[d]
            xi[m] = mu[m] * phi[m] * s

        M1 = sum((xi[n] * xi[n]) / phi[n] for n in sqf)

        # Compute sum_{d0 <= R} E[1_{d0 | m} W_R(m)]:
        # Swap order: for each squarefree m1, m2? No: write inner linear form for (r0, n):
        # Notice a | r0 and (n, r0) = 1: set m = a * n (squarefree <= R)!
        # For fixed n and a (coprime, a*n <= R), which squarefree r0 <= R have (n, r0) = 1 and a | r0?!
        # Wait: inside the square, we sum over a1 | r0, a2 | r0 with (n, r0) = 1!
        # That holds iff lcm(a1, a2) | r0 AND gcd(n, r0) = 1!
        # Let L = lcm(a1, a2) (so L * n <= R? Wait: a1*n <= R and a2*n <= R, L can exceed R//n, only L <= R is required for r0 <= R!).
        #Even faster for R <= 2000: iterate n in sqf; let B = R // n; do Zeta/Mobius transform or direct for small omega(r0)!
        # Wait: even simpler! Fix n in sqf (note for n > R//2, B = R//n = 1, so ONLY a = 1 contributes!!).
        # THAT'S HUGE!! Check that:
        #   - If n > R // 2 (half of all n!): B = R // n == 1, so ONLY a = 1 satisfies a * n <= R!!
        #     Contribution of n > R // 2 is (xi[n]^2 / phi[n]) * sum_{(r0, n)=1} H_rad[r0]!
        # Let's use exact Mobius inversion for gcd(r0, n) = 1:
        # For any n, sum_{r0 : L | r0, (r0, n)=1} H_rad[r0] = sum_{g | n} mu(g) * J_div[L * g]
        # where J_div[q] := sum_{q | r0 <= R} H_rad[r0] (0 if q > R)!!
        J_div = [0.0] * (R + 1)
        for q in sqf:
            s = 0.0
            for r0 in range(q, R + 1, q):
                s += H_rad[r0]
            J_div[q] = s

        # Precompute divisors of squarefree m <= R
        divs = [[] for _ in range(R + 1)]
        for d in sqf:
            for m in range(d, R + 1, d):
                if mu[m] != 0:
                    divs[m].append(d)

        total_tau_W = 0.0
        w_a = [0.0] * (R + 1)
        for a in sqf:
            w_a[a] = (mu[a] * a) / phi[a]

        for n in sqf:
            B = R // n
            # Active a's: squarefree a <= B with gcd(a, n) == 1
            act = [a for a in sqf if a <= B and math.gcd(a, n) == 1]
            # Expand square over a1, a2 in act:
            acc_n = 0.0
            for i, a1 in enumerate(act):
                v1 = w_a[a1] * xi[a1 * n]
                for j in range(i, len(act)):
                    a2 = act[j]
                    L = (a1 * a2) // math.gcd(a1, a2)
                    if L > R:
                        continue
                    # sum_{r0 <= R : L | r0, (r0, n) = 1} H_rad[r0] = sum_{g | n, L*g <= R} mu[g] * J_div[L * g]
                    c_L = 0.0
                    for g in divs[n]:
                        Lg = L * g
                        if Lg > R:
                            break
                        c_L += mu[g] * J_div[Lg]
                    term = v1 * (w_a[a2] * xi[a2 * n]) * c_L
                    if i == j:
                        acc_n += term
                    else:
                        acc_n += 2.0 * term
            total_tau_W += acc_n / phi[n]

        ratio = (2.0 * M1 - total_tau_W) / M1
        print(f"  k = {k:4.2f} | EXACT M_CRT(R) / M_1(R) = {ratio:+.8f}  (total_tau_W/M1 = {total_tau_W/M1:.8f})")

if __name__ == "__main__":
    for R in [100, 300, 800, 2000]:
        exact_crt_ratio(R, [1.0, 1.6, 1.85, 2.0])

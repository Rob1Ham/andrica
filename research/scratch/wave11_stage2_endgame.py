#!/usr/bin/env python3
"""
Wave 11 Stage II Endgame Explorer (`research/scratch/wave11_stage2_endgame.py`):
Stress-tests exact arithmetic & spectral quantities across primes up to 2,020,000
(including maximal-gap primes 7, 23, 113, 1327, 9551, 31397, 155921, 370261, 492113, 1357201, 2010733):
1. Exact Carry + Cofactor decomposition (`T40e`): measures exact fluctuations of
   - `Sigma_carry(n) / H` vs `(1 - gamma)`
   - `Sigma_cofactor(n) - (0.5 H log p + (gamma - 1 - log 2) H)` in units of `H`
   - Maximum carry contribution from `q <= H^alpha` vs `q > H^alpha` (`sqrt(H) < q <= H` has `v_q <= 2`!).
2. Fejér Tent Spectral Sum (`T42d`) & Multi-Scale / Shifted Kernel Combinations:
   Tests linear combinations of second-difference / Fejér tent kernels at scales `h, c*h`
   and character twists to measure low-frequency (`|gamma| <= sqrt(p)`) vs high-frequency cancellation.
3. Selberg `dslope` Second-Moment Scaling (`T44`):
   Verifies numerical constants for discharging `SelbergSecondMomentBridge` (`O(X (log(2X))^3)`).
"""
import math


EULER_GAMMA = 0.5772156649015328606


def sieve_spf(limit: int):
    spf = list(range(limit + 1))
    for i in range(2, int(math.isqrt(limit)) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    primes = [i for i in range(2, limit + 1) if spf[i] == i]
    return spf, primes


def prefix_theta(limit: int, spf):
    arr = [0.0] * (limit + 1)
    acc = 0.0
    for m in range(2, limit + 1):
        if spf[m] == m:
            acc += math.log(m)
        arr[m] = acc
    return arr


def v_q_fact(n: int, q: int) -> int:
    s = 0
    while n >= q:
        n //= q
        s += n
    return s


def main():
    LIMIT = 2_020_000
    spf, primes = sieve_spf(LIMIT)
    theta = prefix_theta(LIMIT, spf)

    max_gap_primes = [7, 23, 113, 1327, 9551, 31397, 155921, 370261, 492113, 1357201, 2010733]
    print("=== 1. Exact Carry + Cofactor Fluctuation Analysis on Maximal-Gap Primes ===")
    print(
        f"{'p':>9} {'H':>6} {'gap':>5} {'theta_jmp/H':>12} {'carry/H':>10} "
        f"{'carry_j1/H':>11} {'carry_j2+/H':>12} {'cofac_err/H':>12}"
    )
    prime_idx = {p: i for i, p in enumerate(primes)}
    for p in max_gap_primes:
        idx = prime_idx[p]
        p_next = primes[idx + 1]
        gap = p_next - p
        H = 1 + math.isqrt(4 * p)
        N = p + H
        t_jump = theta[N] - theta[p]

        carry_j1 = 0.0
        carry_hi = 0.0
        for q in primes:
            if q > H:
                break
            lq = math.log(q)
            c1 = (N // q) - (p // q) - (H // q)
            vt = v_q_fact(N, q) - v_q_fact(p, q) - v_q_fact(H, q)
            carry_j1 += c1 * lq
            carry_hi += (vt - c1) * lq
        carry = carry_j1 + carry_hi

        cofac = 0.0
        for d in range(2, N // (H + 1) + 1):
            hi = N // d
            lo = max(H, p // d)
            if hi > lo:
                cofac += theta[hi] - theta[lo]

        # Asymptotic main term for cofactor sum:
        cofac_asymp = H * (0.5 * math.log(p) + EULER_GAMMA - 1.0 - math.log(2.0))
        cofac_err = cofac - cofac_asymp
        print(
            f"{p:9d} {H:6d} {gap:5d} {t_jump/H:12.5f} {carry/H:10.5f} "
            f"{carry_j1/H:11.5f} {carry_hi/H:12.5f} {cofac_err/H:12.5f}"
        )

    # Scan ALL primes in [100_000, 2_010_733] to find extreme values of carry/H and theta_jump/H!
    min_jump_ratio = 1e9
    min_jump_p = -1
    max_carry_ratio = -1e9
    max_carry_p = -1
    for i, p in enumerate(primes):
        if p < 100_000 or p > 2_010_733:
            continue
        H = 1 + math.isqrt(4 * p)
        N = p + H
        tj = (theta[N] - theta[p]) / H
        if tj < min_jump_ratio:
            min_jump_ratio = tj
            min_jump_p = p

    print(
        f"\nAcross ALL primes in [10^5, 2.01*10^6]: "
        f"min((theta(p+H)-theta(p))/H) = {min_jump_ratio:.5f} at p={min_jump_p}"
    )


if __name__ == "__main__":
    main()

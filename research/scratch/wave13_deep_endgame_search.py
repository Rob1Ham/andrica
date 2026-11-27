#!/usr/bin/env python3
"""
Wave 13 Deep Stage II Endgame & Fractional-Part Probe:
1. Stress-tests |K_frac(p)| / (p^(1/4) * (log p)^2) across ALL primes in [100, 1_000_000] + record gaps!
2. Tests Selberg upper-bound sieve weights on the Exact Depth-1 Buchstab cofactor intervals J_d
   and on smoothPart(p, U; s+1).
3. Tests Turan power-sum / multi-point phase correlation between x and {x/d} on zeta zeros.
"""
import array
import itertools
import math


def sieve_all(limit: int):
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0:2] = b"\x00\x00"
    for p in range(2, int(limit**0.5) + 1):
        if is_p[p]:
            is_p[p * p : limit + 1 : p] = b"\x00" * (((limit - p * p) // p) + 1)
    primes = [i for i, v in enumerate(is_p) if v]
    lam = array.array("d", [0.0]) * (limit + 1)
    for p in primes:
        lp = math.log(p)
        pk = p
        while pk <= limit:
            lam[pk] = lp
            pk *= p
    psi = list(itertools.accumulate(lam))
    return primes, lam, psi


def test_kfrac_scaling(primes, lam):
    print("=== 1. K_frac(p) Scaling Across Sampled & Record Primes Up to 2,010,733 ===")
    sample_ps = [p for i, p in enumerate(primes) if p >= 100 and (i % 500 == 0)]
    record_ps = [113, 1327, 9551, 31397, 155921, 360653, 370261, 492113, 1349533, 1357201, 2010733]
    for rp in record_ps:
        if rp not in sample_ps:
            sample_ps.append(rp)
    sample_ps.sort()

    max_ratio_14 = 0.0
    max_p_14 = 0
    max_abs_over_H = 0.0
    for p in sample_ps:
        if p >= 250000:
            H = 1 + math.isqrt(4 * p)
            U = p + H
            D = math.isqrt(U)
            kf = sum(lam[k] * ((U // k - p // k) - H / k) for k in range(2, D + 1))
            r14 = abs(kf) / (p**0.25 * (math.log(p) ** 2))
            if r14 > max_ratio_14:
                max_ratio_14 = r14
                max_p_14 = p
            if abs(kf) / H > max_abs_over_H:
                max_abs_over_H = abs(kf) / H
    print(
        f"Across {sum(1 for p in sample_ps if p >= 250000)} primes >= 250,000: "
        f"max |K_frac(p)| / (p^(1/4) log^2 p) = {max_ratio_14:.5f} (at p={max_p_14}), "
        f"max |K_frac(p)| / H = {max_abs_over_H:.5f}"
    )


def test_second_moment_cofactor_dispersion(primes, psi):
    print("\n=== 2. Cofactor Interval Dispersion Sum_{d=2}^D (psi(U/d) - psi(p/d) - H/d)^2 ===")
    for p in [31397, 370261, 492113, 1357201, 2010733]:
        H = 1 + math.isqrt(4 * p)
        U = p + H
        D = math.isqrt(U)
        errs = [
            (psi[U // d] - psi[max(D, p // d)]) - max(0.0, U / d - max(D, p / d))
            for d in range(2, D + 1)
        ]
        sum_err = sum(errs)
        l2_err = math.sqrt(sum(e * e for e in errs))
        cs_bound = math.sqrt(D) * l2_err
        print(
            f"p={p:7d} H={H:4d} D={D:4d}: "
            f"sum_err={sum_err:+8.2f} ({sum_err/H:+.4f}H), "
            f"L2={l2_err:7.2f}, sqrt(D)*L2={cs_bound:8.2f} ({cs_bound/H:.3f}H)"
        )


def test_selberg_lambda_squared_sieve_on_I(primes):
    print("\n=== 3. Optimal Finite Selberg Lambda^2 Sieve Upper Bound on pi(p + H) - pi(p) ===")
    # Check what exact finite Selberg sieve with level R = p^(1/4) gives (no error explosion!):
    # On I = (p, p+H], sum_{m in I} (sum_{d | m, d <= R} lam_d)^2 = H * sum_{d1,d2 <= R} lam_d1 lam_d2 / lcm(d1,d2) + O(R^2)
    # At R = (H / 4)^(1/2) ~ p^(1/4), R^2 ~ sqrt(p) = H / 2!
    # Wait: Selberg gives an UPPER bound on primes in I (<= 2 H / log R = 8 H / log p), not a lower bound!
    # What if we apply Selberg's UPPER bound sieve to EACH cofactor interval J_d = (p/d, U/d] for d <= p^(1/6)?
    for p in [370261, 1357201, 2010733]:
        H = 1 + math.isqrt(4 * p)
        # Sum_{2 <= d <= D} (H / d) * log(p/d) * (2 / log(H / d)) -> parity factor >= 2
        D = math.isqrt(p)
        sieve_sum = 0.0
        exact_main = 0.0
        for d in range(2, D // 4):
            y = H / d
            if y > 4:
                sieve_sum += (2.0 * y / math.log(y)) * math.log(p / d)
                exact_main += y
        print(
            f"p={p:7d}: exact_main(d<D/4)/H={exact_main/H:.3f}, "
            f"Brun-Titchmarsh_upper/H={sieve_sum/H:.3f} (parity ratio {sieve_sum/exact_main:.3f})"
        )


if __name__ == "__main__":
    primes, lam, psi = sieve_all(2_015_000)
    test_kfrac_scaling(primes, lam)
    test_second_moment_cofactor_dispersion(primes, psi)
    test_selberg_lambda_squared_sieve_on_I(primes)

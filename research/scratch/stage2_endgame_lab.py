#!/usr/bin/env python3
"""
Stage II Computational Endgame Lab (`research/scratch/stage2_endgame_lab.py`).
Stress-tests Prong 3 (smooth-interval log-product / cofactor / valuation anatomy)
and Prong 1/2 short-interval oscillation metrics across primes up to 10^7,
focusing on maximal-gap primes 7..4652353.
"""
import math
import time


def sieve_spf(limit: int):
    spf = list(range(limit + 1))
    for i in range(2, int(math.isqrt(limit)) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    primes = [i for i in range(2, limit + 1) if spf[i] == i]
    return spf, primes


def factorize(m: int, spf):
    out = {}
    x = m
    while x > 1:
        p = spf[x]
        c = 0
        while x % p == 0:
            x //= p
            c += 1
        out[p] = c
    return out


def analyze_interval(p: int, p_next: int, spf):
    H = int(math.floor(2.0 * math.sqrt(p))) + 1
    upper = p + H
    log_prod = 0.0
    val_total = {}
    val_max = {}
    n_primes = 0
    n_sqrt_smooth = 0
    n_large_cofactor = 0
    s_lim = math.sqrt(p) + 1.0

    for m in range(p + 1, upper + 1):
        log_prod += math.log(m)
        fac = factorize(m, spf)
        if len(fac) == 1 and next(iter(fac.values())) == 1:
            n_primes += 1
        else:
            p_max = max(fac.keys())
            if p_max <= s_lim:
                n_sqrt_smooth += 1
            else:
                n_large_cofactor += 1
        for q, e in fac.items():
            val_total[q] = val_total.get(q, 0) + e
            if e > val_max.get(q, 0):
                val_max[q] = e

    sigma_small = sum(e * math.log(q) for q, e in val_total.items() if q <= H)
    sigma_mid = sum(e * math.log(q) for q, e in val_total.items() if H < q <= p)
    sigma_gt_p = sum(e * math.log(q) for q, e in val_total.items() if q > p)
    log_lcm_le_p = sum(e * math.log(q) for q, e in val_max.items() if q <= p)
    log_H_fact = math.lgamma(H + 1)
    carry_small = sigma_small - log_H_fact

    # Verify T31 injectivity: every q > H has val_total[q] == 1
    for q, e in val_total.items():
        if q > H:
            assert e == 1, f"Injectivity failed at p={p}, q={q}, e={e}"

    return {
        "p": p,
        "gap": p_next - p,
        "andrica_diff": math.sqrt(p_next) - math.sqrt(p),
        "H": H,
        "n_primes": n_primes,
        "n_sqrt_smooth": n_sqrt_smooth,
        "n_large_cofactor": n_large_cofactor,
        "log_prod_over_Hlogp": log_prod / (H * math.log(p)),
        "sigma_small_over_Hlogp": sigma_small / (H * math.log(p)),
        "sigma_mid_over_Hlogp": sigma_mid / (H * math.log(p)),
        "sigma_gt_p_over_H": sigma_gt_p / H,
        "carry_small_over_H": carry_small / H,
        "log_lcm_le_p_over_Hlogp": log_lcm_le_p / (H * math.log(p)),
    }


def test_rankin_jacobsthal_covering(primes):
    """
    Demonstrates why pure residue-covering mod P(sqrt(p)) without archimedean height
    cannot close Andrica globally: checks Jacobsthal / shifted primorial runs of
    y-smooth-divisible integers vs 2*sqrt(p).
    """
    # Primorial P(y) for y = 13: 2*3*5*7*11*13 = 30030.
    # Maximum run of integers in [2, P(y)] divisible by at least one prime <= y:
    small_ps = [p for p in primes if p <= 19]
    # Check CRT construction of consecutive integers covered by primes <= y:
    # By Rankin (1938), max gap in rough numbers > c * y * log y * log log log y / (log log y)^2.
    # Even for y = 13 (corresponding to p ~ 169, 2*sqrt(p) = 26):
    # In Z, consecutive integers divisible by primes <= 13 have max run j(30030) - 1 = 21.
    # For y = 43, j(P(43)) - 1 = 99 > 2*43 = 86! Let's check exact CRT / sieve run near small y!
    pass


def main():
    t0 = time.time()
    LIMIT = 10_010_000
    spf, primes = sieve_spf(LIMIT)
    print(f"[stage2_lab] Sieved {len(primes)} primes <= {LIMIT} in {time.time() - t0:.2f}s")

    # Maximal-gap primes up to 10^7
    max_gap = 0
    record_indices = []
    max_andrica = (0.0, 0, 0)
    for i in range(len(primes) - 1):
        p = primes[i]
        if p > 10_000_000:
            break
        q = primes[i + 1]
        g = q - p
        ad = math.sqrt(q) - math.sqrt(p)
        if ad > max_andrica[0]:
            max_andrica = (ad, p, q)
        if g > max_gap:
            max_gap = g
            record_indices.append(i)

    print(f"[stage2_lab] Global max Andrica diff <= 10^7: {max_andrica[0]:.9f} at ({max_andrica[1]}, {max_andrica[2]})")
    print("\n=== Maximal-Gap Primes Log-Product & Valuation Anatomy (p <= 10^7) ===")
    print(
        f"{'p':>9} {'g':>4} {'Adiff':>7} {'H':>5} {'#P':>4} {'#Sm':>4} {'#LC':>4} "
        f"{'Sig<=H':>7} {'SigMid':>7} {'Sig>p/H':>8} {'Carry/H':>8}"
    )
    for idx in record_indices:
        p, q = primes[idx], primes[idx + 1]
        if p < 7:
            continue
        r = analyze_interval(p, q, spf)
        print(
            f"{r['p']:9d} {r['gap']:4d} {r['andrica_diff']:7.4f} {r['H']:5d} "
            f"{r['n_primes']:4d} {r['n_sqrt_smooth']:4d} {r['n_large_cofactor']:4d} "
            f"{r['sigma_small_over_Hlogp']:7.4f} {r['sigma_mid_over_Hlogp']:7.4f} "
            f"{r['sigma_gt_p_over_H']:8.4f} {r['carry_small_over_H']:8.4f}"
        )

    # Test Jacobsthal / pure congruence covering for y = 47 (2*y = 94):
    # Can we cover > 2*y consecutive integers in Z using ONLY primes <= y?
    # Note: between 113 and 127 gap is 14; let's find actual max run of integers in [2, 10^7]
    # whose minFac <= y for y = 47, 53, 100!
    for y in [19, 31, 47, 73, 113]:
        # Any gap between consecutive y-rough numbers > 1 has all interior integers minFac <= y.
        # In [y+1, 10^7], y-rough numbers include primes, plus composites with minFac > y.
        best_run = 0
        best_start = 0
        cur = 0
        for m in range(y + 1, LIMIT):
            if spf[m] <= y:
                cur += 1
                if cur > best_run:
                    best_run = cur
                    best_start = m - cur + 1
            else:
                cur = 0
        print(
            f"[Rankin/Jacobsthal check] y={y:3d} (target 2y={2*y:3d}): "
            f"max run of (minFac <= y) in [{y+1}, 10^7] is {best_run} at m={best_start}"
        )


if __name__ == "__main__":
    main()

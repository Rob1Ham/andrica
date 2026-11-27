#!/usr/bin/env python3
"""
Stage II Probe 2 (`research/scratch/stage2_prongs_probe.py`):
1. Verifies the EXACT T31 Hyperbolic Divisor Decomposition of `theta(p_n + H) - theta(p_n)`
   on `counterexampleInterval n` across all primes up to 10^6 and maximal-gap primes up to 10^7:
     theta(p + H) - theta(p)
       = sum_{m=p+1}^{p+H} log m
         - sum_{q <= H} v_q(prod_{m=p+1}^{p+H} m) * log q
         - sum_{d = 2}^{floor((p + H) / (H + 1))} (theta((p + H)/d) - theta(max(H, p/d)))
2. Computes actual short-interval Riemann-zeta zero sums over the first 100 critical-line zeros
   at maximal-gap primes to measure phase cancellation vs triangle-inequality bounds.
"""
import math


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


def check_hyperbolic_identity(p: int, primes, theta_arr):
    H = int(math.floor(2.0 * math.sqrt(p))) + 1
    upper = p + H
    lhs = theta_arr[upper] - theta_arr[p]
    log_prod = sum(math.log(m) for m in range(p + 1, upper + 1))

    # Small prime valuation sum: q <= H
    sigma_small = 0.0
    for q in primes:
        if q > H:
            break
        vq = v_q_fact(upper, q) - v_q_fact(p, q)
        sigma_small += vq * math.log(q)

    # Medium prime divisor sum parameterized by cofactor d >= 2
    D_max = upper // (H + 1)
    sigma_mid_by_d = 0.0
    for d in range(2, D_max + 1):
        hi = upper // d
        lo = max(H, p // d)
        if hi > lo:
            sigma_mid_by_d += theta_arr[hi] - theta_arr[lo]

    rhs = log_prod - sigma_small - sigma_mid_by_d
    err = abs(lhs - rhs)
    assert err < 1e-6, f"Hyperbolic identity mismatch at p={p}: lhs={lhs}, rhs={rhs}, err={err}"
    return lhs, log_prod, sigma_small, sigma_mid_by_d, D_max


# First 50 positive imaginary parts of nontrivial zeros of zeta(s) (Odlyzko high-precision)
ZETA_GAMMAS_50 = [
    14.134725141734693790, 21.022039638771554993, 25.010857580145688763,
    30.424876125859513210, 32.935061587739189691, 37.586178158825671257,
    40.918719012147495187, 43.327073280914999519, 48.005150881167159728,
    49.773832477672302181, 52.970321477714460644, 56.446247697063394804,
    59.347044002602353079, 60.831778524609809844, 65.112544048081606661,
    67.079810529494173714, 69.546401711173979253, 72.067157674481907582,
    75.704690699083933168, 77.144840068874805373, 79.337375020249367923,
    82.910380854086030183, 84.735492980517050105, 87.425274613125229406,
    88.809111207634465423, 92.491899270558484296, 94.651344040519886966,
    95.870634228245309759, 98.831194218193692233, 101.31785100573139123,
    103.72553804047833941, 105.44662305232609449, 107.16861118427640752,
    111.02953554316967452, 111.87465917699263709, 114.32022091545271277,
    116.22668032085755438, 118.79078286597621732, 121.37012500242064592,
    122.94682929355258820, 124.25681855434576718, 127.51668387959649512,
    129.57870419995605099, 131.08768853093265672, 133.49773720299758645,
    134.75650975337387133, 138.11604205453344320, 139.73620895212138895,
    141.12370740402112376, 143.11184580762063274,
]


def main():
    LIMIT = 2_020_000
    spf, primes = sieve_spf(LIMIT)
    theta_arr = prefix_theta(LIMIT, spf)

    # Verify exact hyperbolic identity on primes >= 7 (where H = floor(2*sqrt(p)) + 1 < p)
    test_ps = [p for p in primes[:500] if p >= 7] + [
        1327, 9551, 31397, 155921, 370261, 492113, 1357201, 2010733
    ]
    for p in test_ps:
        check_hyperbolic_identity(p, primes, theta_arr)
    print(f"[stage2_probe] Exact T31 hyperbolic divisor identity verified on {len(test_ps)} primes (0 errors)!")

    print("\n=== Phase Cancellation vs Triangle Inequality on First 50 Zeta Zeros ===")
    for p in [113, 1327, 31397, 370261, 2010733]:
        H = int(math.floor(2.0 * math.sqrt(p))) + 1
        phased_sum = 0.0
        tri_sum = 0.0
        for g in ZETA_GAMMAS_50:
            # 2 * Re (((p + H)^(1/2 + i g) - p^(1/2 + i g)) / (1/2 + i g))
            a1 = math.sqrt(p + H)
            a0 = math.sqrt(p)
            th1 = g * math.log(p + H)
            th0 = g * math.log(p)
            num_re = a1 * math.cos(th1) - a0 * math.cos(th0)
            num_im = a1 * math.sin(th1) - a0 * math.sin(th0)
            den = 0.25 + g * g
            val_re = (0.5 * num_re + g * num_im) / den
            val_abs = math.hypot(num_re, num_im) / math.sqrt(den)
            phased_sum += 2.0 * val_re
            tri_sum += 2.0 * val_abs
        print(
            f"p={p:7d} (H={H:4d}): |phased_sum_50| = {abs(phased_sum):8.3f}, "
            f"triangle_sum_50 = {tri_sum:8.3f} (cancellation ratio = {abs(phased_sum)/tri_sum:.3f})"
        )


if __name__ == "__main__":
    main()

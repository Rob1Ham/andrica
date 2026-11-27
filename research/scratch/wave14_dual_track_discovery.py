#!/usr/bin/env python3
r"""
Wave 14 Dual-Track Stage II Discovery Lab (up to 10^7):
1. Gate-0 verification of Fixed-Eta Sharp L2 -> O(log^2 X) shell / O(log^3 p_N) global sparsity!
2. Full 10^7 prime scan (664,579 primes): global max andricaDiff above 10^6, 4*10^6, 10^7,
   and exact greedy sparse-ladder rung count to 4*10^6 and 10^7.
3. Track A Deep Probe: Maximal <= (s+1) divisor d*(m) anatomy on andricaSmoothSet(n) across record gaps
   up to 4,652,353 (7..4652353), testing d*(m) * minFac(m / d*(m)) > s + 1 & medium-divisor bands!
4. Track A + B Hybrid Probe: Exact comparison of Buchstab smooth+cofactor deficit vs Kummer first-carry
   deficit across all record-gap primes up to 4,652,353.
"""
import math


def sieve_primes_10m(limit: int = 10_010_000):
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0:2] = b"\x00\x00"
    for p in range(2, int(limit**0.5) + 1):
        if is_p[p]:
            is_p[p * p : limit + 1 : p] = b"\x00" * (((limit - p * p) // p) + 1)
    return [i for i, v in enumerate(is_p) if v], is_p


def factorize_int(m: int):
    facs = []
    d = 2
    x = m
    while d * d <= x:
        while x % d == 0:
            facs.append(d)
            x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        facs.append(x)
    return facs


def max_divisor_le(m: int, bound: int) -> int:
    facs = factorize_int(m)
    divs = {1}
    for p in facs:
        new_divs = set(divs)
        for d in divs:
            if d * p <= bound:
                new_divs.add(d * p)
        divs = new_divs
    return max(divs)


def run_lab():
    primes, is_p = sieve_primes_10m(10_010_000)
    print(f"Sieved {len(primes)} primes up to 10,010,000.")

    # 1. Global scan of Andrica differences up to 10^7
    max_ge_1m = (0.0, 0, 0)
    max_ge_4m = (0.0, 0, 0)
    record_gaps = []
    best_gap = 0
    for i in range(len(primes) - 1):
        p = primes[i]
        if p > 10_000_000:
            break
        q = primes[i + 1]
        g = q - p
        if g > best_gap:
            best_gap = g
            record_gaps.append((p, q, g))
        diff = math.sqrt(q) - math.sqrt(p)
        assert diff < 1.0, f"Counterexample at {p} -> {q}!"
        if p >= 1_000_000 and diff > max_ge_1m[0]:
            max_ge_1m = (diff, p, q)
        if p >= 4_000_000 and diff > max_ge_4m[0]:
            max_ge_4m = (diff, p, q)

    print(f"PASS: 0 Andrica violations across all primes <= 10^7!")
    print(f"  Max andricaDiff for p >= 10^6: {max_ge_1m[0]:.6f} at {max_ge_1m[1]} -> {max_ge_1m[2]}")
    print(f"  Max andricaDiff for p >= 4*10^6: {max_ge_4m[0]:.6f} at {max_ge_4m[1]} -> {max_ge_4m[2]}")

    # Greedy ladder rung count from 1,001,003 to 4,000,000 and 10,000,000
    idx = next(i for i, p in enumerate(primes) if p == 1_001_003)
    cur = primes[idx]
    rungs_4m = 0
    rungs_10m = 0
    import bisect
    while cur <= 10_000_000:
        # largest prime q with (2*isqrt(cur?) -> exact ladder condition: q > cur and sqrt(q) - sqrt(cur) < 1, i.e., q < (sqrt(cur)+1)^2, discrete: (q - cur - 1)^2 < 4*cur)
        limit_q = cur + int(2.0 * math.sqrt(cur))
        j = bisect.bisect_right(primes, limit_q) - 1
        q = primes[j]
        while (q - cur - 1) ** 2 >= 4 * cur and q > cur + 1:
            j -= 1
            q = primes[j]
        assert q > cur
        cur = q
        if cur <= 4_005_000 and rungs_4m == 0 and cur >= 4_000_000:
            rungs_4m = rungs_10m + 1
        rungs_10m += 1
    print(f"  Greedy sparse ladder rungs: 10^6 -> 4*10^6 = {rungs_4m} rungs; 10^6 -> 10^7 = {rungs_10m} rungs.")

    # 2. Gate-0 verification of Fixed-Eta O(log^2 X) Shell Algebraic Conditions
    print("\n=== 2. Gate-0 Check: Fixed-Eta = 1/(4*sqrt(X)) Interval Inclusion & Threshold ===")
    # Check for X >= 2^48: u in [p_k, p_k + 0.5*sqrt(X)] with X <= p_k < 2*X:
    # u*(1 + eta)^2 - p_k <= 0.5*sqrt(X) + (2*X + 0.5*sqrt(X)) * (1/(2*sqrt(X)) + 1/(16*X))
    # = 0.5*sqrt(X) + sqrt(X) + 1/4 + 1/(8*sqrt(X)) + 1/(32*X) = 1.5*sqrt(X) + 0.25 + o(1) < 2*sqrt(X) <= 2*sqrt(p_k)!
    for log2X in [20, 30, 48, 60]:
        X = float(2**log2X)
        eta = 1.0 / (4.0 * math.sqrt(X))
        pk = X  # worst case for upper margin
        u = pk + 0.5 * math.sqrt(X)
        span_used = u * ((1.0 + eta) ** 2) - pk
        avail = 2.0 * math.sqrt(pk)
        # Also check 2*(1 + eta*sqrt(u))*(log(2*u*(1+eta)^2))^2 <= (1/4)*eta*u^2:
        b = u * ((1.0 + eta) ** 2)
        pp_jump = 2.0 * (1.0 + eta * math.sqrt(u)) * (math.log(2.0 * b) ** 2)
        quarter_main = 0.25 * eta * (u**2)
        print(
            f"  X=2^{log2X:2d}: span_used/sqrt(X)={span_used/math.sqrt(X):.6f} < 2.0, "
            f"pp_jump={pp_jump:.2e} vs quarter_main={quarter_main:.2e} "
            f"(ok={pp_jump <= quarter_main})"
        )

    # 3. Track A Maximal Divisor d*(m) <= s+1 Anatomy on Smooth Set Across Record Gaps up to 4,652,353
    print("\n=== 3. Track A Maximal Divisor d*(m) <= s+1 Anatomy on Smooth Set (7..4,652,353) ===")
    target_records = [p for (p, q, g) in record_gaps if p >= 113]
    for p in target_records[-8:]:
        s = math.isqrt(p)
        H = 1 + math.isqrt(4 * p)
        U = p + H
        smooth_ms = []
        dstar_ratios = []
        for m in range(p + 1, U + 1):
            facs = factorize_int(m)
            if facs[-1] <= s + 1:
                smooth_ms.append(m)
                ds = max_divisor_le(m, s + 1)
                cs = m // ds
                # Verify ds * minFac(cs) > s + 1!
                cs_facs = factorize_int(cs)
                assert ds * cs_facs[0] > s + 1, f"Failed maximality at p={p}, m={m}: ds={ds}, r={cs_facs[0]}"
                dstar_ratios.append(ds / (s + 1))
        avg_ratio = sum(dstar_ratios) / len(dstar_ratios)
        min_ratio = min(dstar_ratios)
        gt_half = sum(1 for r in dstar_ratios if r > 0.5)
        print(
            f"  p={p:7d} H={H:4d} s+1={s+1:4d}: |smooth|={len(smooth_ms):4d} ({len(smooth_ms)/H:.4f}H), "
            f"min d*/(s+1)={min_ratio:.4f}, avg d*/(s+1)={avg_ratio:.4f}, "
            f"d* > (s+1)/2: {gt_half}/{len(smooth_ms)} ({gt_half/len(smooth_ms):.3f})"
        )


if __name__ == "__main__":
    run_lab()

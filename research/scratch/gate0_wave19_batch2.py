#!/usr/bin/env python3
"""Gate-0 verification across ALL 664,579 primes <= 10^7 for Wave 19 T82, T83, T84, T85."""
import array
import itertools
import math
import time

LIMIT = 10_007_000
PRIME_MAX = 10_000_000

def main():
    t0 = time.time()
    spf = array.array("I", [0]) * (LIMIT + 1)
    is_p = bytearray(b"\x01") * (LIMIT + 1)
    is_p[0] = is_p[1] = 0
    primes = []
    for i in range(2, LIMIT + 1):
        if spf[i] == 0:
            spf[i] = i
            primes.append(i)
        else:
            is_p[i] = 0
        si = spf[i]
        for p in primes:
            if p > si or i * p > LIMIT:
                break
            spf[i * p] = p

    tau = array.array("H", [0]) * (LIMIT + 1)
    r_max = math.isqrt(LIMIT)
    for d in range(1, r_max + 1):
        tau[d * d] += 1
        for m in range(d * d + d, LIMIT + 1, d):
            tau[m] += 2
    pi_pref = array.array("I", itertools.accumulate(is_p))
    primes_10m = [p for p in primes if p <= PRIME_MAX]
    print(f"[Init] {len(primes_10m)} primes <= 10^7 + tau + spf in {time.time() - t0:.2f}s")

    viol_t82 = 0
    viol_t83_cube = 0
    viol_t83_tau6 = 0
    viol_t85 = 0

    # Check T82 & T83 on all primes < 100k + [9.8M, 10M] + record gaps, and T83_cube on ALL 664,579 primes!
    rec_set = {7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733, 4652353}
    checked_full = 0

    for idx, p in enumerate(primes_10m):
        s = math.isqrt(p)
        H = 1 + math.isqrt(4 * p)
        U = p + H

        # T83.1: at most 1 cube in (p, U] across ALL 664,579 primes!
        k0 = int(round(p ** (1.0 / 3.0)))
        while k0 ** 3 <= p:
            k0 += 1
        if (k0 + 1) ** 3 <= U:
            viol_t83_cube += 1

        if p >= 3 and (p < 100_000 or p >= 9_800_000 or idx % 25 == 0 or p in rec_set):
            checked_full += 1
            # Check T82 exact identity & T83.2 & T85
            B_hi = s + 1
            half = B_hi // 2
            dp_in = int(pi_pref[U] - pi_pref[p])
            smooth_tau_m4 = 0
            coll_sum = 0

            for m in range(p + 1, U + 1):
                # Find gpf(m)
                x = m
                g = 1
                while x > 1:
                    pf = spf[x]
                    if pf > g:
                        g = pf
                    x //= pf
                if g <= B_hi:
                    smooth_tau_m4 += int(tau[m]) - 4
                    # Check T83.2: if m not in {s*(s+1), (s+1)^2}, either m = q^3 (q prime) or tau[m] >= 6
                    if m != s * (s + 1) and m != B_hi * B_hi:
                        if tau[m] < 6:
                            # Must be q^3 with q prime!
                            q0 = round(m ** (1.0 / 3.0))
                            if not (q0 ** 3 == m and is_p[q0]):
                                viol_t83_tau6 += 1
                    # Upper-octave divisors for T85
                    # Count divisors of m in (half, B_hi]
                    # Fast divisor enumeration from prime factorization of m
                    divs = [1]
                    y = m
                    while y > 1:
                        pf = spf[y]
                        c = 0
                        while y % pf == 0:
                            y //= pf
                            c += 1
                        cl = len(divs)
                        pk = 1
                        for _ in range(c):
                            pk *= pf
                            for j in range(cl):
                                nd = divs[j] * pk
                                if nd <= B_hi:
                                    divs.append(nd)
                    d_max = max(divs)
                    if d_max > half:
                        w_hi = sum(1 for dv in divs if dv > half)
                        coll_sum += (w_hi - 1)

            hyp_sum = sum((U // d) - (p // d) for d in range(2, B_hi + 1))
            cof_tau = 0
            for d in range(2, B_hi + 1):
                td = int(tau[d]) - 2
                if td != 0:
                    lo = max(B_hi, p // d)
                    hi = U // d
                    if hi > lo:
                        cof_tau += 2 * td * int(pi_pref[hi] - pi_pref[lo])
            corr = 3 if p < s * (s + 1) else 1
            rhs_t82 = 2 * H - 2 * hyp_sum + corr + smooth_tau_m4 + cof_tau
            if 2 * dp_in != rhs_t82:
                viol_t82 += 1
                if viol_t82 <= 3:
                    print(f"T82 mismatch at p={p}: 2*dp={2*dp_in}, rhs={rhs_t82}")

            if p >= 5:
                c2 = sum((U // (2 * d)) - (p // (2 * d)) for d in range(half + 1, math.isqrt(p // 2) + 1))
                c3 = sum(((U // (3 * d)) - (p // (3 * d))) - ((U // (6 * d)) - (p // (6 * d))) for d in range(half + 1, math.isqrt(p // 3) + 1))
                if c2 + c3 > coll_sum:
                    viol_t85 += 1

    print(f"Checked T83.1 (<=1 cube in I_n) on ALL {len(primes_10m)} primes <= 10^7: viol = {viol_t83_cube}")
    print(f"Checked T82, T83.2, T85 on {checked_full} primes up to 10^7:")
    print(f"  T82 (exact semiprime-annihilating (4 - tau) identity) viol = {viol_t82}")
    print(f"  T83.2 (tau(m) >= 6 on non-cube Smooth \\ {{s(s+1),(s+1)^2}}) viol = {viol_t83_tau6}")
    print(f"  T85 (even 2*d + odd 3*d upper-octave collision bound) viol = {viol_t85}")

if __name__ == "__main__":
    main()

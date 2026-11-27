#!/usr/bin/env python3
"""Gate-0 verification across ALL 664,579 primes <= 10^7 for Wave 19 candidate theorems."""
import array
import itertools
import math
import time

LIMIT = 10_007_000
PRIME_MAX = 10_000_000

def main():
    t0 = time.time()
    is_p = bytearray(b"\x01") * (LIMIT + 1)
    is_p[0] = is_p[1] = 0
    is_p[4::2] = bytes((LIMIT - 4) // 2 + 1)
    sqf = bytearray(b"\x01") * (LIMIT + 1)
    sqf[0] = 0
    r = math.isqrt(LIMIT)
    for d in range(2, r + 1):
        if is_p[d]:
            if d > 2:
                is_p[d * d :: 2 * d] = bytes((LIMIT - d * d) // (2 * d) + 1)
            d2 = d * d
            sqf[d2::d2] = bytes((LIMIT - d2) // d2 + 1)
    primes = [2] + [p for p in range(3, PRIME_MAX + 1, 2) if is_p[p]]
    sqf_pref = array.array("I", itertools.accumulate(sqf))
    print(f"[Init] {len(primes)} primes <= 10^7 + sqf_pref in {time.time() - t0:.2f}s")

    six_pi2 = 6.0 / (math.pi * math.pi)

    viol_t80_pos = 0
    viol_t81_elem = 0
    viol_t81_rpow5 = 0
    viol_t81_rpow6 = 0
    max_c_rpow = (0.0, 0)

    for p in primes:
        s = math.isqrt(p)
        H = 1 + math.isqrt(4 * p)
        U = p + H

        # T80 check: for all d in ((s+1)//2, isqrt(p//2)], 2*d < H so U//(2d) - p//(2d) >= 1
        d_lo = (s + 1) // 2 + 1
        d_hi = math.isqrt(p // 2)
        if d_lo <= d_hi:
            # Worst case is largest d = d_hi: check U // (2*d_hi) - p // (2*d_hi) >= 1
            if (U // (2 * d_hi)) - (p // (2 * d_hi)) < 1:
                viol_t80_pos += 1

        if p >= 7:
            q_in = sqf_pref[U] - sqf_pref[p]
            err = abs(q_in - six_pi2 * H)
            # Cube bracket B^3 <= 2*p < (B+1)^3
            B = int(round((2 * p) ** (1.0 / 3.0)))
            while (B + 1) ** 3 <= 2 * p:
                B += 1
            while B ** 3 > 2 * p:
                B -= 1
            bnd_elem = B + (H / B) + (U // ((B + 1) ** 2)) + 1.0
            if err > bnd_elem + 1e-9:
                viol_t81_elem += 1
            p13 = p ** (1.0 / 3.0)
            c = err / p13
            if c > max_c_rpow[0]:
                max_c_rpow = (c, p)
            if err > 5.0 * p13:
                viol_t81_rpow5 += 1
            if err > 6.0 * p13:
                viol_t81_rpow6 += 1

    print(f"T80 (1 <= U//(2d) - p//(2d) on D2, all 664,579 primes): viol = {viol_t80_pos}")
    print(f"T81 elementary bound (all 664,576 primes >= 7): viol = {viol_t81_elem}")
    print(f"T81 |Q(I_n) - (6/pi^2)H| / p^(1/3) max = {max_c_rpow[0]:.5f} at p = {max_c_rpow[1]}")
    print(f"T81 <= 5 * p^(1/3) viol = {viol_t81_rpow5}, <= 6 * p^(1/3) viol = {viol_t81_rpow6}")

if __name__ == "__main__":
    main()

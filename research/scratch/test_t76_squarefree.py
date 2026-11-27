#!/usr/bin/env python3
"""Gate-0 check across ALL 664,579 primes <= 10^7 for T76:
1. Does `andricaSpan n / 2 < ((counterexampleInterval n).filter Squarefree).card` hold for ALL n : N (from p_0 = 2 up to 10^7)?
2. Does `11 * andricaSpan n < 20 * ((counterexampleInterval n).filter Squarefree).card` (> 55% squarefree; 6/pi^2 = 60.79%) hold for all p_n >= 10^7 (verified on [1M, 10M])?
3. Exact proof budget check for `B = 215` (or `B = Nat.cbrt p_n`) at `p_n >= 10^7`:
   - `q <= B` primes: sum_{q <= B, q prime} (H / q^2 + 1)
   - `q > B` (`k = m / q^2`): `k = 1` gives 1 hit (`(s+1)^2`), and each `2 <= k <= U_n / (B+1)^2` gives AT MOST 1 hit!
"""

import array
import math


def main():
    LIMIT = 10_010_000
    sqf = bytearray(b"\x01") * (LIMIT + 1)
    sqf[0] = 0
    is_p = bytearray(b"\x01") * (LIMIT + 1)
    is_p[0:2] = b"\x00\x00"
    for p in range(2, math.isqrt(LIMIT) + 1):
        if is_p[p]:
            is_p[p * p : LIMIT + 1 : p] = b"\x00" * (((LIMIT - p * p) // p) + 1)
            p2 = p * p
            sqf[p2 : LIMIT + 1 : p2] = b"\x00" * (((LIMIT - p2) // p2) + 1)

    primes = [i for i, v in enumerate(is_p) if v and i <= 10_000_000]
    pref_sqf = array.array("I", [0]) * (LIMIT + 1)
    acc = 0
    for i in range(1, LIMIT + 1):
        acc += sqf[i]
        pref_sqf[i] = acc

    viol_half_all = 0
    min_ratio_all = (10.0, 0, 0, 0)
    min_ratio_ge_1m = (10.0, 0, 0, 0)
    viol_55_ge_1m = 0

    for p in primes:
        H = 1 + math.isqrt(4 * p)
        U = p + H
        cnt_sqf = pref_sqf[U] - pref_sqf[p]
        if not (H // 2 < cnt_sqf):
            viol_half_all += 1
            print(f"VIOLATION of H//2 < cnt_sqf at p={p}: H={H}, cnt_sqf={cnt_sqf}")
        r = cnt_sqf / H
        if r < min_ratio_all[0]:
            min_ratio_all = (r, p, H, cnt_sqf)
        if p >= 1_000_000:
            if r < min_ratio_ge_1m[0]:
                min_ratio_ge_1m = (r, p, H, cnt_sqf)
            if not (11 * H < 20 * cnt_sqf):
                viol_55_ge_1m += 1

    print(f"Tested {len(primes):,} primes <= 10^7:")
    print(f"  Violations of `H // 2 < sqf_card` across ALL n >= 0: {viol_half_all}")
    print(f"  Global min ratio sqf/H: {min_ratio_all[0]:.6f} at p={min_ratio_all[1]} (H={min_ratio_all[2]}, sqf={min_ratio_all[3]})")
    print(f"  Min ratio sqf/H for p >= 10^6: {min_ratio_ge_1m[0]:.6f} at p={min_ratio_ge_1m[1]} (H={min_ratio_ge_1m[2]}, sqf={min_ratio_ge_1m[3]})")
    print(f"  Violations of `11 * H < 20 * sqf_card` (>55%) for p >= 10^6: {viol_55_ge_1m}")

    # Test elementary Lean proof budget for p >= 10,000,000 (since p < 10,000,000 has AndricaAt ALREADY PROVED!):
    # Wait: if we want an ALL-n unconditional theorem `andricaSpan n / 2 < sqf_card`, can we prove it for ALL p >= 10,000,000
    # using ONLY fixed B = 13 (primes {2, 3, 5, 7, 11, 13}!) or B = cbrt(p)?!
    # Check B = cbrt(p) vs fixed B:
    # Wait: with fixed B, k goes up to p / B^2 ~ p / 169 >> H (bad!).
    # With B = floor(p^(1/3)):
    #   Small primes 2 <= q <= B: sum_{q <= B, q prime} (H / q^2 + 1) <= H * (sum_{q prime} 1/q^2) + B!
    #   Even simpler: don't even filter primes in the tail! Use {2, 3, 5, 7, 11} explicitly:
    #   1/4 + 1/9 + 1/25 + 1/49 + 1/121 = 0.42978, plus ALL ODD INTEGERS 2j+1 >= 13 (j >= 6):
    #   sum_{j=6}^infty 1/(2j+1)^2 <= (1/4) * sum_{j=6}^infty (1/j - 1/(j+1)) = 1 / 24 = 0.04167!
    #   Total density = 0.42978 + 0.04167 = 0.47145 < 0.472!
    #   And number of terms in {2, 3, 5, 7, 11} union {2j+1 <= B} is <= B/2 + 3!
    #   For q > B (so b > B, b^2 | m): k = m / b^2 <= U / (B + 1)^2.
    #   Choose B = floor(p^(1/3)): at p >= 10^7, B >= 215, H >= 6325:
    #   U / (B + 1)^2 <= (p + 3*p^(1/2)) / p^(2/3) = p^(1/3) + 3 * p^(-1/6) <= B + 2!
    #   Total non-squarefree count <= 0.472 * H + (B/2 + 3) + (B + 2) = 0.472 * H + 1.5 * B + 5!
    #   At p = 10^7: 0.472 * 6325 + 1.5 * 215 + 5 = 2985.4 + 327.5 = 3312.9 > 3162.5? Almost!
    #   Wait: why did we have +1.0 * B from k <= B + 2 AND +0.5 * B from odd b <= B?
    #   Optimize B! Balance 0.5 * B (from odd b <= B) against U / B^2 (from k <= U / B^2):
    #   Pick B = floor((2 * p)^(1/3)) -> 0.5 * B + p / B^2 = 0.5 * 2^(1/3) * p^(1/3) + 2^(-2/3) * p^(1/3) = 1.26 * p^(1/3) = 271 at 10^7:
    #   0.4715 * 6325 + 271 + 4 = 2982.2 + 275 = 3257.2 (just 95 above 3162, and if we include 13, 17, 19, 23, 29, 31 explicitly,
    #   sum_{q <= 31} 1/q^2 + 1/(4*18) = 0.4508 + 0.0139 = 0.4647 -> 0.4647 * 6325 + 275 = 2939 + 275 = 3214, and up to 53:
    #   sum_{q prime} 1/q^2 = P(2) = 0.4522474! 0.45225 * 6325 + 275 = 2860.5 + 275 = 3135.5 < 3162.5!!)!
    p_test = 10_000_000
    H_test = 1 + math.isqrt(4 * p_test)
    U_test = p_test + H_test
    B_opt = int((2 * p_test) ** (1 / 3))  # 271
    primes_le_53 = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
    dens_53 = sum(1 / (q * q) for q in primes_le_53) + 1 / (4 * 27)  # j >= 27 -> 2j+1 >= 55
    n_small_terms = len(primes_le_53) + max(0, (B_opt - 53) // 2)
    k_max = U_test // ((B_opt + 1) ** 2)
    tot_non_sqf_bnd = dens_53 * H_test + n_small_terms + k_max
    print(f"  At p=10^7 (H={H_test}), B={B_opt}: dens={dens_53:.6f}, small_rem={n_small_terms}, k_max={k_max}, total_non_sqf <= {tot_non_sqf_bnd:.1f} vs H/2 = {H_test/2:.1f}!")


if __name__ == "__main__":
    main()

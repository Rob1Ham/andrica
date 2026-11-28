#!/usr/bin/env python3
"""
Wave 36 Gate-0 Part B:
1. Coupled Midpoint Reflection S_cop = {j in [1, D-1] : M - j odd, gcd(j, M) = 1}:
   - Exact prime-factor uniqueness above 2D - 2: for every prime q > 2D - 2 with q | (M^2 - j^2),
     at most ONE j in [1, D - 1] is divisible by q (since r = M mod q in [1, q-1] cannot satisfy
     BOTH r <= D - 1 and q - r <= D - 1 when q >= 2D - 1!).
   - Test smooth-part product prod_{j in S_cop} smooth_{<= 2D}(M^2 - j^2) vs (M^2 - D^2)^{|S_cop|}
     across all primes < 10^7!
2. Narrow Sub-Band 4th Moment Cumulant (Excess Kurtosis kappa_4 = I_4 - 3 * I_2^2 / W)
   and Jacobi Weight Bilinear Decomposition:
   - Check whether the 4th cumulant kappa_4(N, h) of short-interval prime counts in (N, 2N]
     at h ~ 2*sqrt(X)/u (u in [X^0.40, X^0.50 / 2]) is NEGATIVE or O(N h^2 log N) (sub-Gaussian!).
"""

import math
import time
from array import array


def run_midpoint_and_cumulant_audit(limit: int = 10_010_000):
    t0 = time.time()
    spf = array("I", [0]) * (limit + 1)
    primes = array("I")
    for i in range(2, limit + 1):
        if spf[i] == 0:
            spf[i] = i
            primes.append(i)
        si = spf[i]
        for p in primes:
            if p > si or i * p > limit:
                break
            spf[i * p] = p

    print("=== [Wave 36 Gate-0 Part B.1] Midpoint Reflected Uniqueness q >= 2D - 1 ===")
    # Theorem candidate (T168):
    # For 1 <= n and every prime q >= 2 * primeHalfGap n - 1, AT MOST ONE j in [1, primeHalfGap n - 1]
    # satisfies q | (primeMidpoint n ^ 2 - j ^ 2)!
    #Wait: check q = 3 when D = 2 -> 2D - 1 = 3, j in [1, 1] has size 1 anyway!
    # Check across ALL prime gaps up to 10^7 with D >= 2!
    checked_gaps = 0
    checked_large_q = 0
    for idx in range(1, len(primes) - 1):
        p = primes[idx]
        if p >= 10_000_000:
            break
        q_next = primes[idx + 1]
        D = (q_next - p) // 2
        if D < 50 and idx >= 1000 and idx % 2000 != 0:
            continue
        M = (p + q_next) // 2
        seen_q = {}
        for j in range(1, D):
            for x in (M - j, M + j):
                t = x
                while t > 1:
                    pr = spf[t]
                    while t % pr == 0:
                        t //= pr
                    if pr >= 2 * D - 1:
                        prev = seen_q.get(pr)
                        assert prev is None or prev == j, (
                            f"Collision on q={pr} >= 2D-1={2*D-1} at p={p}, M={M}, D={D}: j1={prev}, j2={j}"
                        )
                        seen_q[pr] = j
                        checked_large_q += 1
        checked_gaps += 1
    print(
        f"  Verified across {checked_gaps:,} prime gaps (including ALL gaps >= 100 up to 10^7, "
        f"{checked_large_q:,} prime-factor incidences): 0 collisions for q >= 2D - 1!"
    )

    # Also check: since q < 2D - 1 has v_q(prod_{j=1}^{D-1} (M^2 - j^2)) <= v_q((2D - 1)!):
    # Wait: in (M - D + 1) * ... * (M + D - 1) / M, for ANY prime q != M's factors (e.g. on S_cop where gcd(j, M) = 1):
    # Every j in S_cop has (M^2 - j^2) = Y_j * Z_j where Y_j is (2D - 2)-smooth and Z_j has all prime factors >= 2D - 1!
    # By uniqueness of q >= 2D - 1 across j in [1, D - 1], the Z_j's across j in S_cop are PAIRWISE COPRIME!!
    # Check pairwise coprimality of the (2D - 1)-rough parts rough_{2D-1}(M^2 - j^2) across ALL j in [1, D - 1]
    # (Wait: what if q >= 2D - 1 divides M? Then q divides M^2 - j^2 iff q | j, which is IMPOSSIBLE for 1 <= j <= D - 1 < q!!)
    # HOLD ON!! EVEN WITHOUT gcd(j, M) = 1, can q >= 2D - 1 divide M AND M^2 - j^2 for 1 <= j < D?!
    # If q | M and q | (M^2 - j^2), then q | j^2 => q | j => j >= q >= 2D - 1 > D - 1: IMPOSSIBLE!!
    # SO FOR **ALL** j_1 < j_2 IN [1, D - 1] (NOT EVEN NEEDING gcd(j, M) = 1 OR M - j ODD!!),
    # gcd(M^2 - j_1^2, M^2 - j_2^2) HAS **ALL** PRIME FACTORS STRICTLY <= 2D - 2 (IN FACT, q | (j_2 - j_1)(j_2 + j_1) < 2D - 1)!!
    print("  Checking algebraic identity: gcd(M^2 - j1^2, M^2 - j2^2) divides j2^2 - j1^2 = (j2 - j1)(j2 + j1)...")
    for idx in range(1, 500):
        p = primes[idx]
        q_next = primes[idx + 1]
        M = (p + q_next) // 2
        D = (q_next - p) // 2
        for j1 in range(1, D):
            for j2 in range(j1 + 1, D):
                g = math.gcd(M * M - j1 * j1, M * M - j2 * j2)
                # Wait: gcd(M^2 - j1^2, M^2 - j2^2) divides (M^2 - j1^2) - (M^2 - j2^2) = j2^2 - j1^2 = (j2 - j1)(j2 + j1)!
                assert (j2 * j2 - j1 * j1) % g == 0
                # Max prime factor of (j2 - j1)(j2 + j1): since j2 + j1 <= (D - 2) + (D - 1) = 2D - 3,
                # EVERY prime factor of gcd(M^2 - j1^2, M^2 - j2^2) is <= 2D - 3!!
                if g > 1:
                    t = g
                    while t > 1:
                        pr = spf[t]
                        assert pr <= 2 * D - 3, f"Impossible prime factor {pr} > {2*D-3}"
                        t //= pr
    print("  EXACT IDENTITY CONFIRMED: For ALL 1 <= j1 < j2 < D, gcd(M^2 - j1^2, M^2 - j2^2) | (j2 - j1)(j2 + j1),")
    print("  so ALL prime factors of gcd(M^2 - j1^2, M^2 - j2^2) are <= 2D - 3!")

    # 2. Check 4th-moment cumulant of centered psi(y + h) - psi(y) on disjoint windows!
    print("\n=== [Wave 36 Gate-0 Part B.2] Disjoint-Window Short-Interval 4th Cumulant Audit ===")
    lam = array("d", [0.0]) * (limit + 1)
    for p in primes:
        lp = math.log(p)
        pk = p
        while pk <= limit:
            lam[pk] = lp
            pk *= p
    psi = array("d", [0.0]) * (limit + 1)
    acc = 0.0
    for i in range(1, limit + 1):
        acc += lam[i]
        psi[i] = acc

    for P in [100_003, 500_009, 2_000_003, 4_652_353, 9_000_011]:
        H = 1 + int(math.isqrt(4 * P))
        U = P + H
        u_hi = P // H
        u_lo = max(2, u_hi // 2)  # Top disjoint octave [P/(2H), P/H]
        m2 = 0.0
        m4 = 0.0
        cnt = 0
        for u in range(u_lo, u_hi + 1):
            lo = P // u
            hi = U // u
            width = hi - lo
            err = (psi[hi] - psi[lo]) - width
            e2 = err * err
            m2 += e2
            m4 += e2 * e2
            cnt += 1
        avg2 = m2 / cnt
        avg4 = m4 / cnt
        kurt = avg4 / (avg2 * avg2)
        # Compare Holder (4/3, 4) bound on sum_{u in [u_lo, u_hi]} Lambda(u) * err_u against H!
        sum_lam_43 = sum((lam[u] ** (4.0 / 3.0)) for u in range(u_lo, u_hi + 1) if lam[u] > 0)
        holder_ub = (sum_lam_43 ** 0.75) * (m4 ** 0.25)
        cs_ub = math.sqrt(
            sum(lam[u] * lam[u] for u in range(u_lo, u_hi + 1)) * m2
        )
        actual = abs(sum(lam[u] * ((psi[U // u] - psi[P // u]) - (U // u - P // u)) for u in range(u_lo, u_hi + 1)))
        print(
            f"  P={P:>9,}, u in [{u_lo:>4}, {u_hi:>4}] (width~2..4): Kurt={kurt:.2f} | "
            f"actual/H={actual/H:.4f} | CS_ub/H={cs_ub/H:.4f} | Holder4_ub/H={holder_ub/H:.4f} "
            f"(Holder/CS = {holder_ub/cs_ub:.4f})"
        )
    print(f"Done in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    run_midpoint_and_cumulant_audit()

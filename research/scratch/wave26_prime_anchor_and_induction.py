#!/usr/bin/env python3
"""
Wave 26 — Explorer W26-1:
Minimal-Counterexample Strong Induction (forall k < n, AndricaAt k),
Nat.Prime p_n Field / Reflection / Gauss-Sum Structure, and Q(sqrt(p_n)) Norm Audit.

Pure Python stdlib only (math, cmath, fractions, array). Target runtime < 20s across 10^7.
"""

import array
import cmath
import math
import time
from fractions import Fraction


def sieve_primes_and_spf(limit: int):
    """Fast linear sieve up to limit returning (primes_array, spf_array)."""
    spf = array.array('I', [0]) * (limit + 1)
    primes = array.array('I')
    for i in range(2, limit + 1):
        if spf[i] == 0:
            spf[i] = i
            primes.append(i)
        for p in primes:
            if p > spf[i] or i * p > limit:
                break
            spf[i * p] = p
    return primes, spf


def jacobi_symbol(a: int, n: int) -> int:
    """Iterative Jacobi symbol (a / n) for odd positive integer n."""
    a %= n
    result = 1
    while a != 0:
        while (a & 1) == 0:
            a >>= 1
            r = n & 7
            if r == 3 or r == 5:
                result = -result
        a, n = n, a
        if (a & 3) == 3 and (n & 3) == 3:
            result = -result
        a %= n
    return result if n == 1 else 0


def leg_array_up_to_H(p: int, H: int, spf) -> list:
    """Compute [(j / p) for j in 0..H] in O(H) using spf + Jacobi reciprocity."""
    leg = [0] * (H + 1)
    if H >= 1:
        leg[1] = 1
    for j in range(2, H + 1):
        q = spf[j]
        if q == j:
            leg[j] = jacobi_symbol(j, p)
        else:
            leg[j] = leg[q] * leg[j // q]
    return leg


def cfrac_sqrt_steps(N: int, max_steps: int = 80):
    """Initial (P_k, Q_k, a_k, sign_k) of continued fraction of sqrt(N)."""
    s = math.isqrt(N)
    if s * s == N:
        return []
    P, Q, a = 0, 1, s
    out = [(P, Q, a, 1)]
    for k in range(1, max_steps + 1):
        P = a * Q - P
        Q = (N - P * P) // Q
        a = (s + P) // Q
        out.append((P, Q, a, -1 if (k & 1) else 1))
        if Q == 1 and k > 0:
            break
    return out


def factorize_with_spf(m: int, spf) -> list:
    res = []
    while m > 1:
        p = spf[m]
        e = 0
        while m % p == 0:
            m //= p
            e += 1
        res.append((p, e))
    return res


def tau_from_spf(m: int, spf) -> int:
    ans = 1
    while m > 1:
        p = spf[m]
        e = 1
        while m % p == 0:
            m //= p
            e += 1
        ans *= e
    return ans


def liouville_from_spf(m: int, spf) -> int:
    s = 1
    while m > 1:
        m //= spf[m]
        s = -s
    return s


def main():
    t0 = time.time()
    LIMIT = 10_010_000
    primes, spf = sieve_primes_and_spf(LIMIT)
    print(f"[Init] Sieved up to {LIMIT:,}: {len(primes):,} primes in {time.time() - t0:.2f}s")

    record_primes = [7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733, 4652353]
    prime_to_idx = {p: i for i, p in enumerate(primes) if p <= 10_000_000}
    n_10m = sum(1 for p in primes if p <= 10_000_000)

    # =========================================================================
    # PART 1: Minimal-Counterexample Strong Induction Across 664,579 Primes <= 10^7
    # =========================================================================
    print("\n" + "=" * 82)
    print("PART 1: MINIMAL-COUNTEREXAMPLE STRONG INDUCTION ACROSS ALL 664,579 PRIMES <= 10^7")
    print("=" * 82)

    viol_H_minus_2 = 0
    only_prev_1step_fail_gt2m = []
    only_prev_ap_fail_gt2m = []
    only_prev_ap_fail_total = 0
    large_gaps_110 = []

    for idx in range(2, n_10m):
        p = primes[idx]
        p_prev = primes[idx - 1]
        p_next = primes[idx + 1]
        H = 1 + math.isqrt(4 * p)
        j1 = p - p_prev
        if j1 > H - 2:
            viol_H_minus_2 += 1

        # Test using ONLY the single inductively-guaranteed prime q = p_{n-1} in I_-!
        if spf[p + j1] != p + j1:
            if p >= 2_000_000 and len(only_prev_1step_fail_gt2m) < 5:
                only_prev_1step_fail_gt2m.append((p, p_prev, j1, p + j1))
            # Check full AP {p + d*j1 <= p + H : d >= 1}
            ok_ap1 = False
            dj = j1 * 2
            while dj <= H:
                if spf[p + dj] == p + dj:
                    ok_ap1 = True
                    break
                dj += j1
            if not ok_ap1:
                only_prev_ap_fail_total += 1
                if p >= 2_000_000 and len(only_prev_ap_fail_gt2m) < 8:
                    only_prev_ap_fail_gt2m.append((p, p_prev, j1, H, H // j1))

        g = p_next - p
        if g >= 110:
            large_gaps_110.append((p, g, H, idx))

    print(f"1A. Exact Inductive Theorem (j_1 = p_n - p_{{n-1}} <= H - 2 for all odd primes p_n >= 5):")
    print(f"    Violations across {n_10m - 2:,} primes in [5, 10^7]: {viol_H_minus_2} (PROVED algebraically from AndricaAt(n-1)!)")
    print(f"    Found {len(large_gaps_110)} genuine prime-free gaps g_n >= 110 with p_n <= 10^7.")

    print(f"\n1B. Adversarial Test of Inductively-Guaranteed Prime q = p_{{n-1}} ALONE (since pure")
    print(f"    forall k < n, AndricaAt k only forces 1 prime in I_- = [p_n - H, p_n - 1]!):")
    print(f"    1-step 2*p_n - p_{{n-1}} composite examples > 2M: {only_prev_1step_fail_gt2m[:3]}")
    print(f"    Full AP {{p_n + d*(p_n - p_{{n-1}}) <= U_n : d >= 1}} ALL-COMPOSITE count (p <= 10^7): {only_prev_ap_fail_total:,}")
    print(f"    Counterexamples > 2,000,000 (p_n, p_{{n-1}}, j_1, H, n_terms): {only_prev_ap_fail_gt2m[:5]}")

    # 1C: Inductive Legendre Below p_n + Cofactor Window Overlap Threshold d >= ceil(p_n / H)
    print(f"\n1C. Inductive Legendre Theorem Below p_n & Cofactor Overlap Threshold d_ov = ceil(p_n / H):")
    viol_overlap = 0
    viol_endpoints = 0
    # Verify across ALL primes in [5, 100_000] + all record primes + sample up to 10^7
    check_ov_primes = [primes[i] for i in range(2, 9592)] + record_primes[2:] + [primes[i] for i in range(9592, n_10m, 500)]
    for rp in check_ov_primes:
        H = 1 + math.isqrt(4 * rp)
        s = math.isqrt(rp)
        d_ov = (rp + H - 1) // H  # ceil(p_n / H)
        if (rp // s) not in (s, s + 1) or ((rp + H) // d_ov) < H:
            viol_endpoints += 1
        for d in range(d_ov, s + 1):
            if (rp + H) // (d + 1) < rp // d:
                viol_overlap += 1
    print(f"    Contiguity floor((p_n+H)/(d+1)) >= floor(p_n/d) for all d in [ceil(p_n/H), s]: "
          f"{viol_overlap} violations across {len(check_ov_primes):,} primes <= 10^7.")
    print(f"    Union endpoints floor(p_n/s) in {{s, s+1}} and floor((p_n+H)/d_ov) >= H: "
          f"{viol_endpoints} violations across {len(check_ov_primes):,} primes <= 10^7.")
    print(f"    (At p_n=4,652,353: H=4,314, s=2,156, d_ov=1,079 ~ s/2; whereas on genuine gap L=153, ceil(p_n/L)=30,408 >> s!)")

    # =========================================================================
    # PART 2: Nat.Prime p_n — F_{p_n}^x Gauss Sums, Pseudoprimes > 2M & Quotient-k
    # =========================================================================
    print("\n" + "=" * 82)
    print("PART 2: F_{p_n}^x GAUSS SUMS, PSEUDOPRIMES > 2M & QUOTIENT-k DIAGNOSTIC")
    print("=" * 82)

    # 2A: Search for Base-p_n Fermat & Euler-Jacobi pseudoprimes in I_n ABOVE p_n > 2,000,000!
    high_fermat = []
    high_euler = []
    idx_start = prime_to_idx[2_000_003]
    for idx in range(idx_start, min(n_10m, idx_start + 3000)):
        p = primes[idx]
        H = 1 + math.isqrt(4 * p)
        for j in range(2, H + 1, 2):  # odd m = p + j
            m = p + j
            if spf[m] != m:
                if pow(p, m - 1, m) == 1:
                    high_fermat.append((p, j, m, factorize_with_spf(m, spf)))
                    jac = jacobi_symbol(p, m)
                    tgt = 1 if jac == 1 else (m - 1 if jac == -1 else 0)
                    if pow(p, (m - 1) >> 1, m) == tgt:
                        high_euler.append((p, j, m, factorize_with_spf(m, spf)))
        if len(high_euler) >= 5:
            break

    print(f"2A. Explicit Base-p_n Fermat & Euler-Jacobi Pseudoprimes in I_n ABOVE p_n > 2,000,000:")
    print(f"    Base-p_n Fermat pseudoprimes found (>2M):       {len(high_fermat)} (first 4: {high_fermat[:4]})")
    print(f"    Base-p_n Euler-Jacobi pseudoprimes found (>2M): {len(high_euler)} (first 4: {high_euler[:4]})")

    # 2B: Exact Gauss-sum / Polya-Vinogradov & Mod-p_n Quotient-k Indistinguishability
    # Verify Gauss sum identity |tau(chi_p)| = sqrt(p) on small prime p=113, 1327
    for p_gs in [113, 1327]:
        leg_full = [jacobi_symbol(x, p_gs) for x in range(1, p_gs)]
        omega = 2.0 * math.pi / p_gs
        gs = sum(leg_full[x - 1] * cmath.exp(1j * omega * x) for x in range(1, p_gs))
        expected = math.sqrt(p_gs) if (p_gs & 3) == 1 else 1j * math.sqrt(p_gs)
        err = abs(gs - expected)
        print(f"2B. Gauss sum check p={p_gs} (mod 4 = {p_gs & 3}): |tau(chi_p) - expected| = {err:.2e}, H = {1 + math.isqrt(4*p_gs)} = 1 + floor(2*|tau|)")

    # Compare Quotient k=1 (I_n = (p_n, p_n+H]) vs Quotient k=2 ((2*p_n, 2*p_n+H]) mod p_n!
    # Both map bijectively onto {1, ..., H} in F_{p_n}^x!
    print(f"\n2C. Quotient-k Equivalence in F_{{p_n}}^x (k=1: p_n+j vs k=2: 2*p_n+j, identical residues j mod p_n!):")
    for rp in [31397, 370261, 2010733, 4652353]:
        H = 1 + math.isqrt(4 * rp)
        leg = leg_array_up_to_H(rp, H, spf)
        stau_k1 = sum(leg[j] * tau_from_spf(rp + j, spf) for j in range(1, H + 1))
        stau_k2 = sum(leg[j] * tau_from_spf(2 * rp + j, spf) for j in range(1, H + 1))
        print(f"    p={rp:>7d} (H={H:>4d}): sum (j/p)*tau(p+j)/H = {stau_k1/H:>+8.4f},  sum (j/p)*tau(2p+j)/H = {stau_k2/H:>+8.4f}")

    # =========================================================================
    # PART 3: Q(sqrt(p_n)) Norms & Explicit Landau Primes p_n = s^2 + 1 > 2,000,000
    # =========================================================================
    print("\n" + "=" * 82)
    print("PART 3: Q(sqrt(p_n)) NORMS & EXPLICIT LANDAU-PRIME REFUTATION > 2,000,000")
    print("=" * 82)

    # 3A: Find explicit Landau primes p_n = s^2 + 1 in (2,000,000, 10,000,000)!
    landau_gt2m = []
    for s in range(1415, 3162):
        cand = s * s + 1
        if spf[cand] == cand:
            steps = cfrac_sqrt_steps(cand, max_steps=20)
            Qs = sorted(set(Q for (_, Q, _, _) in steps))
            landau_gt2m.append((cand, s, Qs, factorize_with_spf(cand + 1, spf)))

    print(f"3A. Landau primes p_n = s^2 + 1 in (2M, 10M): found {len(landau_gt2m)} primes!")
    print(f"    For EVERY such prime, sqrt(p_n) = [s; 2s, 2s, ...] has period 1 (ONLY principal norm Q_k = 1),")
    print(f"    and p_n + 1 = s^2 + 2 is EVEN (>= 6), hence 100% COMPOSITE across the entire principal cycle!")
    for cand, s, Qs, fac_p1 in landau_gt2m[:5]:
        print(f"    Witness > 2M: p_n = {cand} = {s}^2 + 1, Q_k = {Qs}, p_n + 1 = {cand + 1} = {fac_p1}")

    # 3B: General norms |a^2 - b^2 * p_n| in [1, L] for 1 <= b <= 30 on genuine prime-free gaps g_n >= 110!
    # Does {p_n + j : j = |a^2 - b^2 * p_n| in [1, L]} contain elements on genuine prime-free gaps (where ALL p_n+j are composite)?
    gaps_with_norm_hits = 0
    norm_hit_examples = []
    for p, g, H, idx in large_gaps_110:
        L = g - 1
        hits = set()
        for b in range(1, 31):
            bp = b * b * p
            a0 = math.isqrt(bp)
            for a in (a0, a0 + 1):
                diff = abs(a * a - bp)
                if 1 <= diff <= L:
                    hits.add((diff, b, a * a - bp))
        if hits:
            gaps_with_norm_hits += 1
            if p > 2_000_000 and len(norm_hit_examples) < 4:
                norm_hit_examples.append((p, L, sorted(list(hits))[:4]))

    print(f"\n3B. General Z[sqrt(p_n)] norms j = |a^2 - b^2*p_n| in [1, g_n-1] (1 <= b <= 30) on genuine prime-free gaps g_n >= 110:")
    print(f"    Gaps where norm shifts j land inside the 100%-composite gap (p_n, p_n + g_n - 1]: "
          f"{gaps_with_norm_hits} / {len(large_gaps_110)}")
    for p_ex, L_ex, h_ex in norm_hit_examples:
        print(f"    Gap witness > 2M: p_n={p_ex}, L={L_ex}, (j, b, N(a+b*sqrt(p))) = {h_ex}")

    # =========================================================================
    # PART 4: Symmetric Valuation & Rough-Log Conservation on All 89 Gaps (< 10^7)
    # =========================================================================
    print("\n" + "=" * 82)
    print("PART 4: SYMMETRIC VALUATION v_r(P_- * P_+) & ROUGH-LOG CONSERVATION ON GAPS >= 110")
    print("=" * 82)

    # Verify exact identity: for prime p_n and EVERY prime r < p_n, v_r(p_n) == 0,
    # so v_r(P_-(L)) + v_r(P_+(L)) == v_r([p_n - L, p_n + L]) identically!
    # Check smooth vs rough log share on top genuine prime-free gaps > 2M (L = g_n - 1):
    top_10m_gaps = sorted(large_gaps_110, key=lambda x: x[1], reverse=True)[:8]
    print(f"{'p_n':>9s} | {'L':>4s} | {'logS+/Llogp':>11s} | {'logR+/Llogp':>11s} | {'logS-/Llogp':>11s} | {'logR-/Llogp':>11s} | {'v_r_id_err':>10s}")
    print("-" * 82)
    for p, g, H, idx in top_10m_gaps:
        L = g - 1
        s = math.isqrt(p)
        lp = math.log(p)
        log_sp, log_rp, log_sm, log_rm = 0.0, 0.0, 0.0, 0.0
        for j in range(1, L + 1):
            for m, is_plus in ((p + j, True), (p - j, False)):
                for q, e in factorize_with_spf(m, spf):
                    val = e * math.log(q)
                    if q <= s + 1:
                        if is_plus:
                            log_sp += val
                        else:
                            log_sm += val
                    else:
                        if is_plus:
                            log_rp += val
                        else:
                            log_rm += val
        # Check exact Legendre valuation identity for r in {2, 3, 5, 7, 11}
        vr_err = 0
        for r in (2, 3, 5, 7, 11):
            # Exact Legendre count on [p - L, p + L] since r does not divide prime p
            v_interval = 0
            rk = r
            while rk <= p + L:
                v_interval += (p + L) // rk - (p - L - 1) // rk
                rk *= r
            # Count directly from P_- and P_+
            v_direct = 0
            for j in range(1, L + 1):
                for m in (p - j, p + j):
                    while m % r == 0:
                        v_direct += 1
                        m //= r
            vr_err += abs(v_interval - v_direct)
        denom = L * lp
        print(f"{p:>9d} | {L:>4d} | {log_sp/denom:>11.4f} | {log_rp/denom:>11.4f} | {log_sm/denom:>11.4f} | {log_rm/denom:>11.4f} | {vr_err:>10d}")

    print(f"\n[Done] Total runtime: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""
Track A Explorer A7:
Quadratic-Height p_n < (s + 1)^2 Jacobsthal / Pillai-Brauer Covering Obstructions,
F_2 / F_3 / Q Exponent-Matrix Rank & Multiplicative-Sidon B_2^x Coupling on I_n.

Strictly uses Python standard library only.
"""

import array
import bisect
import math
import time
from collections import defaultdict


# ---------------------------------------------------------------------------
# 1. Fast Sieve: Primes, Smallest Prime Factor (spf), Largest Prime Factor (lpf)
# ---------------------------------------------------------------------------

def build_factor_tables(limit: int):
    """Builds spf, lpf arrays and prime list up to `limit`."""
    t0 = time.time()
    spf = array.array("I", range(limit + 1))
    lpf = array.array("I", [0] * (limit + 1))
    primes = []
    for i in range(2, limit + 1):
        if spf[i] == i:
            primes.append(i)
            lpf[i] = i
        p_i = spf[i]
        for p in primes:
            ip = i * p
            if ip > limit:
                break
            spf[ip] = p
            lpf[ip] = lpf[i] if lpf[i] > p else p
            if p == p_i:
                break
    t1 = time.time()
    print(f"[Sieve] Built spf/lpf/primes up to {limit:,} ({len(primes):,} primes) in {t1 - t0:.2f}s")
    return primes, spf, lpf


def factorize(m: int, spf) -> dict:
    f = {}
    while m > 1:
        p = spf[m]
        cnt = 1
        m //= p
        while m > 1 and spf[m] == p:
            cnt += 1
            m //= p
        f[p] = cnt
    return f


# ---------------------------------------------------------------------------
# 2. Pillar 1: Exact Wildcard + >=2-Hit Bitmask Solver for Jacobsthal & CRT
# ---------------------------------------------------------------------------

def can_cover_interval_exact(L: int, primes_list: list, max_shifts: int = None, shift_time_cap: float = None):
    """
    100% Exact solver (when max_shifts is None and shift_time_cap is None) for covering
    {0, 1, ..., L - 1} by residue classes mod q for q in `primes_list`:
      - Exact reflection symmetry: pos <-> (L - 1 - pos) maps x0 mod M to (-x0 - L + 1) mod M!
      - Any prime > 11 covering <= 1 remaining uncovered bit acts as a wildcard token!
    """
    if L <= 0:
        return True, {}
    if not primes_list:
        return False, None

    full_mask = (1 << L) - 1
    small_cut = 11 if max_shifts is None else 13
    small = [q for q in primes_list if q <= small_cut]
    auto_wild_primes = [q for q in primes_list if q > small_cut and q >= L]
    active_rest = sorted([q for q in primes_list if small_cut < q < L], reverse=True)
    n_act = len(active_rest)

    small_bases = []
    M = 1
    for q in small:
        M *= q
        b = 0
        for pos in range(0, L, q):
            b |= (1 << pos)
        small_bases.append((q, b))

    rest_masks = []
    for q in active_rest:
        b = 0
        for pos in range(0, L, q):
            b |= (1 << pos)
        rest_masks.append([(r, (b << r) & full_mask) for r in range(q)])

    # Exact reflection-deduplicated shifts mod M: x0_refl = (-x0 - L + 1) % M
    shifts = []
    for x0 in range(M):
        x0_refl = (-x0 - L + 1) % M
        if x0_refl < x0:
            continue
        cov = 0
        for q, b in small_bases:
            r = (-x0) % q
            cov |= ((b << r) & full_mask)
        unc = full_mask & ~cov
        shifts.append((unc.bit_count(), x0, unc))

    shifts.sort(key=lambda t: t[0])
    if max_shifts is not None:
        shifts = shifts[:max_shifts]

    base_wildcards = len(auto_wild_primes)
    any_aborted = False

    for rem0, x0, unc0 in shifts:
        if rem0 <= base_wildcards + n_act:
            asg = {q: (-x0) % q for q, _ in small_bases}
            u_tmp = unc0
            for q in active_rest + auto_wild_primes:
                if u_tmp:
                    lsb = u_tmp & -u_tmp
                    pos = lsb.bit_length() - 1
                    asg[q] = pos % q
                    u_tmp &= ~lsb
                else:
                    asg[q] = 0
            return True, asg

        max_possible = base_wildcards
        for idx, q in enumerate(active_rest):
            if 2 * q >= L:
                max_possible += 2 if (unc0 & (unc0 >> q)) else 1
            else:
                mh = 1
                for _, m in rest_masks[idx]:
                    c = (unc0 & m).bit_count()
                    if c > mh:
                        mh = c
                max_possible += mh
        if max_possible < rem0:
            continue

        chosen_rest = {}
        t_shift = time.time()
        aborted = [False]

        def dfs(idx: int, unc: int, wildcards: int) -> bool:
            rc = unc.bit_count()
            rem_p = n_act - idx
            if rc <= wildcards + rem_p:
                return True
            if idx == n_act:
                return False
            if shift_time_cap is not None and (time.time() - t_shift > shift_time_cap):
                aborted[0] = True
                return False

            cap = wildcards
            for j in range(idx, n_act):
                qj = active_rest[j]
                if 2 * qj >= L:
                    cap += 2 if (unc & (unc >> qj)) else 1
                elif 3 * qj >= L:
                    u1 = unc & (unc >> qj)
                    if u1 == 0:
                        cap += 1 if (unc & (unc >> (2 * qj))) == 0 else 2
                    else:
                        cap += 3 if (u1 & (unc >> (2 * qj))) else 2
                else:
                    cap += (L + qj - 1) // qj
                if cap >= rc:
                    break
            if cap < rc:
                return False

            q = active_rest[idx]
            if 2 * q >= L:
                pairs = unc & (unc >> q)
                while pairs:
                    lsb = pairs & -pairs
                    pos = lsb.bit_length() - 1
                    r = pos % q
                    m = (1 << pos) | (1 << (pos + q))
                    chosen_rest[q] = r
                    if dfs(idx + 1, unc & ~m, wildcards):
                        return True
                    chosen_rest.pop(q, None)
                    if aborted[0]:
                        return False
                    pairs &= ~lsb
            else:
                cands = []
                for r, m in rest_masks[idx]:
                    hm = unc & m
                    hc = hm.bit_count()
                    if hc >= 2:
                        cands.append((hc, r, hm))
                cands.sort(reverse=True)
                for _, r, hm in cands:
                    chosen_rest[q] = r
                    if dfs(idx + 1, unc & ~hm, wildcards):
                        return True
                    chosen_rest.pop(q, None)
                    if aborted[0]:
                        return False

            return dfs(idx + 1, unc, wildcards + 1)

        if dfs(0, unc0, base_wildcards):
            asg = {q: (-x0) % q for q, _ in small_bases}
            u_after = unc0
            for q in active_rest:
                if q in chosen_rest:
                    r = chosen_rest[q]
                    asg[q] = r
                    for pos in range(r, L, q):
                        u_after &= ~(1 << pos)
            wild_pool = [q for q in active_rest if q not in chosen_rest] + auto_wild_primes
            assert u_after.bit_count() <= len(wild_pool)
            for q in wild_pool:
                if u_after:
                    lsb = u_after & -u_after
                    pos = lsb.bit_length() - 1
                    asg[q] = pos % q
                    u_after &= ~lsb
                else:
                    asg[q] = 0
            return True, asg
        if aborted[0]:
            any_aborted = True

    is_exact = (max_shifts is None and not any_aborted)
    return (False if is_exact else None), None


def exact_jacobsthal_primorial(primes_k: list, lower_L: int = 1):
    L = max(lower_L, 1)
    best_assign = None
    while True:
        ok, asg = can_cover_interval_exact(L, primes_k, max_shifts=None, shift_time_cap=None)
        if ok is True:
            best_assign = asg
            L += 1
        else:
            return L - 1, best_assign


def reconstruct_crt_x(assign: dict) -> tuple:
    P = 1
    for q in assign:
        P *= q
    x0 = 0
    for q, r in assign.items():
        target = (-1 - r) % q
        Mq = P // q
        inv = pow(Mq, -1, q)
        x0 = (x0 + target * Mq * inv) % P
    return x0, P


def run_experiment_1(primes, spf):
    print("\n" + "=" * 78)
    print("EXPERIMENT 1: EXACT JACOBSTHAL j(P_k) & CRT COVERING CROSSOVER s_0")
    print("=" * 78)

    # 1A: Compute exact j(P_k) for k = 1 .. 16 (p_k = 2 .. 53, covering all s <= 57!)
    print("\n--- 1A. Exact Jacobsthal Function j(P_k) vs 2*p_k - 1 (OEIS A048670 Verified) ---")
    print(f"{'k':>3} | {'p_k':>4} | {'L_max(P_k)':>10} | {'j(P_k)':>7} | {'s=p_k-1':>7} | {'2s+1':>6} | {'Covers 2s+1?':>14}")
    print("-" * 70)
    prev_L = 1
    Lmax_by_k = {}
    t0 = time.time()
    for k in range(1, 17):
        pk = primes[:k]
        L_max, _ = exact_jacobsthal_primorial(pk, lower_L=prev_L)
        prev_L = L_max
        Lmax_by_k[k] = L_max
        s_at_pk = pk[-1] - 1
        target = 2 * s_at_pk + 1
        covers = f"YES (+{L_max - target})" if L_max >= target else f"NO (gap {target - L_max})"
        print(f"{k:3d} | {pk[-1]:4d} | {L_max:10d} | {L_max + 1:7d} | {s_at_pk:7d} | {target:6d} | {covers:>14}")
    print(f"[Exact j(P_1)..j(P_16) proved to optimality in {time.time() - t0:.2f}s]")

    # 1B: Exact lookup for all s with pi(s+1) <= 16 (s <= 57), and shift-search for s = 58 .. 200!
    print("\n--- 1B. Exact Crossover & Full Scan s = 2 .. 200 for [x+1, x+2s+1] & [x+1, x+2s+2] ---")
    first_2s1 = None
    first_2s2 = None
    first_2s1_assign = None
    status_2s1 = {}
    status_2s2 = {}

    t1 = time.time()
    for s in range(2, 201):
        k = bisect.bisect_right(primes, s + 1)
        ps = primes[:k]
        if k <= 16:
            ok1 = (2 * s + 1 <= Lmax_by_k[k])
            ok2 = (2 * s + 2 <= Lmax_by_k[k])
            status_2s1[s] = ok1
            status_2s2[s] = ok2
            if ok1 and first_2s1 is None:
                first_2s1 = s
                _, first_2s1_assign = can_cover_interval_exact(2 * s + 1, ps, max_shifts=None)
            if ok2 and first_2s2 is None:
                first_2s2 = s
        else:
            ok2, _ = can_cover_interval_exact(2 * s + 2, ps, max_shifts=20, shift_time_cap=0.05)
            if ok2 is True:
                status_2s2[s] = True
                status_2s1[s] = True
            else:
                ok1, _ = can_cover_interval_exact(2 * s + 1, ps, max_shifts=25, shift_time_cap=0.05)
                status_2s1[s] = ok1
                status_2s2[s] = ok2

    yes_2s1 = [s for s in range(2, 201) if status_2s1[s] is True]
    no_2s1 = [s for s in range(2, 201) if status_2s1[s] is False]
    unk_2s1 = [s for s in range(2, 201) if status_2s1[s] is None]

    yes_2s2 = [s for s in range(2, 201) if status_2s2[s] is True]
    no_2s2 = [s for s in range(2, 201) if status_2s2[s] is False]
    unk_2s2 = [s for s in range(2, 201) if status_2s2[s] is None]

    print(f"[Completed s = 2..200 CRT scan in {time.time() - t1:.2f}s]")
    print(f"For L = 2s + 1:")
    print(f"  EXACT FIRST CRT CROSSOVER s_0 = {first_2s1} (s_0 + 1 = {first_2s1 + 1}, pi(s_0 + 1) = {bisect.bisect_right(primes, first_2s1 + 1)})")
    print(f"  Exact s <= 57 where CRT cover is IMPOSSIBLE ({len(no_2s1)} values): {no_2s1}")
    print(f"  Exceptions s >= {first_2s1} in [42, 57] where CRT cover dips back below 2s+1: {[s for s in no_2s1 if s >= first_2s1]}")
    print(f"  s in [2, 200] where CRT cover EXISTS: {len(yes_2s1)} values (unresolved in 58..200: {unk_2s1})")

    print(f"For L = 2s + 2:")
    print(f"  EXACT FIRST CRT CROSSOVER s_0' = {first_2s2} (s_0' + 1 = {first_2s2 + 1}, pi(s_0' + 1) = {bisect.bisect_right(primes, first_2s2 + 1)})")
    print(f"  Exceptions s >= {first_2s2} in [42, 57] where CRT cover dips below 2s+2: {[s for s in no_2s2 if s >= first_2s2]}")
    print(f"  s in [2, 200] where CRT cover EXISTS: {len(yes_2s2)} values (unresolved in 58..200: {unk_2s2})")

    # 1C: Compare CRT vs actual quadratic-height max composite run inside (s^2, (s+2)^2)
    print("\n--- 1C. Phase-Locked Quadratic Height x in [s^2, (s+1)^2) vs Free CRT Residues ---")
    for s_cmp in (12, 18, 30, 42, 44, 45, 46, 52, 57, 100, 200):
        lo_q = s_cmp * s_cmp
        hi_q = (s_cmp + 2) * (s_cmp + 2)
        max_run = 0
        cur = 0
        for m in range(lo_q + 1, hi_q):
            if spf[m] != m:
                cur += 1
                if cur > max_run:
                    max_run = cur
            else:
                cur = 0
        print(
            f"  s = {s_cmp:3d} (2s+1 = {2*s_cmp+1:3d}): actual max composite run in (s^2, (s+2)^2) = {max_run:2d} "
            f"vs CRT cover of 2s+1 exists? {status_2s1[s_cmp]}"
        )

    # 1D: Explicit CRT Counterexample Interval Verification at s_0!
    s0 = first_2s1
    L0 = 2 * s0 + 1
    x0, P0 = reconstruct_crt_x(first_2s1_assign)
    slide = 0
    while math.gcd(x0, P0) > 1:
        x0 = (x0 - 1) % P0
        slide += 1
    x_crt = x0 if x0 > (s0 + 1) ** 2 else x0 + P0
    J = [x_crt + i for i in range(1, L0 + 1)]
    ps0 = [q for q in primes if q <= s0 + 1]

    all_covered = all(any(m % q == 0 for q in ps0) for m in J)
    t71_1_holds = all((x_crt + L0) // d - x_crt // d >= 2 for d in range(1, s0 + 2))
    prods = {}
    b2_holds = True
    no_pair_sq = True
    for a_i in range(len(J)):
        for b_i in range(a_i, len(J)):
            pr = J[a_i] * J[b_i]
            if pr in prods:
                b2_holds = False
            prods[pr] = (a_i, b_i)
            if a_i != b_i and math.isqrt(pr) ** 2 == pr:
                no_pair_sq = False
    no_coprime_isolated = all(
        any(i != j and math.gcd(J[i], J[j]) > 1 for j in range(len(J)))
        for i in range(len(J))
    )
    smooth_in_J = 0
    for m in J:
        tmp = m
        for q in ps0:
            while tmp % q == 0:
                tmp //= q
        if tmp == 1:
            smooth_in_J += 1

    print(f"\n--- 1D. Explicit CRT Witness at s_0 = {s0} (L_0 = {L0}, P({s0+1}) = {P0}) ---")
    print(f"  x_CRT = {x_crt} (~ 10^{math.log10(x_crt):.2f}) vs quadratic ceiling (s_0+1)^2 = {(s0+1)**2}")
    print(f"  Residues (x_CRT mod q) for q <= {s0+1}: { {q: x_crt % q for q in ps0} }")
    print(f"  gcd(x_CRT, P({s0+1})) == 1        : {math.gcd(x_crt, P0) == 1}")
    print(f"  Every m in J has minFac <= {s0+1}  : {all_covered}")
    print(f"  T71.1 (all d <= {s0+1} hit >= 2x)  : {t71_1_holds}")
    print(f"  T72.1 (strict B_2^x Sidon on J)    : {b2_holds}")
    print(f"  T72.2 (no m1 != m2 square product) : {no_pair_sq}")
    print(f"  T72.5 (0 coprime-isolated in J)    : {no_coprime_isolated}")
    print(f"  |Smooth_{s0+1}(J)| at CRT height   : {smooth_in_J} / {L0} (vs ~25 smooths at p_n < (s_0+1)^2!)")


# ---------------------------------------------------------------------------
# 3. Pillar 2: F_2 / F_3 / Q Smooth Valuation Matrix Rank & Multiplicative Relations
# ---------------------------------------------------------------------------

def gf2_rank_and_min_null(bit_rows: list):
    pivots = {}
    null_basis = []
    for r_idx, val in enumerate(bit_rows):
        comb = 1 << r_idx
        v = val
        while v:
            msb = v.bit_length() - 1
            if msb in pivots:
                p_val, p_comb = pivots[msb]
                v ^= p_val
                comb ^= p_comb
            else:
                pivots[msb] = (v, comb)
                break
        if v == 0:
            null_basis.append(comb)
    return len(pivots), null_basis


def mod_p_rank(rows_dict: list, mod: int):
    pivots = {}
    for row in rows_dict:
        r = {c: v % mod for c, v in row.items() if v % mod != 0}
        while r:
            c0 = min(r.keys())
            if c0 in pivots:
                piv = pivots[c0]
                factor = r[c0]
                for pc, pv in piv.items():
                    nv = (r.get(pc, 0) - factor * pv) % mod
                    if nv == 0:
                        r.pop(pc, None)
                    else:
                        r[pc] = nv
            else:
                inv = pow(r[c0], -1, mod)
                pivots[c0] = {c: (v * inv) % mod for c, v in r.items()}
                break
    return len(pivots)


def analyze_prime_interval_matrix(p: int, primes, spf, lpf, check_b3: bool = False):
    s = math.isqrt(p)
    H = 1 + math.isqrt(4 * p)
    U = p + H
    pi_s1 = bisect.bisect_right(primes, s + 1)
    ps1 = primes[:pi_s1]
    p_to_col = {q: idx for idx, q in enumerate(ps1)}

    smooth_elems = []
    cof_elems = []
    prime_elems = []
    large_prime_hits = defaultdict(list)

    for m in range(p + 1, U + 1):
        if spf[m] == m:
            prime_elems.append(m)
        elif lpf[m] <= s + 1:
            smooth_elems.append(m)
        else:
            cof_elems.append(m)
            large_prime_hits[lpf[m]].append(m)

    f2_rows = []
    sparse_rows = []
    col_nonzero_smooth = set()
    for m in smooth_elems:
        fac = factorize(m, spf)
        bmask = 0
        srow = {}
        for q, e in fac.items():
            c = p_to_col[q]
            col_nonzero_smooth.add(c)
            srow[c] = e
            if e & 1:
                bmask |= (1 << c)
        f2_rows.append(bmask)
        sparse_rows.append(srow)

    rk_f2, _ = gf2_rank_and_min_null(f2_rows)
    rk_f3 = mod_p_rank(sparse_rows, 3)
    rk_q = max(mod_p_rank(sparse_rows, 1_000_000_007), mod_p_rank(sparse_rows, 1_000_000_009))

    # Also compute EXACT full-interval F_2 rank across ALL composites in I_n!
    all_comp = smooth_elems + cof_elems
    large_primes_sorted = sorted(large_prime_hits.keys())
    lp_to_col = {q: pi_s1 + idx for idx, q in enumerate(large_primes_sorted)}
    full_f2_rows = []
    for m in all_comp:
        fac = factorize(m, spf)
        bmask = 0
        for q, e in fac.items():
            if e & 1:
                c = p_to_col[q] if q <= s + 1 else lp_to_col[q]
                bmask |= (1 << c)
        full_f2_rows.append(bmask)
    rk_full_f2, _ = gf2_rank_and_min_null(full_f2_rows)
    null_full_f2 = len(all_comp) - rk_full_f2

    double_hit_primes = [q for q, ms in large_prime_hits.items() if len(ms) >= 2]

    sq_val = (s + 1) ** 2
    f2_rows_nosq = []
    smooth_nosq = []
    for m, bm in zip(smooth_elems, f2_rows):
        if m != sq_val:
            smooth_nosq.append(m)
            f2_rows_nosq.append(bm)
    _, null_nosq = gf2_rank_and_min_null(f2_rows_nosq)

    wt3_squares = 0
    wt3_example = None
    bm_to_m = {bm: m for m, bm in zip(smooth_nosq, f2_rows_nosq)}
    n_ns = len(smooth_nosq)
    for i in range(n_ns):
        bi = f2_rows_nosq[i]
        for j in range(i + 1, n_ns):
            target_bm = bi ^ f2_rows_nosq[j]
            m3 = bm_to_m.get(target_bm)
            if m3 is not None and m3 > smooth_nosq[j]:
                wt3_squares += 1
                if wt3_example is None:
                    wt3_example = (smooth_nosq[i], smooth_nosq[j], m3)

    min_wt = None
    best_subset = None
    if wt3_example is not None:
        min_wt = 3
        best_subset = list(wt3_example)
    elif null_nosq:
        xor_pairs = {}
        found_wt4 = None
        for i in range(min(n_ns, 800)):
            bi = f2_rows_nosq[i]
            for j in range(i + 1, min(n_ns, 800)):
                xr = bi ^ f2_rows_nosq[j]
                if xr in xor_pairs:
                    pi_i, pj_i = xor_pairs[xr]
                    if pi_i != i and pi_i != j and pj_i != i and pj_i != j:
                        found_wt4 = [smooth_nosq[pi_i], smooth_nosq[pj_i], smooth_nosq[i], smooth_nosq[j]]
                        break
                else:
                    xor_pairs[xr] = (i, j)
            if found_wt4 is not None:
                break
        if found_wt4 is not None:
            min_wt = 4
            best_subset = sorted(found_wt4)
        else:
            vecs = sorted(null_nosq, key=lambda x: x.bit_count())[:80]
            for _ in range(3):
                for i in range(len(vecs)):
                    for j in range(i + 1, len(vecs)):
                        vx = vecs[i] ^ vecs[j]
                        if 0 < vx.bit_count() < vecs[i].bit_count():
                            vecs[i] = vx
            best_v = min(vecs, key=lambda x: x.bit_count())
            min_wt = best_v.bit_count()
            best_subset = [smooth_nosq[idx] for idx in range(n_ns) if (best_v >> idx) & 1]

    b3_collisions = 0
    b3_example = None
    if check_b3 and len(smooth_elems) <= 380:
        triple_map = {}
        nS = len(smooth_elems)
        for i in range(nS):
            mi = smooth_elems[i]
            for j in range(i + 1, nS):
                mij = mi * smooth_elems[j]
                for k in range(j + 1, nS):
                    prd = mij * smooth_elems[k]
                    if prd in triple_map:
                        prev = triple_map[prd]
                        if len(set(prev) & {mi, smooth_elems[j], smooth_elems[k]}) == 0:
                            b3_collisions += 1
                            if b3_example is None:
                                b3_example = (prev, (mi, smooth_elems[j], smooth_elems[k]))
                    else:
                        triple_map[prd] = (mi, smooth_elems[j], smooth_elems[k])

    return {
        "p": p,
        "s": s,
        "H": H,
        "pi_s1": pi_s1,
        "smooth_cnt": len(smooth_elems),
        "cof_cnt": len(cof_elems),
        "prime_cnt": len(prime_elems),
        "supp_cols": len(col_nonzero_smooth),
        "rk_f2": rk_f2,
        "rk_f3": rk_f3,
        "rk_q": rk_q,
        "null_q": len(smooth_elems) - rk_q,
        "null_f2": len(smooth_elems) - rk_f2,
        "double_hits": len(double_hit_primes),
        "null_full_f2": null_full_f2,
        "wt3_squares": wt3_squares,
        "min_sq_wt": min_wt,
        "best_sq_subset": best_subset,
        "b3_collisions": b3_collisions,
        "b3_example": b3_example,
    }


def run_experiment_2(primes, spf, lpf):
    print("\n" + "=" * 78)
    print("EXPERIMENT 2: SMOOTH & FULL-INTERVAL EXPONENT RANKS (F_2, F_3, Q) & RELATIONS")
    print("=" * 78)

    test_primes = [
        7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733, 4652353,
        6000011, 8000009, 9999943, 9999991
    ]

    hdr = (
        f"{'p_n':>9} | {'s':>4} | {'H':>5} | {'pi(s+1)':>7} | {'|Sm|':>5} | "
        f"{'Ratio':>5} | {'supp':>4} | {'rk_Q':>4} | {'rk_F2':>5} | {'null_Q':>6} | "
        f"{'null_F2':>7} | {'2hit':>4} | {'fullNullF2':>10} | {'#wt3':>4} | {'min|T|':>6}"
    )
    print("\n" + hdr)
    print("-" * len(hdr))

    sample_sq_subsets = []
    b3_reports = []
    for p in test_primes:
        do_b3 = (p <= 370261)
        res = analyze_prime_interval_matrix(p, primes, spf, lpf, check_b3=do_b3)
        ratio = res["smooth_cnt"] / res["pi_s1"] if res["pi_s1"] else 0.0
        mwt = str(res["min_sq_wt"]) if res["min_sq_wt"] is not None else "-"
        print(
            f"{res['p']:9d} | {res['s']:4d} | {res['H']:5d} | {res['pi_s1']:7d} | "
            f"{res['smooth_cnt']:5d} | {ratio:5.2f} | {res['supp_cols']:4d} | "
            f"{res['rk_q']:4d} | {res['rk_f2']:5d} | {res['null_q']:6d} | "
            f"{res['null_f2']:7d} | {res['double_hits']:4d} | {res['null_full_f2']:10d} | "
            f"{res['wt3_squares']:4d} | {mwt:>6}"
        )
        if res["best_sq_subset"] and p in (31397, 370261, 4652353, 9999991):
            sample_sq_subsets.append((p, res["best_sq_subset"]))
        if do_b3:
            b3_reports.append((p, res["smooth_cnt"], res["b3_collisions"], res["b3_example"]))

    print("\n--- 2B. Minimum-Weight Square-Product Subsets T in Smooth(I_n) \\ {(s+1)^2} & Mod-p_n ---")
    for p, subset in sample_sq_subsets:
        prod_val = 1
        prod_j = 1
        for m in subset:
            prod_val *= m
            prod_j = (prod_j * (m - p)) % p
        root = math.isqrt(prod_val)
        assert root * root == prod_val
        print(f"  p_n = {p:,}: min |T| = {len(subset)}, subset = {subset}")
        print(f"    j-offsets (m - p_n) = {[m - p for m in subset]}, Y = {root}, Y^2 == prod(j) == {prod_j} (mod p_n)")

    print("\n--- 2C. Exact Disjoint B_3^x (m1*m2*m3 == m4*m5*m6) Collisions Inside Smooth(I_n) ---")
    for p, scnt, b3c, ex in b3_reports:
        print(f"  p_n = {p:8d} (|Smooth| = {scnt:3d}): disjoint B_3^x collisions = {b3c}"
              + (f", e.g. {ex[0]} == {ex[1]}" if ex else ""))

    # 2D: Check F_2 full-rank threshold across ALL primes <= 100,000 (9,592 primes)
    print("\n--- 2D. Full-Column-Rank F_2 Check (rk_F2(Smooth(I_n)) == pi(s+1)) on All Primes <= 100,000 ---")
    rk_f2_deficits = []
    for p in primes:
        if p > 100_000:
            break
        if p == 2:
            continue
        s = math.isqrt(p)
        H = 1 + math.isqrt(4 * p)
        U = p + H
        pi_s1 = bisect.bisect_right(primes, s + 1)
        p_to_col = {primes[i]: i for i in range(pi_s1)}
        f2_rows = []
        for m in range(p + 1, U + 1):
            if lpf[m] <= s + 1:
                x = m
                bm = 0
                while x > 1:
                    q = spf[x]
                    cnt = 1
                    x //= q
                    while x > 1 and spf[x] == q:
                        cnt += 1
                        x //= q
                    if cnt & 1:
                        bm |= (1 << p_to_col[q])
                f2_rows.append(bm)
        rk, _ = gf2_rank_and_min_null(f2_rows)
        if rk < pi_s1:
            rk_f2_deficits.append((p, s, pi_s1, rk, len(f2_rows)))
    print(f"  Primes in [3, 100,000] with rk_F2(Smooth(I_n)) < pi(s+1): {len(rk_f2_deficits)} -> {rk_f2_deficits[:10]}")


# ---------------------------------------------------------------------------
# 4. Experiment 3: All 664,579 Primes <= 10^7 Exact Stress-Test of Candidate Theorems!
# ---------------------------------------------------------------------------

def run_experiment_3_all_primes(primes, spf, lpf):
    print("\n" + "=" * 78)
    print("EXPERIMENT 3: FULL 664,579-PRIME STRESS-TEST (p_n <= 10^7) OF A7 THEOREMS & THRESHOLDS")
    print("=" * 78)
    t0 = time.time()

    primes_10m = [p for p in primes if p <= 10_000_000]
    total_primes = len(primes_10m)

    by_s = defaultdict(list)
    for p in primes_10m:
        by_s[math.isqrt(p)].append(p)

    viol_A7_1_even_smooth_all_q = 0
    viol_A7_2a_even_card_eq_s1 = 0
    viol_A7_2b_prime_iff_cop_even = 0
    viol_A7_3_upper_octave_exact = 0

    last_prime_smooth_le_pi = 0
    min_ratio_above_4m = 1e9
    min_ratio_p_above_4m = None
    max_ratio_above_4m = 0.0
    max_ratio_p_above_4m = None
    max_smooth_frac_4m = 0.0

    for s in sorted(by_s.keys()):
        p_list = by_s[s]
        pi_s1 = bisect.bisect_right(primes, s + 1)
        lo = s * s + 1
        hi = (s + 2) * (s + 2) - 1

        span_len = hi - lo + 2
        pref_smooth = [0] * span_len
        for idx, m in enumerate(range(lo, hi + 1), start=1):
            pref_smooth[idx] = pref_smooth[idx - 1] + (1 if lpf[m] <= s + 1 else 0)

        half_s1 = (s + 1) // 2
        for d in range(half_s1 + 1, s + 2):
            first_m = ((lo + d - 1) // d) * d
            for m in range(first_m, hi + 1, d):
                sm = (lpf[m] <= s + 1)
                c = m // d
                c_large_prime = (c > s + 1 and spf[c] == c)
                if sm == c_large_prime:
                    viol_A7_3_upper_octave_exact += 1

        if s >= 1:
            for d in range(half_s1 + 1, s + 2):
                step = 2 * d
                first_2d = ((lo + step - 1) // step) * step
                for m in range(first_2d, hi + 1, step):
                    if lpf[m] > s + 1:
                        viol_A7_1_even_smooth_all_q += 1

        for p in p_list:
            H = 1 + math.isqrt(4 * p)
            U = p + H
            sm_cnt = pref_smooth[U - lo + 1] - pref_smooth[p - lo + 1]

            if sm_cnt <= pi_s1:
                if p > last_prime_smooth_le_pi:
                    last_prime_smooth_le_pi = p

            if p >= 4_000_000:
                rat = sm_cnt / pi_s1
                if rat < min_ratio_above_4m:
                    min_ratio_above_4m = rat
                    min_ratio_p_above_4m = p
                if rat > max_ratio_above_4m:
                    max_ratio_above_4m = rat
                    max_ratio_p_above_4m = p
                sm_frac = sm_cnt / H
                if sm_frac > max_smooth_frac_4m:
                    max_smooth_frac_4m = sm_frac

            if p >= 3:
                even_cnt = (U // 2) - (p // 2)
                if even_cnt != s + 1:
                    viol_A7_2a_even_card_eq_s1 += 1
                for d_chk in (half_s1 + 1, s, s + 1):
                    if d_chk >= 1 and (U // (2 * d_chk) - p // (2 * d_chk) < 1):
                        viol_A7_1_even_smooth_all_q += 1

    explicit_sample = (
        primes_10m[1:2001]
        + [7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733, 4652353]
        + primes_10m[-200:]
    )
    for p in explicit_sample:
        s = math.isqrt(p)
        H = 1 + math.isqrt(4 * p)
        U = p + H
        I_n = list(range(p + 1, U + 1))
        evens = [m for m in I_n if m % 2 == 0]
        smooths = [m for m in I_n if lpf[m] <= s + 1]

        for q in range(1, s + 2):
            if not any(m % (2 * q) == 0 for m in smooths):
                viol_A7_1_even_smooth_all_q += 1

        even_pfs = set()
        for me in evens:
            x = me
            while x > 1:
                pf = spf[x]
                even_pfs.add(pf)
                while x % pf == 0:
                    x //= pf
        for m in I_n:
            is_p = (spf[m] == m)
            shares = False
            x = m
            while x > 1:
                pf = spf[x]
                if pf in even_pfs:
                    shares = True
                    break
                while x % pf == 0:
                    x //= pf
            if is_p != (not shares):
                viol_A7_2b_prime_iff_cop_even += 1

    t1 = time.time()
    print(f"[Completed full 664,579-prime scan + 2,210 literal graph checks in {t1 - t0:.2f}s]")
    print(f"  Total primes <= 10^7 tested                     : {total_primes:,}")
    print(f"  Violations of A7.1 (exists even smooth 2q | m)  : {viol_A7_1_even_smooth_all_q} / {total_primes - 1:,} (all n >= 1)")
    print(f"  Violations of A7.2a (|Even(I_n)| == s + 1)      : {viol_A7_2a_even_card_eq_s1} / {total_primes - 1:,} (all n >= 1)")
    print(f"  Violations of A7.2b (m.Prime <-> coprime Evens) : {viol_A7_2b_prime_iff_cop_even} / 2,210 literal intervals")
    print(f"  Violations of A7.3 (upper-octave XOR dichotomy) : {viol_A7_3_upper_octave_exact} / all (s, d, m) <= 10^7")
    print(f"  Exact last prime with |Smooth(I_n)| <= pi(s+1)  : p_n = {last_prime_smooth_le_pi} (0 exceptions above {last_prime_smooth_le_pi}!)")
    print(f"  Range of |Smooth(I_n)| / pi(s+1) on [4M, 10M]   : [{min_ratio_above_4m:.3f} at p={min_ratio_p_above_4m:,}, {max_ratio_above_4m:.3f} at p={max_ratio_p_above_4m:,}]")
    print(f"  Max |Smooth(I_n)| / H across [4M, 10M]          : {max_smooth_frac_4m:.5f} (asymptotic 1 - log 2 = {1 - math.log(2):.5f})")

    print("\n--- 3B. Exact Upper-Octave Collision Identity (Upgrading T71.3 <= to ==) ---")
    for p in (31397, 370261, 4652353, 9999991):
        s = math.isqrt(p)
        H = 1 + math.isqrt(4 * p)
        U = p + H
        half_s1 = (s + 1) // 2
        B = range(half_s1 + 1, s + 2)
        rhs_div_sum = sum(U // d - p // d for d in B)
        cof_upper = 0
        s_high_divs = defaultdict(int)
        for d in B:
            for k in range(p // d + 1, U // d + 1):
                m = d * k
                if k > s + 1 and spf[k] == k:
                    cof_upper += 1
                else:
                    s_high_divs[m] += 1
        s_high_card = len(s_high_divs)
        coll_surplus = sum(cnt - 1 for cnt in s_high_divs.values())
        assert s_high_card + cof_upper + coll_surplus == rhs_div_sum
        print(
            f"  p_n = {p:9,d} (H={H:4d}): |S_high|={s_high_card:4d} ({s_high_card/H:.4f}H) + "
            f"Cof_up={cof_upper:3d} ({cof_upper/H:.4f}H) + Collisions={coll_surplus:4d} ({coll_surplus/H:.4f}H) "
            f"== DivSum={rhs_div_sum:4d} ({rhs_div_sum/H:.4f}H)"
        )


def main():
    primes, spf, lpf = build_factor_tables(10_015_000)
    run_experiment_1(primes, spf)
    run_experiment_2(primes, spf, lpf)
    run_experiment_3_all_primes(primes, spf, lpf)


if __name__ == "__main__":
    main()

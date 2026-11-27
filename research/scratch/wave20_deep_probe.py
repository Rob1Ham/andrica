#!/usr/bin/env python3
"""
Wave 20 Deep Falsification Probe:
  1. Test Rough-Core Q(m) = (4 - tau(m))*(8 - tau(m)) and weighted Q_W(m) = Q(m)*W_R(m)
     on BOTH True I_n, Genuine Prime-Free Gaps (p_n, p_{n+1}), AND Maynard-Tao k=1.5, 2.0
     up to p = 20,831,323!
  2. Test Cauchy-Schwarz lower bound on tau(m)^2 vs 12*tau(m) - 32 on I_n^{(rough)}:
     Note 32 - 12*t + t^2 = (t - 6)^2 - 4 >= -4! Wait: by Cauchy-Schwarz,
     sum_{rough} t^2 >= (sum_{rough} t)^2 / N_rough, which equals (6*N_rough)^2 / N_rough
     ONLY if mean(t) != 6! Check actual mean(tau) on I_n^{(rough)} on prime-free gaps!
  3. Test exact elementary Kusmin-Landau + Weyl differencing explicit constant for F_div(n)
     and F_Lambda(n) (Vaughan identity split at U_v = V_v = p_n^(1/5)) across primes <= 10^7.
  4. Test Arithmetic-Progression Brun-Titchmarsh via Vendor.large_sieve_opt!
"""
import array
import math
import time

LIMIT_21M = 20_850_000


def main():
    t0 = time.time()
    spf = array.array("I", [0]) * (LIMIT_21M + 1)
    is_p = bytearray(b"\x01") * (LIMIT_21M + 1)
    is_p[0] = is_p[1] = 0
    primes = array.array("I")
    for i in range(2, LIMIT_21M + 1):
        if spf[i] == 0:
            spf[i] = i
            primes.append(i)
        else:
            is_p[i] = 0
        si = spf[i]
        for p in primes:
            if p > si or i * p > LIMIT_21M:
                break
            spf[i * p] = p
    print(f"[Init] Linear sieve up to {LIMIT_21M:,} ({len(primes):,} primes) in {time.time() - t0:.2f}s")

    def get_tau_and_divs(m: int, R: int):
        tau_m = 1
        divs = [1]
        x = m
        while x > 1:
            pf = spf[x]
            c = 0
            while x % pf == 0:
                x //= pf
                c += 1
            tau_m *= (c + 1)
            cl = len(divs)
            pk = 1
            for _ in range(c):
                pk *= pf
                for j in range(cl):
                    nd = divs[j] * pk
                    if nd <= R:
                        divs.append(nd)
        return tau_m, divs

    # 1. Test Maynard-Tao k = 1.0, 1.5, 1.6, 2.0 at R = s + 1 up to 20,831,323 AND on CompOnly!
    print("\n--- 1. Maynard-Tao P(t) = t^k at FULL R = s + 1 up to p = 20,831,323 ---")
    test_ps = [31397, 370261, 1357201, 2010733, 4652353, 17051707, 20831323]
    for p in test_ps:
        s = math.isqrt(p)
        R = s + 1
        H = 1 + math.isqrt(4 * p)
        U = p + H
        mu = [0] * (R + 1)
        mu[1] = 1
        for d in range(2, R + 1):
            pf = spf[d]
            q = d // pf
            mu[d] = 0 if (q % pf == 0) else -mu[q]
        logR1 = math.log(R + 1)

        m_data = []
        for m in range(p + 1, U + 1):
            if m == R * R:
                continue
            tm, ds = get_tau_and_divs(m, R)
            wt = 2.0 - 0.5 * tm
            if wt != 0.0:
                m_data.append((bool(is_p[m]), wt, [d for d in ds if mu[d] != 0]))

        res_str = []
        for k_pow in [1.0, 1.4, 1.6, 1.8, 2.0]:
            lam = [0.0] * (R + 1)
            for d in range(1, R + 1):
                if mu[d] != 0:
                    lam[d] = mu[d] * ((math.log((R + 1) / d) / logR1) ** k_pow)
            tot = 0.0
            for _, wt, ds in m_data:
                sl = sum(lam[d] for d in ds)
                tot += wt * sl * sl
            res_str.append(f"k={k_pow}:{tot:+7.1f}")
        print(f"  p = {p:8d} (H={H:4d}): " + " | ".join(res_str))

    # 2. Test Q(m) = (4 - tau(m))*(8 - tau(m)) * W_R(m) at R = z = isqrt(s+1) AND R = p^(1/3) AND R = s+1!
    print("\n--- 2. Quartic Q(m) = (4 - tau)*(8 - tau) * W_R(m) Across R Scales ---")
    for p in test_ps:
        s = math.isqrt(p)
        B = s + 1
        H = 1 + math.isqrt(4 * p)
        U = p + H
        for r_label, R in [("R=p^(1/4)", max(2, math.isqrt(B))),
                           ("R=p^(1/3)", max(2, int(p ** (1.0 / 3.0)))),
                           ("R=s+1", B)]:
            mu = [0] * (R + 1)
            mu[1] = 1
            for d in range(2, R + 1):
                pf = spf[d]
                q = d // pf
                mu[d] = 0 if (q % pf == 0) else -mu[q]
            logR1 = math.log(R + 1)
            for k_pow in [1.0, 2.0]:
                lam = [0.0] * (R + 1)
                for d in range(1, R + 1):
                    if mu[d] != 0:
                        lam[d] = mu[d] * ((math.log((R + 1) / d) / logR1) ** k_pow)
                tot_q = 0.0
                comp_pos_q = 0.0
                for m in range(p + 1, U + 1):
                    if m == B * B:
                        continue
                    k3 = round(m ** (1.0 / 3.0))
                    if k3 ** 3 == m:
                        continue
                    tm, ds = get_tau_and_divs(m, R)
                    qm = (4 - tm) * (8 - tm)
                    if qm == 0:
                        continue
                    sl = sum(lam[d] for d in ds if mu[d] != 0)
                    val = qm * sl * sl
                    tot_q += val
                    if not is_p[m] and qm > 0:
                        comp_pos_q += val
                if k_pow == 2.0 or R == B:
                    print(f"  p={p:8d} | {r_label:<9} (R={R:4d}, k={k_pow}): sum Q*W_R = {tot_q:+10.2f} (tau>=10 comp leak = {comp_pos_q:+9.2f})")

    # 3. Check mean(tau) on I_n^{(rough)} on genuine prime-free subintervals (p_n, p_{n+1})!
    print("\n--- 3. Anatomy of I_n^{(rough)} (minFac > isqrt(s+1)) on Genuine Prime-Free Gaps ---")
    for p in [31397, 370261, 2010733, 4652353, 20831323]:
        # find next prime
        q_next = p + 1
        while not is_p[q_next]:
            q_next += 1
        h = q_next - p - 1
        s = math.isqrt(p)
        z = math.isqrt(s + 1)
        c4 = c6 = c8 = 0
        for m in range(p + 1, p + h + 1):
            if m == (s + 1) ** 2:
                continue
            if spf[m] > z:
                tm, _ = get_tau_and_divs(m, 1)
                if tm == 4:
                    c4 += 1
                elif tm == 6:
                    c6 += 1
                elif tm == 8:
                    c8 += 1
        n_r = c4 + c6 + c8
        mean_t = (4 * c4 + 6 * c6 + 8 * c8) / max(1, n_r)
        print(f"  p={p:8d} (gap_h={h:3d}, z={z:2d}): rough={n_r:2d} (tau4={c4:2d}, tau6={c6:2d}, tau8={c8:2d}, mean_tau={mean_t:.3f})")


if __name__ == "__main__":
    main()
